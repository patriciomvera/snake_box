import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2477972 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 15705112682) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833775) (lf 130307497435301)) (node (node (lf 7748434236364146507923) (lf 3424613) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 87421711769747) (lf 15033491552) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558581) (lf 136904298930389) (lf 132507192107241)) (node (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (lf 855787295844221098) (lf 9298167940976811344076) (lf 8389501021))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 15436824666) (lf 102816082649251) (lf 102816082649251)) (lf 106115691389089) (lf 1108016365720846502)) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (lf 12550856883) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 1558312547588472923) (lf 974899)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 95509714830349899919622172) (lf 140202833862863) (lf 140204310388927))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 136354743648356) (lf 12685025453) (lf 12685025453)) (lf 954875284611965060) (lf 136905372803301)) (node (node (lf 711652314142883974) (lf 3408255) (lf 711652314142883974) (lf 711652314142883974)) (lf 103916265447589) (lf 186923151458389) (lf 9298240007368015970476)) (node (node (lf 86441664369572614550798358) (lf 15704342545) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184565) (lf 999920078253867162) (lf 974903)) (node (node (lf 100617059377319) (lf 131953610063926) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971869) (lf 123710025179297) (lf 8523751489))) (node (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 1044953874766045320) (lf 1925227)) (node (node (lf 101715631349909) (lf 1884293) (lf 101715631349909) (lf 101715631349909)) (lf 105015777091763) (lf 990910679573102740) (lf 140203773485287)) (node (node (lf 123705863954589) (lf 116558433779736) (lf 123705863954589) (lf 123705863954589)) (lf 34638710399003) (lf 123709890978005) (lf 136905708339384)) (node (node (lf 57727112224777) (lf 13423345728) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672815) (lf 15504007331) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 17047289982) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548574) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 120407060603027) (lf 16107233392) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558569) (lf 136903762026649) (lf 132507192074417)) (node (node (lf 12013887651) (lf 128654135607336) (lf 12013887651) (lf 12013887651)) (lf 855786745484361882) (lf 9298154428528259072156) (lf 16980476124))) (node (node (node (lf 237585) (lf 3260721) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 138553095848026) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 66527500738601)) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824083) (lf 132505178579145) (lf 139104127639757)) (node (node (lf 14832345243) (lf 1638417) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 1558312547588464666) (lf 2023635)) (node (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 1144037465621479630) (lf 140204243271870))) (node (node (node (lf 148437157003280) (lf 3277117) (lf 148437157003280) (lf 148437157003280)) (node (lf 15906349229) (lf 16108011632) (lf 15906349229) (lf 15906349229)) (lf 8412670172896167501956) (lf 136904835899561)) (node (node (lf 1253401) (lf 1187973) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 119311307530437) (lf 69826572574827)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 1810525) (lf 17114783975)) (node (node (lf 127005338427555) (lf 105565599039546) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401632412) (lf 123709890896033) (lf 8389599297))) (node (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 129207314784459) (lf 1630370142700265514)) (node (node (lf 119309428007061) (lf 16912523388) (lf 119309428007061) (lf 119309428007061)) (lf 135802505339063) (lf 1777753) (lf 140203773485231)) (node (node (lf 106113677893785) (lf 15436283928) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550600218) (lf 121510733455565) (lf 136904768684216)) (node (node (lf 89464347826477860678582280) (lf 125357211287616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405471) (lf 195720318353509) (lf 3227913)))) (node (node (node (node (lf 1351813) (lf 3244315) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 15436775508) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 135805726957799)) (node (node (lf 86321931657363) (lf 3408241) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 14966972619) (lf 59930565189677)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 136903761928345) (lf 132506789224625)) (node (node (lf 55528357437477) (lf 139649252048936) (lf 55528357437477) (lf 55528357437477)) (lf 35738222026781) (lf 69825498701915) (lf 139104060407996))) (node (node (node (lf 1286289) (lf 3473717) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 128657893703776) (lf 3020251173) (lf 3020251173)) (lf 869299194305118368) (lf 128108608659657)) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (lf 11363464596172608782372) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 12684861589) (lf 14630469649) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 121510733439179) (lf 1728691)) (node (node (lf 8412526037914533249156) (lf 105565330604086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 1144036915530023070) (lf 8523849849))) (node (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 131957099724906) (lf 4228243499) (lf 4228243499)) (lf 128107668906181) (lf 132506789159081)) (node (node (lf 84628054252200188107210760) (lf 12214902838) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 846777897163456660) (lf 121510599237781) (lf 140203907735787)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 7084382990303170461848) (lf 68725718605909) (lf 2039929)) (node (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244535) (lf 1013431976714764448) (lf 8121098337))) (node (node (node (lf 10403094675) (lf 3490139) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 128657491853515) (lf 130307900334251)) (node (node (lf 7969822190145161576596) (lf 11275395112) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 135802505322663) (lf 8120967257) (lf 9372026984762366017710)) (node (node (lf 7084274890716363292816) (lf 138548666662936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105016045559963) (lf 139103053766813) (lf 8389615675)) (node (node (lf 128104447402149) (lf 136352327729216) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117047) (lf 195720318328868) (lf 3244301)))) (node (node (node (node (lf 1368199) (lf 3227941) (lf 1368199) (lf 1368199)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421881) (lf 9076870068535266394278)) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 1712209) (lf 68726792429645)) (node (node (lf 981886983818403986) (lf 12080021521) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 1117012018828214424) (lf 1085498367919390896)) (node (node (lf 95119098552483) (lf 13423247412) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860085) (lf 8523603999) (lf 8523604031))) (node (node (node (lf 1417349) (lf 3408183) (lf 1417349) (lf 1417349)) (node (lf 11611234469) (lf 139653010145376) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 132506789404841)) (node (node (lf 87421443301523) (lf 3416479) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 14698569875) (lf 139104127590573)) (node (node (lf 6375612447) (lf 15301640209) (lf 6375612447) (lf 6375612447)) (lf 136901614297257) (lf 122610245066907) (lf 991351)) (node (node (lf 161631296618535) (lf 123157516910646) (lf 161631296618535) (lf 161631296618535)) (lf 139101174472885) (lf 123710025212121) (lf 8523817073))) (node (node (node (lf 1695903) (lf 3424597) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (lf 1044953874766045380) (lf 8855486620552901755048)) (node (node (lf 119307817394327) (lf 14228168788) (lf 119307817394327) (lf 119307817394327)) (lf 93696104730989123407855638) (lf 8117540287063797563540) (lf 132507192058063)) (node (node (lf 1318945) (lf 100065759117336) (lf 1318945) (lf 1318945)) (lf 9150449853405433495704) (lf 53332555767837) (lf 136905775456441)) (node (node (lf 22542605918217) (lf 131953878499386) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956087) (lf 15504023779) (lf 3219847))) (node (node (node (lf 12013723795) (lf 3440993) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 14832738507) (lf 131407411765419)) (node (node (lf 1269787) (lf 12886007872) (lf 1269787) (lf 1269787)) (lf 9076626847213796245654) (lf 53332287332377) (lf 9372022478413690945710)) (node (node (lf 8265006124671490523280) (lf 102265856147496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 105015911276715) (lf 139103322218701) (lf 8255266907)) (node (node (lf 128105521160359) (lf 14631370842) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 130307497681061) (lf 3211535))))) (node (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 16107765872) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 14832738501) (lf 1062978719843958954)) (node (node (lf 102815008792731) (lf 15301927012) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 123709622493337) (lf 132507192107217)) (node (node (lf 11476983971) (lf 123156577386536) (lf 11476983971) (lf 11476983971)) (lf 855787295844221082) (lf 8265136760400524181660) (lf 8389500989))) (node (node (node (lf 6198790635083801870468) (lf 3457321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361715875) (lf 128657491050586) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 1908841)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 12282388643) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 66524816023593) (lf 12765696389844770185242) (lf 1007667)) (node (node (lf 125906229436579) (lf 15436513332) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 140202833862815) (lf 140204310257855))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 1026932878649892996) (lf 132506789388489)) (node (node (lf 819738705199775878) (lf 3441023) (lf 819738705199775878) (lf 819738705199775878)) (lf 103916265447573) (lf 1531274456747122708) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 15704662122) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 999920078253801626) (lf 17114800375)) (node (node (lf 127005338443943) (lf 136351656640566) (lf 127005338443943) (lf 127005338443943)) (lf 7084401006900703232156) (lf 123710025113761) (lf 8523620417))) (node (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443753096) (lf 61030211084331)) (node (node (lf 119307817394325) (lf 15704563818) (lf 119307817394325) (lf 119307817394325)) (lf 101717107957927) (lf 6376071191) (lf 131407411994831)) (node (node (lf 106113677910169) (lf 119856968712216) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 123709890977997) (lf 136905708208312)) (node (node (lf 89462576903014139050622984) (lf 116561118134336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216672799) (lf 15772442787) (lf 3547567)))) (node (node (node (node (lf 89070240841860) (lf 3490073) (lf 89070240841860) (lf 89070240841860)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751483038) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3441003) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 14027448523) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 16644104312) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 136904298930377) (lf 132507191877809)) (node (node (lf 15235113123) (lf 131952670539816) (lf 15235113123) (lf 15235113123)) (lf 1548349) (lf 9298167940976408625308) (lf 16980476092))) (node (node (node (lf 368657) (lf 3375413) (lf 368657) (lf 368657)) (node (lf 1053937981860438178) (lf 139652607492186) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115288670369) (lf 66528037642281)) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 10805813397) (lf 1638545) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 122610379350227) (lf 2023603)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 1008928926708908190) (lf 140204243140798))) (node (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 16644882552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 128108474212521)) (node (node (lf 18143619768329) (lf 10201636888) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571348) (lf 119311307530389) (lf 62129856929839)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 53332555817045) (lf 17114783927)) (node (node (lf 127005875298467) (lf 13423296570) (lf 127005875298467) (lf 127005875298467)) (lf 9298010295745849426076) (lf 123709622460577) (lf 8389533793))) (node (node (node (lf 1450129) (lf 3359067) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 129207314800843) (lf 131407546245347)) (node (node (lf 101715631349897) (lf 17046741118) (lf 101715631349897) (lf 101715631349897)) (lf 101717107859607) (lf 6510288981) (lf 140203773452495)) (node (node (lf 123705863938201) (lf 128653061865496) (lf 123705863938201) (lf 123705863938201)) (lf 94905178124557991190806554) (lf 139103053766869) (lf 8523849851)) (node (node (lf 89464347826477860678565896) (lf 15436611648) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 1603340847951945764) (lf 3260681)))) (node (node (node (node (lf 1613957) (lf 3522847) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 128657088397396) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260897) (lf 131407277777063)) (node (node (lf 99516071190675) (lf 3441009) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 16040714443) (lf 68726792478797)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136281) (lf 1117015867454554312) (lf 1085498367919587536)) (node (node (lf 55528894308389) (lf 100067638165556) (lf 55528894308389) (lf 55528894308389)) (lf 68723839311931) (lf 8523620447) (lf 2089087))) (node (node (node (lf 1417361) (lf 3506485) (lf 1417361) (lf 1417361)) (node (lf 4094009387) (lf 131956428636256) (lf 4094009387) (lf 4094009387)) (lf 869299194305052832) (lf 128108608659625)) (node (node (lf 3691192343) (lf 3219847) (lf 3691192343) (lf 3691192343)) (lf 11363464596172608782356) (lf 8855446076609906966672) (lf 139104396091597)) (node (node (lf 14832345237) (lf 14630920282) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 121510733439131) (lf 135255098540210)) (node (node (lf 8412526040113556504708) (lf 13423263798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 1843297) (lf 8523849841))) (node (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 136355146301546) (lf 7449468971) (lf 7449468971)) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 84628054252200188107194376) (lf 12483338298) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1499191) (lf 119311307415701) (lf 132507192090831)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 9150449853405433594024) (lf 51133398294557) (lf 8121032793)) (node (node (lf 8486322024707362447494) (lf 125356808634426) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356244511) (lf 1013431976714698912) (lf 8121098305))) (node (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (lf 62126769446953) (lf 128657491869899) (lf 130307900137643)) (node (node (lf 7969822186296669536392) (lf 12080701492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7010591510958326464662) (lf 6510288921) (lf 8855513644349823500462)) (node (node (lf 8264866511433774596240) (lf 139648178307096) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399648939) (lf 123709890928845) (lf 8523833451)) (node (node (lf 101716705222823) (lf 138551351017536) (lf 101716705222823) (lf 101716705222823)) (lf 140200686117039) (lf 130307766132963) (lf 3260685)))) (node (node (node (node (lf 1122313) (lf 3162407) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 106115691421873) (lf 1071984270166999206)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 114912858317001) (lf 132507057873125)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 1117015867454455960) (lf 1085498367650955440)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 35738221977645) (lf 123710025195727) (lf 69826438225983))) (node (node (node (lf 1679493) (lf 3424567) (lf 1679493) (lf 1679493)) (node (lf 12684992683) (lf 15436906596) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 136904835915977)) (node (node (lf 100615582834835) (lf 3441021) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 119860996235410) (lf 9298240007368016167116)) (node (node (lf 2080595991) (lf 15302008932) (lf 2080595991) (lf 2080595991)) (lf 136901614297241) (lf 122610245001371) (lf 8121147447)) (node (node (lf 96218610196643) (lf 125356540198966) (lf 96218610196643) (lf 96218610196643)) (lf 139101174472877) (lf 123710025212113) (lf 8523817057))) (node (node (node (lf 1695919) (lf 3473749) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 972891882211803272) (lf 9150634525732254580904)) (node (node (lf 101715094462601) (lf 14630821978) (lf 101715094462601) (lf 101715094462601)) (lf 93696104703966975552176150) (lf 990910679573217428) (lf 132507192058031)) (node (node (lf 35736342749209) (lf 102264782405656) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405299277976) (lf 68725718556749) (lf 136905775325369)) (node (node (lf 57727112241189) (lf 136351925076026) (lf 57727112241189) (lf 57727112241189)) (lf 69823216705591) (lf 15772459235) (lf 3416479))) (node (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 15906480331) (lf 129207851638955)) (node (node (lf 50031738724379) (lf 1638535) (lf 50031738724379) (lf 50031738724379)) (lf 9076653869361651826838) (lf 66526426865689) (lf 1974385)) (node (node (lf 11208532131) (lf 105564391079976) (lf 11208532131) (lf 11208532131)) (lf 105015911276699) (lf 139103322218653) (lf 8255266875)) (node (node (lf 101716705222821) (lf 15034024032) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866551) (lf 130307766132933) (lf 3244303))))) (node (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123428) (lf 16644636792) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7084410014100092207262) (lf 1062977070778040484)) (node (node (lf 29139004497941) (lf 3539301) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607917) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 120407194837147) (lf 1884295) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 136903762026697) (lf 132507192107185)) (node (node (lf 12013854883) (lf 125355600674856) (lf 12013854883) (lf 12013854883)) (lf 855787295844155546) (lf 9298167940976811344028) (lf 14020088513050138345532))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 131956025983066) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 66528037642341)) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282388627) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 10537361557) (lf 12885426193) (lf 10537361557) (lf 10537361557)) (lf 66524816023577) (lf 12765696389844770185242) (lf 203417839386674)) (node (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 140202699612367) (lf 140203773386943))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 139653278580836) (lf 12684992677) (lf 12684992677)) (lf 1026937276696404100) (lf 132506789388457)) (node (node (lf 819742003801809030) (lf 1106053) (lf 819742003801809030) (lf 819742003801809030)) (lf 101716973625493) (lf 186922882998292) (lf 9298240007367613317292)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 990912328639266970) (lf 16712130791)) (node (node (lf 127005875314855) (lf 138550679928886) (lf 127005875314855) (lf 127005875314855)) (lf 9298023808194401697964) (lf 123709890961617) (lf 8389599345))) (node (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (lf 12819226795) (lf 120410416455883) (lf 1630370142700273771)) (node (node (lf 101715094446217) (lf 16107217008) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 729111) (lf 131407411994799)) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (lf 94905178124558541550665770) (lf 139103322218715) (lf 1121531562716496056)) (node (node (lf 89464347790445215167578120) (lf 119859653066816) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 1053968771944571042) (lf 3383707)))) (node (node (node (node (lf 1122437) (lf 3522841) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588483047582) (lf 131407277777123)) (node (node (lf 1243022086335823893) (lf 3457387) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 8855301943827497320592) (lf 14966989007) (lf 68726792478821)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 123709622395033) (lf 132507057856721)) (node (node (lf 8338730055520019054755) (lf 136350717116456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026805) (lf 1826911) (lf 16980345020))) (node (node (node (lf 630801) (lf 3391797) (lf 630801) (lf 630801)) (node (lf 1053944579064430763) (lf 125359358771296) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7121298999747529801888) (lf 132506789404901)) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482805) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 12684894365) (lf 14227767313) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 122610379350219) (lf 1859795)) (node (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 1144037465621479582) (lf 140203706269886))) (node (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 16913318012) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 136905372803273)) (node (node (lf 84628054252200188107210772) (lf 11275378728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 828761849185206420) (lf 121510330785941) (lf 69826438324271)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 68725987057755) (lf 16577781943)) (node (node (lf 127005875364007) (lf 116560715481146) (lf 127005875364007) (lf 127005875364007)) (lf 9298023808193998979228) (lf 1013431976714764496) (lf 8389533761))) (node (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 119860593524939) (lf 131407546245323)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841255) (lf 8120901717) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 131951596797976) (lf 123708011454621) (lf 123708011454621)) (lf 105016045559987) (lf 121510733455517) (lf 8389615723)) (node (node (lf 101716168335525) (lf 128655746220096) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372719) (lf 1603340847951945764) (lf 3178765)))) (node (node (node (node (lf 1122439) (lf 3277089) (lf 1122439) (lf 1122439)) (node (lf 1342104577880981547) (lf 131955623329876) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 4362592317) (lf 135805324288167)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 16040845519) (lf 68726792478765)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542185) (lf 1008925627771322520) (lf 1085498367919587504)) (node (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504365) (lf 8523604059) (lf 8523735135))) (node (node (node (lf 1679505) (lf 3522869) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 136354475212896) (lf 7315234853) (lf 7315234853)) (lf 869299194036617376) (lf 136905372803303)) (node (node (lf 3691241495) (lf 3375485) (lf 3691241495) (lf 3691241495)) (lf 11363446580124630417428) (lf 14698586323) (lf 139104396091565)) (node (node (lf 14832607389) (lf 15033171985) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 121510733373595) (lf 2023543)) (node (node (lf 8412526040113757855876) (lf 116560447045686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557138605) (lf 6510338081) (lf 8523849825))) (node (node (node (lf 1695879) (lf 3375445) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 138554169589866) (lf 4228243495) (lf 4228243495)) (lf 128107668971721) (lf 9150666052579048063176)) (node (node (lf 88520954929301) (lf 12885991488) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680279) (lf 121510330671253) (lf 132507192090799)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 9150449853405433594008) (lf 53332555767885) (lf 13872496543862660726840)) (node (node (lf 8486322024707295297670) (lf 15436562490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 69823350956091) (lf 1013431976446263456) (lf 8120967233))) (node (node (node (lf 14161191059) (lf 3342685) (lf 14161191059) (lf 14161191059)) (lf 91882494649641645491191824) (lf 14027432139) (lf 131407411962059)) (node (node (lf 7969822190145161576584) (lf 12214919222) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651925158) (lf 8120901657) (lf 9372026984762365821102)) (node (node (lf 8265006124671624773776) (lf 98967321215016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103916399648923) (lf 139103322218709) (lf 8523833435)) (node (node (lf 128104984289447) (lf 139650862661696) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 128108474425541) (lf 3326221)))) (node (node (node (node (lf 145137145610249) (lf 3227943) (lf 145137145610249) (lf 145137145610249)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 106115691421857) (lf 1108013067185963174)) (node (node (lf 99516339658901) (lf 3473779) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 123709085573325) (lf 139104396091627)) (node (node (lf 1946378261) (lf 12214255633) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 9150593986187708924056) (lf 1085497268139327664)) (node (node (lf 125905424130211) (lf 119858847760436) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311925) (lf 140202833862875) (lf 115457101795695841518534718))) (node (node (node (lf 1417373) (lf 3506487) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 128658162139236) (lf 15906218155) (lf 15906218155)) (lf 125908377215173) (lf 136904835915945)) (node (node (lf 100615985504407) (lf 3359103) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740197) (lf 1744981) (lf 9298240007368016167084)) (node (node (lf 4228112407) (lf 1884177) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 120410684874907) (lf 1040503)) (node (node (lf 100616656707747) (lf 15436529718) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472861) (lf 123710025212065) (lf 8523817025))) (node (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 1044949476249731208) (lf 9150666052579047833768)) (node (node (lf 119309428007063) (lf 15033475168) (lf 119309428007063) (lf 119309428007063)) (lf 93696104730989123407757334) (lf 972894631594852500) (lf 140203907735759)) (node (node (lf 53330676293657) (lf 105563317338136) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 68725718556701) (lf 136904835801273)) (node (node (lf 57727112241161) (lf 138550948364346) (lf 57727112241161) (lf 57727112241161)) (lf 69823216705583) (lf 15369789603) (lf 3449251))) (node (node (node (lf 12013756563) (lf 3375461) (lf 12013756563) (lf 12013756563)) (lf 132503030849705) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 50031738740763) (lf 14228185172) (lf 50031738740763) (lf 50031738740763)) (lf 9076653868811560468630) (lf 66526963769369) (lf 7584161873)) (node (node (lf 11476967587) (lf 13423149096) (lf 11476967587) (lf 11476967587)) (lf 105015911211163) (lf 139103053717709) (lf 8255135803)) (node (node (lf 128104984289445) (lf 15302459492) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866543) (lf 130307766132901) (lf 3260687))))) (node (node (node (node (node (lf 1335431) (lf 3408153) (lf 1335431) (lf 1335431)) (node (lf 8560081976655523119240) (lf 16913072252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751548590) (lf 1044961022799544484)) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 15906611405) (lf 1941613)) (node (node (lf 102814874558611) (lf 15704580202) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 119311307448473) (lf 132507192074449)) (node (node (lf 15235080355) (lf 15436415016) (lf 15235080355) (lf 15235080355)) (lf 846779546229620890) (lf 9298167940976811278492) (lf 139104127525053))) (node (node (node (lf 7379454313395251101828) (lf 3195179) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022243) (lf 136354072559706) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171361) (lf 62129454227497)) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 12684861595) (lf 12886089792) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 1558312547454246938) (lf 2023651)) (node (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 140202699612319) (lf 140204243271902))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 15705358442) (lf 15906218149) (lf 15906218149)) (lf 1026937276964839556) (lf 136904835899593)) (node (node (lf 819742003734659206) (lf 1089553) (lf 819742003734659206) (lf 819742003734659206)) (lf 103915996881045) (lf 186923151433748) (lf 1957999)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 999919527894007962) (lf 16712130743)) (node (node (lf 100617059360931) (lf 139650191573046) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697948) (lf 123709890961569) (lf 8389599329))) (node (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 129206509478091) (lf 13355992209000642732074)) (node (node (lf 119307280490633) (lf 16644087928) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091735) (lf 1540295950055702550) (lf 140203773485263)) (node (node (lf 123708011454623) (lf 125354526933016) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124558541550665754) (lf 123709890977949) (lf 1121531562716496056)) (node (node (lf 89464347826474012186542088) (lf 123158187999296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 1876069) (lf 3178761)))) (node (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 128108608643239)) (node (node (lf 1243039678521868309) (lf 3285391) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 8855301943827497287824) (lf 16040730831) (lf 59930565189709)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 31339772715033) (lf 136904298930329) (lf 132507057660081)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (lf 35738222026797) (lf 6510338139) (lf 139104060407996))) (node (node (node (lf 1207006484530167824) (lf 3424565) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 1053944579064422562) (lf 15436873824) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 869299194305118384) (lf 136904835916005)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 31339638464533) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 14832378013) (lf 14228267092) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 122610379350171) (lf 1859763)) (node (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 1144037465621381278) (lf 1148553160883421374))) (node (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 17047535742) (lf 3154468903) (lf 3154468903)) (lf 114912455598217) (lf 136905372803241)) (node (node (lf 84628054252196339615170568) (lf 12080685108) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 846776247694688404) (lf 121510599237829) (lf 132507192090855)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 51133398294605) (lf 1144050661371723958)) (node (node (lf 6715398561535624495238) (lf 119859250413626) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1564735) (lf 8302034753247350751392) (lf 8389402689))) (node (node (node (lf 10134659219) (lf 3440987) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 128656686547147) (lf 131407546245291)) (node (node (lf 7969714099905612644488) (lf 10201653272) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 5973385241) (lf 9372026984762366017742)) (node (node (lf 123708011454617) (lf 136349643374616) (lf 123708011454617) (lf 123708011454617)) (lf 105016045559979) (lf 139103053766861) (lf 8389615707)) (node (node (lf 92919941079177) (lf 131954281152576) (lf 92919941079177) (lf 92919941079177)) (lf 106115691372703) (lf 195720049893412) (lf 3195149)))) (node (node (node (node (lf 1237127) (lf 3178789) (lf 1237127) (lf 1237127)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 96716463925156082222497824) (lf 1108016365787996386)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 3959873587) (lf 1071978771065200842) (lf 68727060930661)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542169) (lf 1117015867454554264) (lf 8892402629997261095088)) (node (node (lf 1315106069726691365) (lf 105565196386356) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 33539064504349) (lf 6376087583) (lf 8523735103))) (node (node (node (lf 1286277) (lf 3359031) (lf 1286277) (lf 1286277)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 869298094524989600) (lf 132506789404873)) (node (node (lf 1252030385236410391) (lf 3391869) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 11363464594523139899412) (lf 14295916691) (lf 139104127590605)) (node (node (lf 8117414157133615939732) (lf 15033573472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 122610245066955) (lf 8523817079)) (node (node (lf 1368103) (lf 119858981978166) (lf 1368103) (lf 1368103)) (lf 106115557138589) (lf 106389051217826615441096736) (lf 8523849793))) (node (node (node (lf 1433759) (lf 3391829) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 139653681234026) (lf 7449468967) (lf 7449468967)) (lf 119311039013001) (lf 9150666052579048063144)) (node (node (lf 119307280507029) (lf 1638533) (lf 119307280507029) (lf 119307280507029)) (lf 93696104730989123407855654) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9150418326558640242840) (lf 68725987057749) (lf 136905775456473)) (node (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 1013430876934635680) (lf 7584096321))) (node (node (node (lf 10403111059) (lf 3408225) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 13758980293) (lf 131407411962027)) (node (node (lf 7969822190145161560200) (lf 12483354682) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653869361651925142) (lf 66526963769429) (lf 9372026984762097385646)) (node (node (lf 8265006124671624741008) (lf 100066832859176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103916399583387) (lf 123709890928797) (lf 8523833403)) (node (node (lf 101716168335497) (lf 14228717652) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 130307497681093) (lf 3162383)))) (node (node (node (node (lf 145138219352073) (lf 3408169) (lf 145138219352073) (lf 145138219352073)) (node (lf 129205167038635) (lf 125358956118106) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389105) (lf 1108016365787996326)) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 6241394717) (lf 12215001142) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 1794139) (lf 1007735)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 123710025195679) (lf 140204310388959))) (node (node (node (lf 1679517) (lf 3522871) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 131956697071716) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 128108608430249)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995733) (lf 51133264076821) (lf 8855504637150434525356)) (node (node (lf 6375858207) (lf 1884305) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 999920078253867210) (lf 8523800631)) (node (node (lf 127004935774371) (lf 128655075131446) (lf 127004935774371) (lf 127004935774371)) (lf 139100905971885) (lf 123710025179345) (lf 8523751521))) (node (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 1044953874296242312) (lf 9150666052578913616040)) (node (node (lf 88520954912905) (lf 15301910628) (lf 88520954912905) (lf 88520954912905)) (lf 93696104730988573316399126) (lf 990909030104334484) (lf 140203907735727)) (node (node (lf 87046201075363972919820304) (lf 13423018008) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 105181121531399715726917660) (lf 136905708339416)) (node (node (lf 26940786647049) (lf 139650460008506) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705567) (lf 15772475619) (lf 3482023))) (node (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 1270064574955225115) (lf 14630838362) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1515577) (lf 123709622493385) (lf 111225344864161882050265136)) (node (node (lf 12013838499) (lf 116559507521576) (lf 12013838499) (lf 12013838499)) (lf 102816351084699) (lf 139103053717661) (lf 2072701)) (node (node (lf 128105521160357) (lf 1884360) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866527) (lf 128108474179749) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p2477972 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1db451b8779143a24dc48088dd07660ec40218aaf0a82150c394846515ae1eba557c37f14622b0c548877314720dc455787ae95870dfc5188779143a1dcc51c8901126e2b0c1fe8a91155e1ea256dc22107112a4e23d854495230dfc518877314722a4448089370ef228745498ac295232a3c1bf8a310ee628e43b68a370ef2287449b890115222b5c249854306e21e32548c37f14621dcc51c8a910dd628ba548ca8f06fe28c43b68a370ef2287449b88dd15ba2a441d9804315b61ca429f8adf88f61e2256dc37f14621dcc3d58a3895230dfc5188779143a24dc4808a9107020e0c1338ada95bb0dfc518876d146e1de450e893712020ec454883810706085c56dc11100b92a46547837f14621db451b8779143a1cc43c88a910a812b6610b838495af0ffc1fe805c951f2b5c154890111ba2a3a56bc37f14621db451b8779143a15bc49b88dd0ae2010c1d8890115ae0e041c1821b0226002a56bc37f14621de450e89370ee628e448083ff07fa01745618aaf0ee628e45178ad58dd61e9a569c5dd0e652b4636e87a6959f21fc553c8b9114d2a8e4b28089133d2a6624987a68ff3020c261410382060e0a1bfc37f153228e21bfcaa3146e0dfc3fc8225044e087c49b890111ba1dd45538a1d08d611a4550800b00ba010c08982a90ae22a9254cca99155f1d245174a99926e1fe41bf821f11ba2a8c51b8aaf0766010c23c8a98955f1fe41bf867315461e2c51b4aa386fe1fe41128227043e24dc48088dd0ed61dbc51c8a1d08d611a4550800b00ba010c551811305520ffc09a8382954b0e0c0aa854095471fe41128227126e240446e876b0ede28e450e8ac300162a7e089854095331fe41bf86790ce6089454c8a370f1e0dbc55387a914712a6649b89010ed61dbc51c8a1d15861e9a1bfc7f9044e240446e8aaf06fe1ca43968731154228743ba876f147228dc54c867d0d462a7c1c183fb07d626e44f3800b096e1a1c516871f154a2a8c51a8a67061a2a543aa4acd8fbe220a551caa3158227ea562c0b305b12b0631d8a2e956f139c2618aab956e2182552c6231547185c5174a9f91ba24043fc822706fe01fc0054a9991ba24043fc822706fe2a84555437f8ff2089410f89371202237454c837f14721dac3ba8a37143a0444089810b00ba2a7c54580430cfa15bc24a853e86ff1fe454c837f15812a665628aa50a8e28743ba8a390ede28dc551869d15321eb2565c8a7158f1f6c42b84c095472b14551867c958b2a942a38aab943a1dd45558a38954b2abc3fc8225044e087c5528a1d0eea1dbc51c8a37158e2b14564c66f0f152b1e338878a958b2ae41bc87a30e652ae61c1872b0f512a9649b890111ba15145618a390ed628dc552857100852abe3fc8225044e24dc48088dd06ee2abc51c8ab9146e1dbc50e8aa10a8e2b0e2d385a500b92ae65578a390ff20dcc49b88dd156a2ae4560ca2f157f1d2455ec5df0e652aee393867c95731cb4555867c956f1f9442a4aaf8ff20ddc113821f126e240446e876b0eea28dc50e83b300862a962b78545154312e400547f9926e23745508aa50e5a1cbc1c38aaf0ff228e43b58775146e28741d983b10a8a2ace2b780428ff32abc5508aa50e5e0e1c1c4872d126e240446e83ff07fa1fe402e8681156a28dc3b78a1d0b4a151a557caa1154a1cbc1c38389126e240446e8aa714720ffc1fe805d08ce11ac5594aa59542240446e8aaf120224dc5528a3915721fe4342867f1542237455a8a370ede2874235805d07fa2ada55ccaa514722a8448088dd07fe2ade5568388956b0ecc5454ab3943a1dbc51b83b30762010a552caa1126e240446e876b0eea28dc50e8aa5154e2abe1c38aad854e0aa40054aa78ed628dc1d98aa6954b1a0c54583b30ae20e1c3988544954324dc48088dd155a049c550811102262a7c55487f914721dac5538a3715162a92554c67f0d0a092423d804295432ab4093893711ba2874554876f15412ab649b88dd155e044c1548107143a0e043b78aad146e2a2c551867e955f23744808a8f11ba240454f893707020534556867f0d0a11ec0058aaf021611ac021805d048e2ac6134818c955f287408b876f02521e3451b4aad829a24dc48088dd04da0174373849314722a943b58775146e28740858a8a955328743b78a37154a24dc46e81270762010c23c8aa895571b845174aa9943a1dbc3c48a36954f24dc46e876b0eea28dc50e83b108d2010a552c9371202237434186810bc6002c089810d143a1dd451c87f98dd21b9c02e47ef8ff21f6601787d90fdd2a8e2ef8a2e95432a2c51b4a9f8bc6002a54ec8bf106d2a6e31285ea95231dcc51c810b0226044449b890111ba2a4402e85a50a7e124c232800b00860a9c10d86b507022a6651983eb13ce1f4c51a8a978e861e9a54ac8a70fb621fc2f44a938dda28ba548c77314720ff4089890111ba2a44110800a9523240446e8381151f0a9c0054a8d8bc228ba545c6ab0d52010a544c46b0b4a14fa543c29b07460e0a542c72f0e5629ea541c7f900912a063ee88ba94ff0cdc07a4a7d837e187253dc1c50c3929e614f800a94ef06a43034a75863226c2539c9b114e30c8c4bb4a6f89e227ea536ca6b13620c644c94a6b860e0c344cb4a69949628ec3128a4894cf299c27684f11419299e50b84eb1469299608a80010085) (ReplayFast.packedGroup 6 0x244c1938755114a22b43f287e1106e202c45b82c905a20a4414c8083123e02cc16d81d9019d22de6408c6b1296311448b88b712860e2c63f8c7b129e1db4346878498f7064c48d8c7b182624da643c2910532247c05983d105b131fe622891718d6252c314887f0a9231fc6414c8580d2019c02588ed01420b34076829f0532031a641c5e700da01ac03480350066253c36187c70f921ec43e28937124e254c4a385d3086a1e9438c4c8190ae24bc27484c1128621fc622891718d6252c3148c21129e152463fc5e90d0e1e2263ec61305f931ee1dc8c798faa249a63bc29d14f131c634785e898d7311448b81931236226442b818f18d613a44a18c7118dd31d631a876098e720dc45f880498e3317426280830599302e036806b0d0e1a246054c6b8682249c197891f0eba31ac637c92f18db14144954c6b8e82250c2f384e900d6131462e8083059e317c4918c69875e253c5e887cd128d317614c8c5d0e82247a633c73d12a6319649f8c638c6a2be2630c92318bf1dec14b872498bb0a4414d87250ef6248a622c18f00d6019c49f8c45129618f41068345069e246c489885709d224ac2828c1f125d311649f889910fe063c4a1806b00ce311410381c5123e1cec62c820d128e2be44a987730f7a249c19e891b05261c9262dc0b31225316634486250bd13116311863918891fbe3f7804898af02cc16d4c5585260b62629c34504193146035806906320c1c6068926989f0a544914c4d8c4618944a38af90f7a254a57cc06d00d62be2625c63f125531262a584c0988f11bc2a24c45928e310e34485e89883254c4a38c3f927e30f636b871898771d5461cc8a5186f1f9444b87248fdb1fb40174c358e721d52619c06d00d6188c3128c0a986316342e94c2f9256143460f8912985b18dc4954c2b8f8e252a614c3eb0865309e27485111226309604484c298471f1c49b4c218d1a17a260fc089098930765fb894a96472c8c2f44c1b8fb6215c2624c19928e305e57c893e982b24bc609c4ff125530464898c0f8a1a24aa606cc03123d301e60388ac98171c744a34c098c4a251a603cb250985301648f895318070fc421a4c0180d601a43e489270f0a1ec41c5839912a610cc1f5892297ff02241594bfd91761f7442c84c097f711744954bf98b162fde285892a96432c842604bf583262fd458a85ea97eb1c84044819306360ad21e3c477088d0f161e3803d07892fce0bd82eb05992fc625a8540966f2fbc59386b3166d2fbe3c6878b0afe2df25f6c2b5056e0bfc1c5843696ff12ac5bf4beb86622fa60e2820a964f0ef45934be7890211f43014be58db6072430c4be386620bd25efcbdf17c315e435b878897bf2cfc3c4878b0af62c9a5eecadf08d92f6e24380430af61b0a5ecc48308812f5e241844697ab280c4be862713f92f4e36d871a97a300cc01a806d0d861c725e3cbc30d6e1ae45e34bcf928e1efc4a94bcd91c2237c5e5c5d90c0d2f265e186b50d662f1e5598043178b0ef43c64bc38f121e2c1dd8ab38ae22aca5e0c49309161c6a548ca910f092efe36e84a30e352ef61f887aa97770d240b780f4977314342ea4bb787720b2a5dac72d09b92ece36d8adc976318dc30c4b63825e121c5b14baf84fa1c6a5d6c71d04c21c4a5d5c6d70c312ea60db82d6974f2c644534ba5848a010a5d1c3470ec52e861a38760973f177c30b4b9d8da22a5a5cdc8a910c92e6645f8860893b12742444b9789aa0b3a5cac33d169d2cb619e8b2c97270a6c1d182c89723163c2914b8f8226151a5c6c11307112e2e3578042904b0ee43c647e38fc620925c4c69b0e2d20864548820970f2c4c43e4b8590fa17ba5c1c43d0c052e06359871c96ff1abc38e4b7d8d662d8a5bdc74b07e22cba5bcca81105d2dde540885896970f945a54b75838a18625b9c2a107f60e0a5b8cb65103d2dbe134805c96db18d43af4b6b865e1d8a5b4c3410ec52d9e45c882c96cb22e443f4b638d6a010a5b0c0d3115a2d7e43d880a96bb19343af4b5b8ae62d6621c84d6901f22c44074b578ca62c5a5aac2a107520e0a5a9c63503a12d461dc832908612d3e1438434969b0ebc1c14b4b85420bda5a4c43f00852d1e3a38299065e0bda411c7df10452d163928b43905622fc44b4b4188d6151a59fc6b900852cf631e8b3b86961d8259cc6d70f512cde2be8788966b22e445b4b33953a20aa598c3eb150d2cbe14c832905ed2cb61438436965712d42b08540906b1f8c41a4b2986960a1c1054b278776010a592c7e110b92c8e2628b219106225442d4b1f856a2c7642e8b1b90f620ca58cc8b910ad2c5e1a28764962b2b344184b13917e22f2588c8a310392c3e19a876090830d943f28840961b10f42314b0b8c5e1d7a584c8ab0ea92c1e351878a960b14143af4b0390ca22a44614b0186821d8257fc32915ed2bf62ec86310c392bee31b8af98dae1c6a553caa710592bde1dc843695eb0a643a3832f05f12bce1dc878a95e30a541cc82b095df120c0214aed8e86143c3b14aeb876a010a56fc47915bd2ba63038605090a1ac40214ae78c0e1814242844095cb089c3424ae38d12199a570c1bf0c7a187256ec6d900b92b5e367868495871d143994aaf8d1a1992548c665116a221e45f8886951f1784005437f86fe28c43b68a37151e1e345618a91151e0dfc51887731472)) (q (ReplayFast.packedGroup 6 0x2dac20248bd8fbe32bc16acc9112a61cf44a187df019613a4036806b009e01343df8947181617ac43e87e510c2225c45e871b0d8e1be43a282d50ec1220e2a485d28fbf1f7c4a78883128e24ac2858cab8f9624da637c59d0ba51f7e06589430fbe17ac3448883128d1f7e3ef88838c9a24aa3efc0330bce00d435f878918de152444187df10b632a627484c09947032c4a185e709d200d4019892b0a0a142c49789371956328c32689470d7e1a242f588830fbe216c6544caf95f224fa656cb99105532ae3118ca29953130c2a48557194f1e244a74ca39256032c4a18c0b1946216c652c7df110617c2651c4e90a0a13144974c9589720452620c8bd0fca2fb642a84c4970f2e1c2f542d58ee6164c392879d09ce1f0c16a892716870cd448f48b786720be228ec51d1226077c28e8913116e252c4a180cb0a3a244c0418c41129e03a403580690e721eec3ea8953124e10dc21a83eb07720fc4491891b123e0a5462f8b4317d931060ef894b0f8e22de60789368a3b179c45b851d1882252c5fb8c95126d32861a287608fbb22ec3ee88810be132564a7806b00d21f3c3e58927128e10dc3ae8bd09883253c01a80330bce1b0c036806b0f621f146204c3f959e17aa28ec5e7019222dc61f8c95006a00cc01888c90f161e3435f84d1015a029c0048075053e14743998c998e9224fa28ec7270bca2be436b86370f4e16e428e4c95806a00cc01888c90e861e2c3c686bf09a202b4053800900ea0a7c3998c630bc9322e636894a987f032c61f88b7192a3264645878c993f072c3104c9d8396187264dc06d00ce188c5fd4c8b806a00c46454c998196032445b8c3f192a013c0258035006223243c684d1014e01d4038846f0b5e151a64acc951266325e2b2878c992b01b4034804f0096147c64a84d10b62174a64ac51f0106179c274806d00d2019c027804b006a23244978447125616c42e985490986216c3ef88830bd6188c22e4c9389862154647c7e510d61482645c4d10b0531a62378546987f22dc34389430d1a1e2c4a748b7928601b403588b7129631a4343868d0d12253c4a38c8b0772249c3de8c3f12a5322e4a18c690d1a253c34380c90062232405684d10f1131a645b894b0716032404180cb09d200c44648c69123602b418f82b910621f7c44185eb0c46189449f894712562be427f895319071eec49b4c698716250c16382c318d217ac43f88810fb61f7445388bb1916320c4a785490eda1e12645c3b9124e0c9461a4c6980d6019c3118629041a245a630c5e50e65313657a891e986721f42f848b798ba179c0368067006a23244958505109b111c22e40cb831e22dc3ed8807103e20e44268c3312963134645892718d2318448b81931236032c14d82cd0592020c1d7894f03be244c1908c93015e02cc48f874705ee0fec3db895296a72ddc3c240cb831e318448b81931236032c0f4c91303bf144449540cb924e245c4918c8f0106063c274804d11da00c446480c90642324c64380af01660b2448f838b0e8e2bd417b81b7079e1d8431181df02ba032c49b81e90a0209cc053894700122d4a0efc32101a6077c20b4c8f831e01a403382cd05220a6448f830907a20b6405780ed190e244a634cc8b124e3134619894b116e1f6c41c82ff191e246c1978347123e244c634892307a23202634cc33129622dc3ed8839189a322c4938c8f12360d1c489832f123e1d7417f8807031e0a6c0598c93010631a41674c9389d203340ae8c919256142c49b4c698bce01ac6344c8f8eba0bfc0c7806b00ce064c48b8339069e081c48f8913036e315e1498c56991730cc4a58c8b06960d0448b81931235322e0c78c331296318448b819312362e4c6458c8d80d601a4026804b0ec210d43a38743081d322e6198c5d1295322631d892a990302cc63fc29705b13186035806718fd3136619894b031e01ac0338c4d124e318448d8193122e0d2c63fc20d18cf18f449f4c6186823012540ca811101301603580690e821cf46024c4d9866252c62689471256142c3eb893698bb24ac31d893e989b30cc633894a986713a445b87db1072229c6198927031e1ce449f8c4d0eaa0bfc1868323123e245c0358067038a080a619c18f00d601a46198c5d122e318439b873b12a6247c1988c0298c301ac034806718c20bfc19e83310eaa246c48f86230c4a0a4c103893f128e06dc57c82d712a631ae1e783db08660ea44914c6180d601a40338203041a188c3aa84370772246c183891f038a24fa62ec06b00d2064c314891b077231743aa82ff086d31761dc806b00d21cec48f8c45865210da619c18f0bce00d4019894f0d861ce46228917186601ac033875505fe1f1410689470c7224fa622c06b00d218a43aa82ff06221ec460248b79286226462289170326246c635894b0e7222dc62e8c7f124e0ca41d18c61123d31fe635894b18fe3202642c6d7127d31e663c893698bb320462e891318f7141c4954c5d988a245c0c9891b1132063c4a18c7b18ba0b3a63dcc45122e064c48d88b718d6252c64084e90e7218a417f8755114a1f9441b88ad0fc2202c0418c7b0166247c194892718ff24ac27f87d5126d31ee17f873909d201ac03480cf019a076449584ff126e05744938329123e0b741e78432916f3204635894b0e72311448b86290326246c0c784e9190a) (ReplayFast.packedGroup 6 0x31b465f4ce381d2013c025856b0aea16aa670c0e9009e012c2d785610b61337e37b867c99bb0a6c1c14cdb80da019c311862908c610f449d4cd9814203da66bc3e51245300e03580691805334614982b0999b0a841c04cc386a602841ac4cc199921cca65ec1930bdd324633b8388990f01b4035871a98f3022415a483b915220ea627cb250981309e27d8089180f301c3aa4c0b8bbe19f257fc06b00d20bfc1868af7124d29e6035806915fd03a6027804b01d2254c2d785b10b721594648894f0f62252a074c035006203a42c5859d0b1103a664c80e88fc31f444a340e98096013c62785ab0a5a24bc49b8cd10b1a23b446480e90fc2309c53c88ed1192302c48f82a50015302e4a5891b060e13ac2a48c0a984f313c497894b126e13ac2a4829d0546246c48f8307181731f43ea8ccd124d1f86497893709d615240348067009623b401888c90fc2309c004829d054602ac48d891f018e03b44898c0b0a29309e3b08cc112761f7c65e872f009a00cc3d4868506f208a23f0c1df05fe24bc49b84eb122614543f0891b19960a6414d8341123e248c4938cb9151e321a3f0c2ff0522309c044885510ba1f943f08861106632e4159891f066a0a846614c0b9966309a547c86710f620f2074cc0b0096013c62785ab0a5e33442c68c79151e24fa06ec0e901ba0202664c0090bc92a3e399892f126e13ac55f85d9151e250c49d851d010202bc664860d0fbe1ea44a583f107d61ce448f892309ce317c66ac86311722262664c93b128624bc49b84eb006a00cc57c89470d7e1e2c1dc83a91236248c14a877b1992252c28b87390c4a03746288c3a9993328c3b08089069a244a63cc733125e012c4768c79129624fc55f85d9151e24ec28e8ca301021f7c3b080dd12260314044832f12351f7e31187de909b01b4033803511922132663c089123531f62758aca951f23b44648a8e989f24bc2a485b918fa3244627894b124e13b46638acb18331ef460c8952998f01a403382ff064a03d44894c198e7201b403587550c461f4c60c4c4f99a224bc648894b09da1ce463e858d0a9201ac03480350062332448987db19aa167460685890eaa331c48d8089156e130c059885d123e1f841f8883308660e2c1d48c4f0565331e311806d00d601a41dc843708660cf43d289170e36331a66ac04f0096254c2d8856519a51f6e276806b00d2229445387e50fb6218442b8cb90986247c044891b06522dec21b89530772334e3d8894e99a324bc648894b09da31f42c68549009e012c01a8031126e16bc2c587d5124e33244898c0d199a229445387e50fb6218442b8cb90986247c0448b7b12353036035806905fe0c4c6064ccd8e7201b403580690eaa188c3e889470e361c743d2878708653326276873900da01a403380f501de0bfc04184c310ae1f6c45387550c4632ea662c3a3081d3306323892a997f31743af4cb98e82330265acc5d0ebe1d1449f4c7d815e24bc2c68549192231f44a54c9180da019c01a88c912561184323844708b531f639c84ed199e139a5b5c74716d52ade39c8ab698171524027804b11da00d401888c90a5616c42c18c910b7233146058cb518f932c65cc88a498fb1ca4497806900ce31f427684ef1296244c0778ba3196d31f6034806711da232463e891301de01d40054c7d925e130449787290e6232c42c688550fca218463e87a5199a32e40448ccb123531f642b87db114e21543f2886100d601a43d484330706249c4918c7d1992246c1c68cbe98fb1ce43a0894b123e24fc63e875e999b21743f0883310aa1f9443082ff0b1a1e9465c87210e721d04665894b123e246c19a83fb0566330e493838d124532e6396872909ce02cc48f82e50c4224fa658c58d00da01ac03480670ec610dc07a894b124e244c39c84ed064a32c4261885510ae1f943ed8861114e330c3aa87a50c461f4c38d89469963020c04482cb1235302e2958cc5006a00c42c185b90b12012c02785b1192224cc3988729125e16342a48787181632c448984ef197233346678cc2999b13bc66688610fca21546688c251235334643187db10da0ebc491877d0a41333e43087e510aa1302666c4ef0f520e2c0368067009a23b465f891b1996139c059891f05fa0cac0e886131975332e39c874112960cbc48f4cc985fe013447684e70166247c5b582fd0656252c48b81d10eaa1b5c663c62b128d32fe277808909862c7465f4cc5809600c403f811699871d8c17b894b123e1ce4660c0b309cd32fe026803305fe0acc14a8923071208ac65ec6e1127d32ee230892a9973012c476807b018132c6497806900ce23b44648cb1196e03bc65ac07b001532c6394806900ce012c4768ba312961ce42768cb101de03dc03d832d018d32c60348067010632c2605c729125e1634036806b00d2019c3d28719128e32d44898c0b12961ce42768cb9010632dc658c4c30586215407a87e5015e32c265cc06900ce012c47680ef01ee0b9c65c4c0b8e5201a4033804b11da1d8c605833b196e03bc65cc07b018d32de01888c900ea02aa65ac033006213bc657894b0ec6302c20c891b078602241fd84c3123e32ce42a874101661f94658c86109cd32be277838b0e721f4c49383f10772247c48d831301660a4c04484e7195b32b41594c91801214ac25d4c0b8ec61064026804b075e))) (q (q (ReplayFast.packedGroup 6 0x34ae3a089ae9a531cf45274d2783960bf2692c03f007a1afa691c4b50ad61e345f884098a7e09240938adf0085101e2ec861c85f7102402b840685e70bec39582f296eb1d345ba4d218bc21d3464e4d1f84ce08aa68ec57f0afa010a68dc5790af6010a68cc03f00820f0a68bc7430ebd345627584c09a270b341648131014d34461f780bd05ed2b9e5738d0f8026181a686c481095d32d61dc8cb49a170a5c684c3d105ad341e3278ca0913322643924b6f80322dba682c6df1a070ff43d44d0184fa1b7c38d4cff801e004c26e4cfd8c82182a67dc4030f5533d612083c299cf0a5414989ae99ab242c02e4ccb88de150a62fc74118be335465c4cbb962a0ac2651ca270a0a27e264dc00f02622df2643c00f0026137a401c1e912961f6c0748565126e24fc3dd87d112a633b44a340b7809202dc3fe888f100531de14a82b098db0bfc53c8c03123d2fe61fd82fc971322ec3c24b0d85262b1216ac74312a507a649f87db05aa15ac0f48c89119200d4223892b00da019c22e4aa1919223b463b42d5954232243a28031006a162c582892a83d307a46448b0d154224dc2ef87db0e8a013401988c911da2e244a786a30c0a0b543708bce85ab177c30c82d5190d2e265508031006a1dfc2c58aff12552c36036806b0d9e2e2257fc50516192a86644806d00ce24ac45ec50b08c1216645488588fbf1b843d341e9991207a465d42d582f62a820f4c7450fb603a4464803505aa176449d87df15fe15ac497844703d2326c45e47df85aa17643ef42d585aa2bfe018803518da2fe2440c8a91101215e65c891e85ab1f6c46480350ad633ec42b8c1d15f224ec16a84471935215e3a28cfb0ec20bfc42b832f068e332c48f891301661f6c2b5892f09d2013401888c9009e1524260861719ce215437a84b9117e33d4053883715fd215e2a480e90e8a1f6c2b5892f19f61d8417f84e9009a013c48d81df1226187430b86f50f560f3c1728857123d07a63b08947006600d42f38ca30d7e1e2c67e891b011207a267ec04d00960cbc1d78af7068a101448b87ab0c4e0b5267dc62f0fbf1f7c49d48099152202267cc09b059520fe429883e990f1ccc33f8189190d33de33d838899eb0f3c07487aa99e7012c0188cf180fa0452677c5d919d30a643994ce7919223b463b873298d70d2421647db81d201b40348031006a1f6c63585d50b0531ae6748575126e31ac4a587e1127e30b46734ced8dae33ae3a487a6997701b465d4cb5875e1012635c7db19692d0e0358069079e31ac5a1843496db1d145b64c6b80d601a46354ce98fb603a40368069006200d42ea858699cf01b43ed8cbb80ce32ea670c5db0e652c363238b0c99a71764663c74d0c2d32be67188c0993318c449f4b0d80da019c5864c8b80da01ac6704c85990a24fa643caad04513216318892a98f711b43414c1d8d5a01b403586410e392c6e2ec81a90c66181a42ec85d16360aca3edcc7b0fb63072640c0b3061632e41ec8c41951e0b6257bc06b00d20d0457b4865801212ea42bc0b30e82022414984c305b22a7442a47db926631ec0748031006a15243ed859512a6219442b85889823190c38e4aff806600d416e82d9036e0a4414982971236248c1d7878b059e1afc2fe85f90c392ade319860290af215c64c87a694f30bfc6288aff1235215e60788568ff71fec0244857925e244c42b89270fa632144a34857956e1ce4274893f0e921eac42b8ac7107121966098c7a90af0f3c1f883eb123e320449147db98f624cc42b89530eea304439c84e9009623b42a487b90f7a1ec44a38927129e15d4497892b0a1a244c43286230eaa309c3ed891b14f20312432c06d00d601a438e8c870f0e1b1c21983cf0f3a230c62088a90112219448d8cb914f2247a641c62d0c05304642b895318f6334c606cc11156f0c94189831f124e247c53c891a90af31ec0188035181a215c641862309d203a4035806900ce15242ba8c17125e24ac4a3850d0fa618ac4898927127e245c3a48beb0f56247c65780b3086e2adc19e8cc6981b31ec17f8c511236303457f891f1806249c1928c10981b31ec0188035129e16243e48503124e3034489485798f600c401a88571907304c2c4485789d21ce43aa88a71172215c2a48575098224ba63dc933006200d42c18c7b1916244c49b84e901d2320c4a987d50fa2249c4a38c0d182e339c3aa88a5117e2184674874b123e163c65c4ce9990a1e9a673c7350e762ef448f4ce58d5a1e2a60bc06d00d6188c60b4ce3917221b42904ce18d5a1c6266dc11318d132fe34485ea991f02cc0664c5d80da019c62e892b0a0a118262dc74105fe0d3462d82d8980301ac03483f112870cd421a48978b1a32e23f2c4f1126d03a6671894f19c203a42c6854900d601a40198031197e252c39c87c90f8e1f144938937128e15842dc89330ede323c4a187e510c221ac29180f9112e247c19983f1122610cc27a84e7015e300419483ca98031d2c026803305421ea41c486d105fa060c11548978ede1ce444b494380da01ac45288b519b6246c60086870e3a1c6436889430d1a24ac321893a99b70bfc39c833f067a244c48b84f50eaa336c495489790d6225c291872501f20a4c14b891b1662248a647c76f0b1a01b40358069086a10dc3d2838b0e321a1c3c28c8f116932fe670874301d2) (ReplayFast.packedGroup 6 0x35c61a78d709b331d2459c4d978c922cea693c2a31a4d35ae3a68d6a9a631d346984d11866634425a6c29b169933be3a68cee97cb17845f24c5185fe314259ec745167909d6031827495af177c56b415f80c2057a570c5e115c12abe3b68aae9b2b0d045c94d51867a3542686c06d1a192f660098bd8977b1d2c5de4bd780262f5a222c0130889009e00a8026895f01b425744b380da12ca258c06d0961029600780a48153003c05440a7801e029a055c00f01550a2e035828a851301ac144428f80d60a3a0b8c06902e105de034817680470054011417980d205e2012c015004905ce03481728183005c06040c5802e0312061c0170185074e00c81d2839f00640e740c7802e031a220c013088102b600780ac851b01ac14641b5802206d20bac06902e9075600c81d483a300640e844478026111a221c013088511260098448836700440d941af802206ba0d8c011036106b600881ac9a9701a46a54d9388ee11ba1e3c013078d364632487649b1313d465c4d6b854234c25d9c0410799006e49788d900360f941f383eb14362ecc6b582871b1228641d4878d0f16361c5be834b0af6285c3dd8a0c9b130a1c47e892f11b21ec43da8a17141a0d2c3a2864f1b121da26b5cbb300360fac50d8a150f7235ac50b4d8f804203d26c6c46b0a7d362e23586829b13143c2858025041608340bd81d49b0f0ea45b184369b030ea464b4bb3803623f449783e707d201745088d81050e2ecc31c871b094627da6c0ca1100360fac50d8a150f722cf450b4d7582de175a6abc5d30b9a05bc28c4d558d3a1e2a6a6c169086d2b7624a848d0e35225638a848f0e391d9e23585df0dc619f2042c46b092d006e44a8287050228545088085142e1d1400d4085925e23643e887c51a9a283200dc895050e285400d8623125e23641a580850ece28643e58a0d0a1627da44ac92f11b2284444a87490e8a286c50b87b90f621eec6aa8a14912b27dc00d86231676285c50888fd125e225450d87b90f621eec56e8a14912b006c3118d57141e2cec50b8a1111fa24bc3d486eb0dda1eac44a805d142a168c6ba4d579422006c31188fd125e2ab450b862513ee285459c8d5714352ab65088d8113ed225600d86231676285c47e892f11b21ea436f86dd0f5601742d18a0d155a1f1c1d48a18911b225444641ef83de11726a0c02101ed2ab621783491a821cbc21783490866352c6a08385054e099c556866f10152ab63018605155a10ec0d380429b030d2c6c04d378ce61512556c605033a2ab469b800a905f22a44174889917222226c2c1230861360e3a487a89b031d146ae4d7f8e861ea26bec129070535ee3a286169af3176430b4d59829e0e0a00dc01b13ed351e25585d296c71e2c5b1878c912f1a7c350804290c3087c1c0483788ce19f2405c23d045509662d087ac84af096412b82d68fef05f41c047e78a9a282a2e5c5cb0e390f8e38a84810e350f860a48434810b0ea43c5878d085e10c41218487025e010a00dcd47136a10440eb892d00360bfc1a58349067a285c4b0899b0e760a4c44b8a1b09ea02cc3aa88a5115a22fc43d883710c2202c16c83e107c632e42c980490ffa1fdc44788b1102a1f9c00f80cf01a202140af4d578f621eec56eca19141a0ea421984ad1a7a059c5e98adc9aab286450683a90f160ea45be8d4982da10ca44bc73b09ea1d5445288bf10c2356444b4d419aaa10ca44bc8970f5534e624d845c905b020c159401b9a8e26d43a0892f11b235044b080b31a72285c27a83130eaa229c45288ad117222fc43d882d106e202c00d8287050228546a487c51a9b28641d48d1b0f192076451881d037135266ba8a168037351c4da8741085e10d41c583a302b2266c00d82930562353416d4d399ad634e26a0c8d91ae2285c6ab8287142a35d40108d411a9135de1d4878a9aaf35c450b80211a8e26d43a0842f086a0e2c1d1816f13360a4c53383071aae1d526b8c6531a7f14443b44d399a7e0a1c13d8a151aba285c5088d3911fa24bc3d487ab0dd61f4402e85a3141934fe6a389b51a7e25840598741085e10d41c583a302b2266c14983051aba285c27a8755114e229445688b9117e21ec416883710160ac416d801b1a9b063c6a64d5d8ca61d8269fcd71050e09ec50a8d5d142e34fc6a48d758fa228326b9c689142534fe6ae8a1711fa24bc69f8d399a72286a6a0c50d02de03dc6a084309ae310bc21a83a902de28645068d5d0f8e285a6abc8a7117220b4158818f1aad35763298d5c9aaf355c1064d6f91621fdc0244d6d804203b26b5c745142135a60c281830701359e39785db0bba359611583809ac702cc4b04d61914e21fe45c887f0bdd357e37186168037006c010896101660c4c0684d4180de35026aec5110ec9356e11c83809ab31d245084d578c7e28426aacd4b0705354e11383809aa306a45c94d4f874610c26a6c1b70405351e6a3874d1421352e0a1812302e53526010816f0a1a03d26a3c33105420bd40e28a109a8b19243b04d4383ea10d26a0c3a3074e02aa69fc7a90f5612540a9805c9a7b12b438d4d3b8b26139a69cc7b90f62285450c8287075210ba69bc107070534d621d86029a6702bc1794b8b87120e040938aa88d7b1ac45c546bb8d76010435e4cc180fe3302698c1c505e934be14b83db06cd34b63a0873d138d)) (q (ReplayFast.packedGroup 6 0x18c0f54ec7986e21f2728c8d111963944762c51111ad3b0e4158ec1852a30da75fc2b310662c947474ebd947e1b2451e4ebb93da1b244f74eb9869a0cd44ac4eb78c8e1d7a75ac57117893ace09d82d89d632f2c4704eaf8a22394a756c5e3043a19fa05ac0b505b13aae14a839701160aca754c14908653a9e00280189d43176434d8ea09d4b176c35386089d471764750c62d0c093a7e5b28e9d832617b274cc3bd164e2b7c24285451d32137a204c78d0f1210242a04e9795161e2a691c56b0f1a1e2412484b5190e348c74b86a30d6e010c09381310a8a137c74dc4911b253a5e2b5878d0f12092425a8c871a463a5c098804315be151474cc0711b953a5e25a856b1d2b136c26f85051d2712142214e918d9e185a73fce7f1d1d2c7e0448b1f1d1f13e46124e8d927a1fba745c6070c06091c0d64e898d5a1c4a743cbe7095d3a0e3518e831a3a1e22742c9e1066a26ca741c6b90bb61e2c11d867f0d06124c5ee4e818d92280273fcc3710a939f64378d9a9cf7176c35187890f16180c2418e79826a160a73bc1cf1ceb05ec5734e7393f613ac4fb4e718a0a2822737c6410c0939b6517862f0e8a39043af4e6b8c5e39a632389fe9ccf0d343b44e658e8e2c3a731c3db05b1398665c89c09cbf280446b892b1c7d35ee2ec862f1af539762ec860299a718b46694e5b8e8e1d8a72cc6351475395e1ef83dd0fdd3956473894b1c7e294a724c7471c91394e3a28e429ca31d1c3b1833506762572727c5490a4139363a28a4e9c971d1c2848e4986761d8a723c5091c613916475895314ae38fc4fa4e438c761d7a720c50513f538fe713857f0afa2a2c71ecb270f1538ee37089d49c7314444e54e378dc22882499c933000a001c43d4e35905623ea719c54b189f313c4094e31869a1d8a717c8531b3538b639e8a1a9c570cec3b04e298eee1df45154e278f121e341de8a8a9c4b0a8c0e84e23852a38863fe8e1f90de148270ec7491495386e2c7899c9c3328342c78a0a9c2f2c742614e15968a31da709c7fd118538462a585209c1f0a544364e0d9c1a0c8c18c89749c1b25ec18e89969c17382c188831d1325382e4ba830712ed23ee1c688fa9c131ddc3ba89ce9c0f381c2c985951439381e51c858f1455381614b82d69c0708643404e01946a15345134dff891a11826fec227171537ee45987c911d137e605183b7059537de6fb8977064e25626fbc313062225526fac9bf0d1a26ea6f9c14f022d37c651c854d145537be5228629132137b60a481729bd71af40218de9887e18226f3c26704d606326f2c1c90c41378e11388970cfd378644b867c9bbf016c2488ddd8d0a23c41144ddb8c6e185a6ecc7710eda275a6ebc05100aa16aa6eac153018911ce24884729ba71dbc3b68a229ba328c42a68a229b9f0f541ed89b09b9337246e6ca570d1a29126e5c14f022937262f48a448a3b147449d4db59b6a29443468a3e9a1f00446874dc78022003c1664dc58bc616b614e87328b5316b402c85a89b87015402885ae9b831dc43b589de9b7f054c0604dab8872116a693cdab1a4d36f60a980c69b77189c3158a409b730b2c168829d035d009e03380269b6f36dc4bb830b12a936de190830912b136d63458697147936ce473894b008536c60008003055536be516854d143d36b64b180b3136d36ae27884f512c936a626e813309ad369e14f84b70e65241e0748569120d36963b78771139d368e14582431b4308dc33f4d9f89e222e26cec87b0a9a22e2482c009053e2412693ca3509e625ba5aac99f09e226a2570c03f0229243e008800f05a1243600c862092171824477c17d11dd24260c98af0920f14b42b688f10085241604d8903859a0b2c12281ae920312d4234852d0886135a47fc50511fb18ec3b248fb852a0c5447cc193056123de323876491e319f411e868491df08e40d6400b91ca002a476c8d911e123a646a88ee91b7234447648bf91d222fa45cc8dd117122ce47388b2916323ac45848a991c622a2451c8d71145228646788a0913f232c44f489d91c2227244dc8df113522664668898911f234c447487b91b621ea47ac74d1a4d23ce1f28b54918b1d14570405d91920172425c8c9109500560068014804f00340134023801a008a012c00d0049007602f801c803f017c00f405d918a0172003c00700b90016002805c8017242400548f191fa002a477c8f9001523b647a800a917f243400548b99202002a459c90b001522c6487800a9153241c00548a391f6002a450c8f30015227e477800a913b2414005489b9206002a44cc8f10015223e47b800a90f723fc005484b91da002a029c05300150146028800a803300640054015802a002a02ac0550015005e00b800a805f212c0174049911e01223f9c88f0fe520a644788288fd7223c3f54819914620623ffc8a30ffd1fa645187e8904f22cc413481b9162206a3fec8a90ff921b645c889890d722e443648439172210a429c8bf10d505064298140908f214c423480d90a62032438c87b10e1219e43d88668e4b22843924813913e1c923fec89b0e491fd644e87248283204c0a040498ffa0122017c7f5005d1fc63f8802e8fe71fcc0174ae58bc62b92548c76d1521366e3bd852099031d046404b6380d22d8a660c07d1981309e18f8c2699b712e466d4bf385462fca5e8c06b17a1) (q (ReplayFast.packedGroup 6 0xd347fa889e9fe7155c2c98ff2988f23443988c8711b22374395800f001a00ec00087ab0f5216346de84951fea232c076816300ba16ac3748c46a02323442ab872b001e0034001800120262284155901111d60fac3d587a90b1a36f424a8ff511960d34076842f02c6098402e50138682243a808c59311a2155c7f9cff51fe6232a7fac4eb19722aac7474ff38e560d347fa4e519ca23fcc802878c9fe73fcc475900fa01a2372728c8dd1fe623ac728900d8f862352728c731190e000c0008ff311d623747328e5b1ca21454326900b8f7e002a728c41105a603247285007892215127f9c731190e1cac01c80370f121e347f9829905420f0c5de833507e2399472d87a90e021254803900b017a036402e82610869402e007800d05e603b4135816300b9401e19a8039006e00046df8ded0a2a0bcc21a865304d60a2a7f9c78d11ba1cc464388d909d61cac01b8003000223443a0900511aa402c15d836d0f5636f47fb8ff3113e02cc0ae8cb9200e21a27f9c00f001a3b1407742bba00a1cac01b8003000236c415d8ff31ffe227a805c78d200a1cac3988003000216342c78a970f5621ec1b6826d0a8240260a68404a00f0c2c14880030002203441f80cd05b202241e888cf0536223a802c00300020ee41d482aa9fff36c446988d10e560a444878763077213a446a83d106163ffc2c690038e82400605982d9107a219c65c4fff9b62243c1dc88d50e561d8c7fd88dd000600043eb88e51ffb33b444e4ffb8a16235a7fcc17902e217040a387aa9fe7003c006800115da3fcc6de80ed1fef05240ba4ff59d8a1d8a7f9ca970f5609b42028151028e03b27f8c6a70d4a010a7f7c03f007a1b0a7f6c64d08c53fae1df83c100852bbe3c58789077e0f045774ba58f161e24302813517493fa642a885f153a203416c841301993f961d883b31fc93f9e41f87249fcb34740218fe3890a1e227f0cd230ad61e343c483b1076612140214fdf89de022442e84c49fbb12b42304fdb895a175a7ecc129070d3f5e3958383071208ec1e64fd5870608ec1c44fd399ba0e1c132880a9fa306a43024fcf96ca224265fcec7197d240625a8f810ac23c8c2a089010a893e1e2ba87890f1a09247c38043090217342eb84271f9b05240b84f87825a04c47c34fcb865e0cb46934fc987f60e027e3c37f0efa27427e2cec70bd13f0e3b8837f13a13f0649b8007000a22e2748c5df1d213efe19782f49f7b0e642a88ed29f770cfc5c9425585b2095416d4fb9838a0ce41044b4989b6137409a8b4895d737e45754fb78042117a7dac5fd0bfe12226eec72f1bb93ece2a484c29f63001c00b4faf82de03da7d6c6cf0c313eae0c78af09f53003c00984e09f4f19345034fa58a02396a7d1c43f1905322e027804d0df2322a7d0c4ab0bad3e7e75189ea9f3b2c9c006800f11a2232c0b7833301ed3e6e14284329f330a1438c4f9782de10c27cac4ed09cd3e4e31289849f2303447c7c80d10d13e36120828a9f171ff44224f8982de17425ffc31717fd3e1e2ba84e109b6175c2e88729091a11f43af844d09613e1624584b09f0709241e14f81896a158426d4f7f8c4e32fa7bec38b18ed2c2e3a28b0a9ef7142c5014f798af61e3265fc193197d3dde65c896a9eeb142c07486470ebe1c9c6878bdf0af62f127b9c5010ec509d6713857b04e92cfe35b8b3e9ee33b240c98938849b05bc199843081d303a41264f6f801e004c46c857509c103a6034806d01d2175a13ace271d2e0eec68d424d80d201b42ea41eb8aea1e320f3c1eb03ce093413a4ef9852a0e5c77c4f6d811213bc2624f6b90622b342f74f6989da28527b3c54f09813d9618e831513e13d8e31886169ec3155c68a4f5f8c5e18127aec477088506460c885ea9eb73c8c26f4f138c623c4a7acc8811d393d5e2828647087a2ed43034f0d8fb23c327aac4eb14353d4e3f487f09ea30a543bd8c369e9f1cb426f4f4d8bb219727a5c77d186d3d262ec8a4e91ef144447b4f4788ee15127a2c6050c12191c2204f4386362ffa7a0c43d09b93cfe3a2874713793cf63a289fe9e7739ac4fe48fd8a2223f247fc74511fd3ce66e585449e6f141477f4f35854a0a8c4744f259e4a14fa799c69b0c053cc630488ef0d053bde2ac8ef69e5f12e415287329e5b18b42ec86ad0c093cae1518f298bc61cca6bcc62d1af13c9e0a780809e4b053c2a24f23824a01c40524f21914e3c7e3bb8e0e9e3b1a8c3c84f1b90663c6659284c49cc70a5c7314f1788ea12ba78ac91b000a001c45047e78aae1f9a789c5d917053c4621e8bca9e1f04bc07b40ff827603fa786c13f15053c2e00388989e13001c4594f078c823992782c2850e393c0e0c985f09cb70cd472d4f0188d212ba1efc43d0c150f761ee83df15053bfe21e84d69dfb2d144844efb8bbe18d430b4841908220aa77cc08b056d3bde04584c29deb1ff445d4ef38c9a27ea74cc56b0f121e3425a8e9908113bc63a286209ddf269436489a69ddb1524775c38b0f193ba63c6878b0d722aca715c7471c553b9e32187149dcb28cc3648a309dc7281c31d8a4c9dc3176c3024edf830608a276ece0f10c6139a76dceb515162f0a75bc5111d6d3b664fa83d1138d3b5e5a282b49dab14445044ed390ba130a768cc3710fa17aa767c2a3054a22c2766c4e71d9721b44314ec980be) (ReplayFast.packedGroup 6 0xb846d888d1067e40d444f502f8006000481d88eb11921cac8178299067e234444f905d0f4e1ea42c683cf206941760018001205940be81d88eb000600043958db1205d4156303904f8c5a2272822c6291da140ee822800300020aec45987372076232417f8291002600343dd88dd186e22943aa88a30c46411e256845ca08b000c00087730ed61ddc45488bf111e410e34e8d76a077000c00082bb11661cc4009800f09d21374620c4ed11b123260018001057622cc62088eb2072000c00088c911da310447582bb1166004c007873109be343e2ba8cff8f762372620cc410e56343c82390551882343c6d888d50026003c39880010006232447684df19fe0aec459872b0dba1e9c2dc8f9d8faa2372687c00100061cac81748c998821cac81d88c911d6343c6d887a90f561b7c36e870507c201726d8c3eb07e236c2687d03b119223ac82184bd1f3a343a821c00300020aec459872b0e76236c4708b3987e22ce27cec72b006e00ec3c58789200a41141f88bbd0f52413c36f85830b4e0172687cf9d0e5e004c008860911be232447590432076000c0008c4111420aec4598039006e343c18e8307119a236c14382a107e20f2c2174d0f9a1e000c00082bb11660a443aa88a716ce0ac40c9905e9f3b2324475903b0006000462088a10e560e2c3c588bf0732223c1f58d050f521eac21886dd02920172464d03b1a1e000c00082bb1166310445082910e5e2324009803b00221cdc3d887bb117e237482e8899063a4184304878b0f12237c1c590050a92064c15882d316ce229c613875509d23e72830c00300020aec459873705221a1c34e88e30ee63b4435688de9da3064c768505da0ba40ea82fc8cd20bb40f481fc65111ad40f600680112079343e0018001057622cc397800d0022188c68788df0c5240fa82bc4ad08c540ee25e800300020aec4598c411142235481d838b073a0e3445f888f20ae416e3de88eaa0b30a4461c505182aa414282bc78b0d3a1e34395803900063414115904500ba0ffc3d59051829e0e12822c03700762b4482985a50b0540ee0018001057622cc62088a111aa0c64395903b11d61f5446e904f208a232c828905320ab017468284011b61414e2d08ad0a0a3003c006816502a203b2827c72b209b1ea43d5904b8dbe1b74824c5a300b94116001800111421cac14890450f4e2b4436f805d208f0ffc2018db0a08b000c000858d0b42168c02e8cad0802236a821c00300020aec820c4ed116540ee001800105761ef44594c41988223ac8188c4111d6000c00082bb116640ec487503f919a40f6143820ca0770ee481cc7b1117d40c60018001057622cc3de88d49883000c000872b188240b43d34c41a0620a64468890f0e5600dc007800d000216346de8c41206a232c07980ed0b823fdc20e87a9206f1b7c36e805ca06b000c00082bb11661cec14880b306260b64819c83d10ce3622620c58d0006000415d88b30e760a44007800d0b4605246cf80ed113e32e40598313188140c614c88d10536234c00180010e560f3c1ed88eb205f1ea4816c6d7113940ae30b90298c3a1b6c0e75025869e1d8a810cf8f019d407e4668b3d1139404e2ca88eaa01b238472988d6995b13bc0448cad1971402e2778c8085770aec00180011146142c729889c9fe71d04562437581ee03cc0a2817485770dd415d88eb11ba0004001900b0e5640543b04a6580060004311862f0c6a18f446f800b197e22621bac2bb11d600040019021117e0dd4398901f11ba236427582ff14ca1524148872f000600047f9889f201a1d7468788df2026409445082ab163e0ce40c98898a04b0a4414c834111a2320446a50138006000414d82a111423fd4468500d8e56000c000875f188e228a7f9c34d20190aee0008003204222fc1ba872b006e00ec7f982bb2026160c2d285a700ba0ff43d490238dda2272809c731203d0aee1ba80010006408445f8ff30e561cc401b803b20261ea424a90230dc21bb436b805d0b4e054c2c18cff0a12227c15d8fff0ec2184c1794fff8e561cbc171875d0c390aee397803900760aec7ff878b0eba343c35f50138002000c81088bf1fe61e94809889d02aa1cac397902500b61014813c2ed0c414096395872f00ba09a43104ff38e561cbc01c80130076004454b87ab04da3fcc81186e10dd61b5c02e840305761e2c35f862f0c0d408e001800111393fce39587ab152e09b4001800107fe394602e86eb113929963958731000600042c685930b1e23ac43d8a970f5639441368a6507fe0dec811805c94cb2a5c39587ab04da1cc44648039006e00ec7f9840300ba2994811c4930a8d3fce39587ab20262a5c1368ff30e62101415d8059029a1e2c379866d0a8d404e1f583f11b620aec809502186ea1cc401b803b0efe162c80fccff203b141446b501b8e5640661f587aa9ca31cac398803b0b1a164c47587a70f561b8437586ed1ca13fce395873100762a5c5ce87ab0dbe1b74728c46f00ba05342a3437591ba000c0008e51117e0dd43e788e91fe60cd43958760a02f194c3b243758002000c72888bf11ba0dd43e788d4a02b000c00090118c6a22721bac72b06ea233c1a087611fe7235c0018001188f18ec44e437591ba1cc464388d90002000c72888bf202223442ab872b055a0aac1ba836d1fe623ac3d58c470b1a))))) (q (q (q (ReplayFast.packedGroup 6 0xc000878b0d5a41f2620c00300021ec445f83a9060e1cfc0008003117e064c31487bb11ba31046b08754988307ac6204d0f914e0a4c43648e3a10a238a67fc651208d238e4688293121e3674475873f0006000445f83a92066227c3dc88e51a1e236484988e30aca33fa471c08909f61e3c34e88e30ee63c62849c8d9011213ec001800110f61dd478ccf191025343e687878ca123004c007856b20df12d426f50678a460f3c424c0f907050e861d087f3109140ce6ce88eb069233fc48783a9001e0034000816f086203b41f480c6921f23446ce88d3121e41bc81988cb11d6000c00088b3117e1eec46e8777052e1cfc7f3800300024194450830707b60a5c39f82d9015e419a81fc001000623b42818f6ea067000c00088b3117e23ac1ed82970e7e0c4c81f88ed212223742ba8c87096a02cc43d82d90b2a40ca81fc8eb0002000c45f88b306264194450877707b60a5c39f801109f602247f382d7212640fc46f86ad1d462272849c003000222cc475907d8f72002a81fc00d002206dc81f82b516ce229c3aa86230c5241f281fc1b7001a00440c988cd050e40fc10350918f7623aa837c0010006243c45f8d9d11d6234483288a120de23748488305211d42464658ec52119423e46983db052e164c83f508d801e0034000834d01ee03cc0b180c6a1133b14465506f8006000483288a111a61ddc1ed82970e7e41bc6d8908d0a1e422444f887b0166022464b82d907162cca846c00300024194450906f0e7e41dc44f908b90da20e4562508991a60f6c14b8003000213a4287889f210f16548015077869a3eba6d8c003000223b42808f6e921f234c6ce88d11b6241dc4679085121e239a842cd9d0f6223aa83bc8eb0006000483b90838f6222ca83bd06f073223ac1ed82970e7e000c00090770a02143c46c889f0166022416c8b3396660aca83bc8eb07b61cfc001800120ee41d4001800106960d3444f90150006000444c906f055a0a5c009875f0e4e02cc74582d911be20e45b38908a0ef1da480a88eb0006000483ac7b300153ebe007800d1f5d41be007800d05fe0c1418388cb11ce39462878fae9b63367447587b511b9367646882bb0072003c00180010022394483a8db1117e41bc1f583f307ea08a402e8d9d119e0b3420c82ce9b3b000400185a510f61d042d08d9d0922234c3b882970b1a0e6483b88a90d021a1c5c4c7fd171141de14b9080a0df00040018e5120e5419e83388d6a00b1f2c0054db19ca2234483b8db111ce35fc83a80011b7a234483b8db111ce000c83288a1060a232c8379005119a2cf417f800d00220fcc0ea8423040542063fe8e7ca0ef23447289075000236f4001908120ee22ca840c0030002419445082930b1a00dc01d87430f520f3c1f983f500ba16942d088dd20fe232c723906f0b0610743c6507f89e6400a83bc0030002234483a8e5120ee0f3c839d0730f5141de001800120ca228439d829320f61ea41f583f307ea234c02e85a50b4221ec6cf877d0e4a21b441f88a705ae1d540db86230c3e238283ace510006000483987a6a0db13fc46b502d8842174280fc7290f4d39464688003000239441fa902d20ea233c0018001203e22cc46e8003000241943e388bea05b000c00088d11ca2407c459907720da2f34816507d919a0a1c1034bcd8c46004c0088625179941ee001800120e541e62d3853ea0db407c02b8003000222cc39d83071b3e1d5445382930072238437088e3045641b443650779ca2000c00083f520eb168c3d590738e922272838c5a30f5540b681688e4a03f015c3a080030002407c0018001121e228414980390026004447086d70dc2002c471822b20da29945e588df197f189c65f506f801e00341a680eca04702247de490f8576003c008890e9ca3408c728506d8576000c000876d0ef622fc836888ea047000400190229ca3000c0008e50a0db0fac835c3a90701419615d800f0022418e1dc82ce9b630aec17f83071b61401615d82ff060636c66e388ce921f0d0416648c987460e0215dc00300020aec45988c900161ee447587d111ba1f4c474890f05322ef46d885a120c9243e0018001057622cc464800b0f7223ac3e988e9121e40141f983f51ca1401648790630006000415d88b31192002c3e988e9200a1e343dc88eb0fa2237439587ab0b42168c2de805d04c210ca487c00300020aec45988c900161ee447587d311d21cac48787a8a0d309841454db18e5636c43d45067801e00340b7850d01dd40d61b98228921f418c6d89005206a243a832c5a320460172831c0030002232400582bb11661f1445f50618a1a235a7c2c16f0ba2174c2868f84a0bf1cac1f5905d8b3a1eaa82dc6ed00b941560e083ed05e540c6318889ca05f089433f48c98006000415d88b30e56232482d902f0e6e1cec47588db05c21ea2817d05b205e235446482ff0006000415d88b30e561cbc81888eb0f4e1ea40aa905511be417c82e87d50c4618a446e88e1119a414c30c81c300b9417e45288c920b61cac81888eb0f520b8446882ff079e0a4454e82d7036e000c000872f0c42227282ec00300020aec45987550f921f5427488bf11ba13b47b7505580060004397801300224152818d02f2061416e81788d50006000415d88b320ba416a81dc77910d940d6395800300021e9c3d4858d079e) (ReplayFast.packedGroup 6 0x41a988cf11a6002c4688297111e3e743e688be91a700040018353119e0aec0078011059a0d1c44f88cd059e3b1446888d311d62af445f83af211e321a469c0010006227446688d3190f3fec46e4c3182b230c2469c8d11d8a0aec007801106a6233c166800100060d1c44f8c87059e238c46a87cf117e0ebc67688d30b1a0a5c83f4c87879e3662466c8cd0e822342466c353119e238c46a88d1000600044668297111e3e7445f87cd0f6e1f243e788e511d6239c46e8743190d3e7615d800f00223dbe1d782ce918f234447188d507b223ac3a188c69d63168482448cd919a40344734df38aca16742e887ab028e05c25e6c4ef1971233676288e311aa000c00087d50f92237445f8f6f09da37cc3aa8eb1179a23326f9c8e311aa1f5446e800100061f4c47287bd11d6229c44e8ced1be621b2762c353119e0aec17f8dc69d6318a475888de87371544261435391c623541a988dd07361f0c475439b800600041cd835311ba3b14473874311c623543af901510093b1647188d506a63e721cdc39b11963b1447188d506a6237400180011e193ece370889c9eaf18e430c4dbd844a0e2240cc7f11032065a532c6eb20b52386131867e8be709b420643538736232c1a9900111d6238446882930736232c1a980010a1e3ecc1a7900111d6404c82387430ebe3d5c3a082bb0026003c006859d1b7a12ec0778a650e6616f42e1878908b640542f98658918f238c46a88d1057600dc0018001079e0f443d587a9111e16842d1859d118d411e4708df3857600dc00180010b42168c2ce8df300ba21ec3bc877d1152223c80ec22507fa0e22470c50f0e8600ec3d387ab04da23845b686eb1ca6017425881650ba9404e0018001117e238c46a8353200223ac3a1839b1196143c3e688e5202a1d7a55ec8e30f6e2352532c2bb000600043a2875f14ca2af4454500186a6238c46a800300020e6c465850f11c22db47f4c7c100150f5e115838686a70e6c465906106a502d63a0829306020f5c05a4353855a238c1cd88cb1f660d4c0018001116623543e99000979b000c0008bcd11ca3fa4451500191ca235c7f4c013001a194482b4f578736232c0018001097a140c81f88bf1f52158443d876f0736232c7d988e311aa0e74468874105260c040078003000200443e488e7168a0ac41a788990326237c7ab88d69f67003c006800101e603dc487c145018d105631e87648737238c0018001073622cc48788dd082a152415688d5007200dc00180010fa61ef43e488e511d622fc3c683c320f6321e8298d0500ba0ffc8384415800600041cd88b311a21cec15688e301920d5414988d5060200340088c8711b2022427d8c270986188c42a885f153a20d415982b5082a0b5c0db81db04122332643c90f11ba000c0008013001e321c43d84b50ac241b426c4c8791c623544688fb307b223ac000800307a2223c1e7890f11ba0e6c45980c9055a321c28f890f11ba000c00082bb006e16842d18df300ba0e2413390729f6723440018001073622cc39d829311c623541808fb309ea40027d9c58d2026243c46e800300020e6c45980c9055a238c46a8c87990e1f2445f4c87897a00e401b85751ede321c3c68729203e0f0c7fc87ab0ba60ff41ff848f00b93c363ea88b2921f000c000839b1166238c3ea88d48737234414988e311aa0c040018001121e23741cd88bf1d7e3c344764ebf873a02242ab8ebe9e1b0e6c487901c918f37cc02e826707110e6e47188d5121e2374468829306020aec01c8037000600043a084f301660e6c476909110f6163c64084e711d621a43a1883f05b20f3c1e887ab0f52223c24a8df30b560e2402b822b0da220163eb800a8737234405984f30e82238c46a815d05260c044638089019a201c4028b1916ce2a745cc8c2505660b6412a84e70aaa15641cd8f0c921f234414988e311aa0c0400180010166419c6d8808909de243c656885d056616342a4883311462d7c2859046921f419c6d884ef0112234405987410526238c46a8301121e3fa47d950679ff6238c46a8001000622fc1ce82ad11a2032414983010026003c833854910ba23b426e872911c623543e687630ebe2394842c64f06a1217604484ef10ba3092833c8e311aa0e7446880b305260c04009800f09c2236404484ef195a0acc2c6883316be411e06681590ba136763b1875f0c920d42487c00300020e2c1ce878d117d238e4688003000200446ce88eb121e238c4738d951142411c45f83a90f1a15248338db1192e41dc43d889f196713bc61285951965419e48780010006411c45f83a911c6239c3c68549002236544508d9d11d6234446e9085211a227c2799066a10b237427483a90f1a1524001800100223654450908920cf164c149873f0576000c000830501664214476909110f61dd4273886310d220fc16c886b20cd407680e9097806e004c007803b09ba3ea425a8586a12b033c63982daa1271c9c3af50858b263fd283bc50f20ed41963268768a08f000c00088e311ce367447588e1114618ec009800d0f6a1ecc46e88e50a16415a81ec64f207940e60e786189883073c31048e39b3a23ac000800311c6233c832903891c7243c4688d9d11d6000c00088e3188240e2819c013002223845e5863111ad3ac600980110c463ac2620c0030002226462088df0752)) (q (ReplayFast.packedGroup 6 0x22a409c84fd00160bfc1a0833d067e0ca44598899113e236c39d862b0f16236445883eb111e0a5c3bd87d1117215d447684fb1875233600084fd00160ee4425803d11d610dc1a088b3119a2092532c29710d923ae1dc812f0f1904e627e800b077210bc2198341067e22cc475812f027123ae00084fd07720144029805510963a5c0b9907d116220942de87ad0f561d2437944fd877213f4473c6b50f1513f61dc84fd0f19237e095843289fb000446f832911b60d04459873b067e227c19e889905fe212c5e4887b0772346c45c84fd0f160aec5be86ad115204cc44d81af0ef218a416790590ea92396097817291c704a408b48df90960ee446f8287050a1e2c0008b7d0d5a36e4099878c91bf00041dc8b63086d237644085e891b3000442588d916fa41f246cc57b0f7622e246bc7b9116123562ef900c91a3177c467c7490c410aee15d88b30d3a002c09c80010d3a002c42586ab119b346c3e888b8857700044258a8b07821a8c355805300aa0aec3c68ab302662f74177829b1f663772177c2cb059e0d140d742bb8d3a002c15d82ef11d122862c984eb19010bbe458869d1fd10aee458884b04ea1efc45c4275800209d2139c5df0d9e186a09cc7c50fa622fc41288e880bb02c42738139019900ee2738c31019900e619883e51ad5004e0008019002e0a44149829511b6223c3a58bf8801b0fc4001c33105e500060018001001a2272008c64d001f142c3af400d801e23ac46b8273001a239c31d8e531cca142c807400d801e23ac46b8013001a238c3dd88e511ba12b431b845c801f09cc00180010e96003c01d88dd002222cc47187d511ca2ce447440118076237400782730e96235c01c80110c76399446a87d711ca1b5c3d48abd08020a245df403b801e235c02e88e7006f142c729400f801e09cc3a588d720660aec01b8003000200ec02e88e71b62142c25e8e491cb637cc83984bb09421ccc55e85e50f521eac3748eb080bb09cc3a580030002238c46688e511d22ef41f888a0807709cc3a582bb0006000446e803b1166238c3ea805d11ca23a41998331177a0fc46df87a905fa1b7c0e8403b91ba09cc3a58003000200ec467800b0fae0bbc19a88e8919f09cc3a588d720660aec00180010c9a1b4481b875f0bca100c28287330f56169c25d403b801e233c139874b11ae00e401b8013001a00ec3d387a9157a0fec1f8848d0b4a0f0c22d878d0a0a160a466c2730f7a23343a588ea919b238c47287bd0faa23ac46e9053157a4132450d04b0f51017600180010faa1eec02e42ef800600043eb87bf00bb23a402e88ea801f000c00088bf001e23543e487cf11ce23747fd88d70002000c45f800f11aa1f3c46e87c911ce1f344728013001a41c2007c001000622fc139800f11d61ec43d987b511ce239446e8335114609362859064801f09cc0018001001e002c47188e7066a371c126400f91a2237413983f10e96000400188bf001e40cc46f88cd11420bbc4598739049a0bfc19888990c52064c3aa88a716ce2bc44478d051d621eaa126c8d111ba09cc1f8874b057600e401b800105ee415c1e58431049a2992177c27305760cd483b8e65207a0bd417782f691a309cc1f8874b0002000c45f82bb0f8e1f2c47388e5066a40f417a88d105ed232e3278768801f000c00088d91166003c46584ed1b3e23b481f88bf0f923ebc47448d9801e232c2748e4904e5003e00784ef11b1003e2748273000600040078fa9117e13d447387471f4a1d7c46a87cd114619344724faf9f5209cc00180011f4a22cc27a88cb06663eba7d4c00f09d2425a007c4e91f52000c00085751b3e404c00788e6a02713a400180011b3e404c473400f89d209cc46e84f311960cec007502f8bbe1b94817508d8dc21ea2844c14b018141fe4538b6518b141ee38185d296eb18e45ba43d3816241ea0a0c0fd07a6050283dc59709cd41ce009800d08b541c62568fec91a31ea43d5815311a1238647081d0a0db059c21a405d84e60aec1f88bbd00ba054c17b405d84e60aec1f88bbd05ea1ea4135805c91c309ac4704faf8a063eba177c2730072000c00080c105de015c0a281d1086a18d41454abd957a09ca833c59509cd41862528712a0b70574066505784e60aec1fd87a905ea1eac1358eb0a093155c747400f806e003c0068374a08f0fec3d450158b1e139a809ce5b04e529960a280c091a3000c53288d080bb125402e4d3b8e7a34ea6e3c2bb1b8d0046139800d00223ee631e8fb8a01b1d3431050018a7e3e7624a867c9d8b1b9c2d287ae99ff1f140054c8784be0a3255ec40108060172471c2730576000c00087d30f721f4447488eb11ba1d2c5de83f11d62168c3d4826b05ea0bf419980c091a709a40e848d184d60742467c2730576003c008832f0599233613982bb001e004419482cc918f059c2e7435387e21ea2139c003000209cc45988cd11c623543ea88dd118e235c13982bb001e00441a988cf059a238c06483590002000c45988d50faa237446888e50026003467f48d18006000413988b311c61f4c46a48c7a0c2232a139c8e311aa000c00088d3001609cc46387d711b909ce47188d5000600041a988cf0576003c00882cd068a2264469800b04e60d1c44f82cf0716233476288d10e8202cc55e82d91076213c20b815d190d2af647188d50006) (ReplayFast.packedGroup 6 0x18a4493893f1256245c2868beb10ae244a53cc0e9114e2c642748c2e89971ee44a342ed8fb61e343ed806d00d2174c5fb894b218a1a1c074851d127e1d2459c82ed05fe29e46368c51123e249c48d83230532245c0e28d310f4a1882176c93b18121ce42748755114e22945b28a9d05da032c2f542ed8e9214740268033211a1b8446881b7219e3ec41fd81cb05ca0bb40e28edf035e132c16650cf879e0134025804f123e32d416b82931e292ce60748c13167143363198a7a96734314356894717ee1f6c03680690ba603a4607894b125e2ce448d83b90fa6249a865c86515a543163ed8788a18712e442547db8aca1f6a85bc2cd00de344a7a5c09301d93ac617e81f905ed335e2b587da9917044c1c34c3d8d1a17aa616c72f0e4e0cc417b4c29812a146a60dc5110a0a02b25fdc63b08c12f4608985448cd701ac0348c288a3b14742ef893e8a3b2f444a7866b129607a43c48033006a147461686be90073a4c26f451d97a2253c335894b183a07a40368067006a24fc5b686350a3a200c2238bfa90071cb42828eb08cd72f444a7866b12a61ee44a388030bb2176c64548038cd6254c3de89270f72251c85b873717a2253c026804b009e24ec401878d0f1220941d486870d3a3c5449180cb0eee17c414a8ec68cd72f444a78727009a012c019804f006a2be44a387d30fa2249c49b8c6d01d213a439c8c2d1276200c604878d0f12209460d875507521afc3358f151266229449187a919ae3d2a616c5d9127d2be649f8c2d15f12f46036806b006600d43bf90c512a624fc2ef85d90d862f444a587c5187a251a5e8c93f0efe2f444a387cb2185432621a83eb0795431e4318cb8a18b1ec43da894b218724dc5fbcbf701d12f462ef85d917a1335e149829519ae247a5e8c63517a143066b481cea17f01a4033804b217b03dc07a806f018d187e393861ea1771d3439950b98142136a85bc7bb01d224da85ac3e52166049454350b386520b2a858c2870e2942be3a3864f215b0ce43b050ab875e0a6c1c0508d8e924232854c6890cc9429e17c88d305ed42961138682a13b0b3416481312139428e14d82c921430eac1d68042a13f0a742ee82cd059218143038131090a427612480429563178c336824715622e2a84dc7270cfd2c5e31e8b16a1331cac1c18389026a08ec0215097868a0d1c0114c2589de3092848c5dd0c11423e2438135008541de0918116a0e741642bd8d1b16fa41c61d8878aa0b31e343c483b316f9415e54583c10f19413626f8601059d412e25684ff0b9940fe0e18618a07b0a9c15488daa06f0fd43d550358dda0fcc3d45033923e001c00288daa0630a1c38e501ba02627cc3de8a62a0271ec43e489f49a1327cc4ee8d091389403e05082caa01b1d3431b8e90a00f026c05181169ffb12d48038bf09ff701ec6df4ff19226001c002889e9fd70a4c18082d69fd301d40544fe5826202927f0c74105b202cc4b44fb388a22f627d8c03300620fc41fd83c289971a143998075099614dc25d4c17859a01d46894c09982e30227d7c5df15df1b8430b400180022bba7d4c0011fc13e1e0008fe495d700045754ee980023faa76dc0011f612cfe0008b3e9d4f00047f84e9780023a5a71fc0011c7d2e960008ba4969300045a44e9980023e1a204c00108113a0e0008ee89c7b000476d4bc380022f0a713c0011d4d37f60008e989bd700046f54df38002389a6f1c0011d0537860008de29baf00046fe40538002014a6d9c0011bc1241e000890680a3000402840178002005a02ac00100a900660008018921b00044864b6380022d8a6c3c0011b0d34760008d1c8d7b000435e4d1b8002346a5c5c0011715225e00088969a2700046894bef80022fba5edc00117b52df60008b7c966f000459b4bc780022f1a5efc00117bd2c9e0008b26979300045e44ab380022aca574c00115d1010e0008042955300045544a8b80022a2a55ac001156931be39c87550fa2305c4a34c1b80da01a46374c038d8e199259cc035006600c46d9858d18a213a439c891301122ce465c891f098a2c644538755183218ac49389170662300a59ccc1b10c50afe09a812907090aee000872b0e5e006415d80011c7a37cc6eb8b390e62212c3c688a308a2137c64d813115160afa758c44309bd38f60008df31bae2ce4398884b09ae12142218e3d16fa2a2c15f878c9c7b1cc46eb84db02621e326f9cdd716721adc35688a300021cc400a80551dfe10f427f84b32062117215fc2490e621afc692843909ae137c28382bf0149375e0008b3910961e1c2b5857517de22e40058dd70fae1efc47488b102722ef480d82aa9b8f141c0774b398f1215d445c857d1672002c4258dc70fae23a26e3c0011c79370e23b846c9b6308ec81a4c818002370a59ccb390f1130c609381149673000442588cd11722cdc4748b390f8622c259cc56b119a00046eb8ffc957b08bc12548d9887e137a466c5750f111cee2ef889c89fb08e411442bb8c3a227209cc00109fa0ee4029813905760cf414582430f150aee000813909fa0ee4029884b104a1e2c15d8243090e0a2c02186bf026606a4168413987721e3400083b9027210dc42588cd1d2e13f400580510f162cfc24386bf048e0b24168872b0e7605bc07188b916d21f44459473b82e615d4053413980020ee442588cd1d2e))) (q (q (ReplayFast.packedGroup 6 0x24ec42581a3190a00d2425c84b05aa252c01887e5122e0c9c4898311123e0bfc034806701763d2a01ac2d5129600c43f289170622247c14c82ff03be24ec28e8033006a0b2430283b91912248c36047e580620bfc49581df127601ac03381a90c96083216ac93f03be24ec495803105fe191c39b403183be24ec49590e5124e00c4323834105aa1cde3a2876085ab077c49d892b00624394493834115ee253c3238fb110aa2e6460287e505aa139c057851d0cd61a1c30281a318a601b4033804d03a2118428889131972313216ac1df127624ac01886470a3a43944938af7129e19ac3438605034607a406589370b260b5439b403183be24ec4958c990061254e19483f105e900c64a580cb126e00c43dd89528063252c872892703be24ec49580cb0a3a01b4035806900ce00cc01a803108c6180c64489230d8220941dc8cd70a2e0cfc21b4031a1ca249c3f28031104a308c4a7403183be24ec495843d019600c401a8c6f0b1543ae1ed8e04990b077c642893aa1cb43948754fb18cd61a1c49581df127614743018fb1087a24ba872c0cb126e43940ef893b019624dc4a3cc1d0fae251a3f2c92b03be24ec06589370fca252c57f84eb125d43ae06589370faa252a874c32f0ec1432600481a31a2533461808cd0a1870a9c3994c7d8e92185a637c0cb126e152466b8c6f18fa24ba85bc17b0c391cde0658937009a012c027858d0b1e24cc86187369247077c49d86870d46248a65bc74b05420fec17a4cab80120292644c1df12761a1c356892298570a6468990b70012429a491c94f0cd7032c49b8c2b124619ac0ef893b068232ac4a38f0718321d0c6444cab819632aa60cc6411601248e06590eb126d19ae611894b21e2248c874804f009a012c78a8c19125e032c49b877f10be20d43e787b5124e254c6008cb7123e245c33590c905260e2c1a68f4312253006065893703be24ec6008f07179d43ce4328732a1e3013c026804b1e2a306449780cb126e155c3b883990f0a22ec42c8fb0a1df032c2758936a1db022418282b2a1d71f3c49350e9983224bc7d8c0cb1ec224da1b6c03101560db265bcc5306964322629c1df12761924035806718a5329e0508c6786860b32629c1a918a531963a4873298bb0f647f54c238196308a617c0cb185624da60cc0cb126e31746154c0f8c422d0e0c281ce95f318bc3a28764954330bc3b2484d8e86391a0efcaf91686254c63281df128e2be40f485e7006600d43628ca683bf2be45a1895318ca2be45a1895303be1d0c28e8733109a244c0658937128e2a846078cb71c8e3062607c94715f2213448980cb126e303c1a68c198fae249a607caa1181e00cc5a1895315f207a43c480350bce1afc0ef87430a3a1ccc3c6884d122601a4033804b0ec61d84076851100f619640638fb12119303e5a1895315f21d0c4268913069e319c3b04aa19686254c57c8743109a303c48941df9542077a1b6c06900ce012c06380ec83bf2d0c4a98af90e862134489836d124e391c1a681df1831439e18181931d3a318e58a8c7686db439c57c81e91686254c3c687890bce00cc018803508220f0c1b6893f18c6423435f50e7929e2be442689131686254c8738927069a4322873c0cb0f9e24da872c7cf129d438e2789014a1c305f40d750df875e1e4286ec50709b5436e113867ea19301ac03480330062432421b4af99296032c49b8af90fc143660de82f498ff0f4463f50d78686141c0508d4095f32d0c57c8952909b213449f4bfb8da22bee1f587a8909b03244958afb109a2fec065806d00ce145c22d4bfb8bce00d4223484d925618ec57d85e710992bee4958b4312a6032c49b806d00d62fec4a587d115f6251a86ac29305b5434e5b285ea97f72fec49550bf852622ec41d82da994f032c49b87cb194d33161f88be297631d2436b8bb09687032c49b8b430f76252a625c06b00ce312c5f547e581961f925a1cb43125532260358069009a012c21a8cc5086d316e7238b6901492d0e49f8b43125e2fee282806d00ce2fea5a1c0cb126e2d0c3da894e968724fc85f8927167a245c027804d00962bdc78a8b430e8a316c644876098b7064c17f8335069a247c489829318f220ac54e8c5a94f71d3453d50d1835e0b22867c1b503193efe14c8fbe9a7713ac69d50c582f606ba85fc0cb0f8624da712c75709ad33ce0358067041a05ec1054c6d841a082c628c17b0365304e34e878881d31bdc33f40cb819624bc60980e8827b04f42734c2f8e8e42fa607cc0f127d30660348067006203dc07a806f0155305619d8764981f0d1c47e892a97ef0bdc71282f28197032c60780e8819712f4065894f00d603a45fb894b0a321f143d8894712a624fc31b86d71a79303631787609813103459cc18307112b160be82ce953f0c2c044839d05262ccc1764a79866234c248dc4b9153d215e0d182ce8fb7154426047378a3a1504399829b19e5132e05382ce85db0f6456240cb81d22fdc4a58c0d01962fdc4a582ed12a6431435684ca81971f6c176878d17ee252c4a980cb12360ee43de892681972fdc4a5893b0fb60bb43c689530e6e431407480cb10ae3052065c38b09d220ac452875518321894493894707521a7449180cb18ed215e5fb894b05da254c39b806d00d21f6c2e9858d01d213a40358067173229e43aa8c190c46) (ReplayFast.packedGroup 6 0x1c7e38f85eb14821f544f4471f959a22ac43e8a9d0e461c7c533875513863fcc4b74e378062415c8a28a8b0af61a7471b91371c1244e44e889df1c761d0c8a54e3b8062415c89b9145151615fc8a380311c6e415c89b8e0913be4514545857b1c76016c02b86e90b561e9a71dc0311c6e415c8a28a8b0af6274489b8e0913be1a7489c86a302661aac3c38e3b0f521e9c0aa914309223774177914b8fa2276a71dce3720ae44dc7048e3b13bd4526341867d04ce08a28a3c8651b89451671b878b075e415c89b8e0913be451484689d4a28b00c471b878b075e415c89b8e0913be0efc77484791c7644fa8a1c031000e0014447513f8cfa44fc340513b8e4e1e8433e4e378062415c89b8e290efa44ec3c38ee908f2450c71b867ca287177c510514180621b446d986810f5244fe2f1913d84ca08a289dc0310efa415c89b8e2906ba1e2c5838e970d3a1aac099857b025e44e450e87d10fae289c4f28743068210dc1688db903fa1d8289cc9d90efa289289bc0310ade15c47748e96a0af00c482b8788a26b00c41d78e970f1a04cc165513393da1ef45295131a036297a897c9c90f7a276a896c0310d5a34d45d2512b806210f477f86030c0e36a42438247008510563a28414a2531d0c3b148cb8696232a793c72f0e5a054c7935127806211a40218567020a1502892c7450c7a1862891c6ed0f5d37960a58de4a2431ec44d5511f825605c288ec62d0c2d446e3168618a233048c2e9511782160e1a586c6511619445618989929a2b152c68a48179036205a889c40308023c52888c16f0ba9443e328871ca21b0fd41f98f14a2170a1421b51098eaa0a5c61c510782aa174a5d3cba70ea9441601887150e260a142558d1b164e1e3a881c1510101440623090ff8062080401150fd8172014287dc4b10b9943e611b8288a1ef00c42e1816d112e1c6287ac1c117c543c60df8208a1df0f6c872c86d214b23043ce5089848a0e02558c03108d2042c08980431562014a833c33505e93ef6018850b0f6e1ecc4cb89a70c9a12b47de505b8062142c3db87b3132e269c32690651a7a0d341a5827f004637fc78a505580d21ea2811cb65163217a43c084c09f9300c432684ad0a163ef6832834d0696008c2304fb18c9a142c22c4fa3852e19ac3fa4f95932a0a5c4c94f4b88f211ba76fc9d3032625e276dc301062a25da75fc1510809389e2a3853f0252045270bc03d0b15379603b81149bbf00c40028eda8fcf1f9c5068551143936c62458475096534be1e385470a7e04a4241858a99e7070417a4cd781120c5c82d4cad82620f3264cc3390712060c0e84c8d997225c2644c15315fd32162008c5298df1b9c3d34c538dd21ea2626c26d0de5312e18084eb052602cc044815d1fe631cc066403b852602cc04484ef060a3fcc41c883d16322d7c43384c30a9200ea599cb331fe530be0188007000a22fa611c45f08c211f42234c1d84be082a602c193163d3006010820c961b00841054aff84d6013e018804e85db0c2c17646f185262c32377c30515fd187e01881250085186e30f861a8b0b1bbc02d86f08b03160401f8584979f0a547de42ed8e7a0bb25b7c29520452c361828cac95ff1d045864af7862e3afa550c4ef07a5253e3578fa2929712546ef49478e7a419a49fc7391f2923f63a288fc927717846f249378eee34ba497c5e3214924ae3a18f72924f0cc482a492385423f2248fc7431c99245e1318ede8bef17dc7494913831236c227ec17d09f9237624a87aa91a31f344f547e58f9a29223f0c031000e001444e466b911a2aba28ec8dd11750db60188007000a23a20f4c6eb00d218720efc0772111032e37088d080db00c40028007121901a60188b6e809f001c713404d943234ec53140319256077c49d8c99006100ce0d686088063032c49b803303be24ec018894f00da251c4a5404b901a217a018c033009e013402580311e2a077c49d80cb126e1474335839d0d0e1f84302892f031e155c034891f19a220cc59290ef098101a633586870fc224bc28e81df127618140c78069122630bc49581df127601ae3a3833b11ed01a6019804f009a012c0188f15073a032c49b831701120ae458e90488067013c026804b00623c5449581df1276249c036894b0c8e00cc0348913060a399448f406980660bfc0ef893b125601b44a586470a222a82019c04f009a012c0188f1503be24ec495806d12962bfc4978647124e032c49b851d00660cd41a6891f12260a4c27c808900d2253c33585570d0e18140c78e1718f101a6027804d009600c478a806d1296249c0198335123e0a4c1a6891303be24ec4958aff125e3074034838b083201ac3a187ab0b1a32b2035c0cb179e24da034c06d129607a43c6406787521e32019c06703be24ec495806d1296191c493806b00d21f94019894f191a0ea421b4033809e013402580311e2a247c14981df127624ac57f892f0c8e1474019866b1f621a1c42f8605106a063c0d68c7900120db448947e5924e01b4600894a80cf249c3f2806d1296249c1a58b3d00cd212e2ab8b1e80cf077c49d892b0c9601ac033804d041633cc0ea47e5989624fa3f0c92b03be24ec28e8b8280db3214065893700da1f8216ac8a716ce31da036c06d00d6322438e4035887a137a018c03105aa252c3f28917006a0c8c493403583be)) (q (ReplayFast.packedGroup 6 0x49a623e84830bad499e13d926587da10d2931c2870c72082a473c3bf11cd3dbe14d8f6ea4c312d47fe8d930a89497e2b584b51d061e243518b3f024e04c47fe85451b26137a92ec7d30f8a27d45e38a62a4b71c64389825b046e19141445259a02627c43db8a60a4af010c8e891d4a4ab066c8784bb9895a2ee2929c0210a1a03da928c4ff2489493e37087aea49b1cbc166524b8bb2185c3108633039d49260d282d0a48f09a40e74f638bb23d8a922c5d90c6244aa921c14f05420e246ac823b045549064c1862b146548fe1518050a47b1e243c683bd167d48ee2a58e8ea4731b7c3d45237804a080a91ac63f245948ce2d087a6a46309ec101522f880602fc17e522d8dd6186a915c403245302f41794f578dae3d5a5e7c08913922f3c4f9522795fe1872866c5d9219948962f086210db21b6c00352238662474a910c3e50705487e25885d6a43b2c9c3c7521b8f8a297290cc68917e9485e12f8718a42b00144585213892a05541368006a4230fbc034829906520fb46ef82f8a41f1b6436d8ddea41b27d43e98a5ca4171c6c38982430511482636b87aca40f0a641958d30a40b04b40b8520385320cac8e952018faa0db28ffcfc1000a001c8fec7d1001547ee3e48a4c84b3073402786eb04b147e61db8172a3ef18ac4c351f58266091c2438042a3e704cc05351f180461182146c20b041208fc14651ef8dce1eba679c299065633ca8f6c043087e135a8f5c5e1002d344e68980a7007a06ba8f4c23f0515479e2818e3b09b547960d182cca3c70734893c40105e93ed616682cb12063ed48e8424f8b3e449a0cbc24f0462065a2acc34902de03c2129c25303710e867fa80b318f21bc42ab85590aaa335c0ca83a0a3c3097414551df890e477c219842f025e0d34021823d070a0e046a581430552159408b51df890e090c0218129057e0e0c12d82a705161a7411551dd869610bc2188281025e010a6b7c6cd1add476e31c9030a3b30fd43d451d79a0a1ea436e8ddea3ab027416551d3838a1d3417c45278aa2149a8e8c3b7076a010a40bc8170a81473e25a8bf1102f14fc08584690085065e0dc8817032d47363968685239723c448b51c9897222728e3cba11746144432c51c586760ce40114861876221828e1c6530a0a0ce43b251c1a38225741868958a3830c9418989b09f9b175c7e685cca37f1dec3bc89cea3532fbc8d491baa37b14143268d16a3771e2c3c491b98afa3ba28dbcf7f162a24228dac23b045946ce1dc872b05921e2c4128247090e1afa8d8c7450c761d828d7c19d0c0d46b60cd82c8a3571e343c491a98d663ba28d3c1a30c114696011845a8447088c00351a38b561eba8d0c731033e0efc167519f830608b46f38620a33b1ca437687a8a32f072c0de865c9bd3465c1df83c11bd1465e39882cf232e13348cdcb3f0f2146661c3814d022d465e39880a3059d46561d383a50085464e3c8919187660ec4021518f8f1a1e241d98b3e9bd31cb40218b3f1bd146361d88d1ca3171ca439691898dd618828c3c3e505e9461608b8043029a0ec410d8380a3071ea43d58267092a00128c0c6d30daa001286ec09521b945fe51d917d8c52261a8bdca430c52263a847ca350a96289a018c031211d425e0189096a13300c484c509d80624272851c031214541ce0189072a0b300c482c509f8062427a13ac03104e9000601880009f5300c47d44f8780623e1a774c0311dd12cfe0188b3e9d4f00c47534e9780623a5a71fc0311c7d2e960188ba4969300c45a44e9980623a62204c03108113a0e0188e829a4700c46914e3d806238f25e1c031178537f60188dfc9bd700c46f54df3806237ca6f1c0311bc537860188de09baf00c46eb4db3806236ca003c031000d001601880049b0f00c46c34d1d8062347235ec0310d79346e0188d1a971700c45c548978062225a64dc03119352fbe0188bee97b700c45ed4b7d80622df259bc031166d2f1e0188bc697bf00c45ef4b2780622c9a5e4c03117912ace0188ab295d300c457440238062008a012c0310049010e0188042955300c45544a8b80622a2a55ac0311569238e1c38381029a238a8bcc6370db2186a8bbc04f0c3545d636b8c7ca2e71a743405171806215b42b48042a2df1cc425b82cd0336005a8b6c0a1025a04bc807873109b52bae19680a115d545ae12281b2a2d31784459516780623ba43c59165848e0b3a784c0311e11335601885a50b4e33528b1c7a915fe0bf28b0c0311a3a1b028afc72d090a121c26f515d806206a47e88607090a42728adc7270e5244aa8acc5d10baa11fc25850a180624282575c031201e0b345758245026a0f228abc249048e0b428aac09d067e36e28a9c0310c76117422c8511004545460188a8b0cfd453e01883b307620dc40218ab308d2150a785c0311e1545363a6861ca29704a46f25147a28e1f143e38a32a28f28d43e58a58a28b1f143e489eea2730ff41c082670f5d35660aa8d58a26b09ac0e74e3b806215cc2bb80429c6f15a42a2471f8e3e298c3b78a2a8e3f1dac3ba8a2883db00c482b9137228a1a8c34e878715161aac09481330afe15ec71b829b226a33741c3837f059e0bfc338866f044e063c0d782ef06560cf41a181ed03fe1c7c71d87d114ba1dd45124e3b944e1dd4530471f879e0dfc34e86a30d0e1c7c53487490c31) (q (ReplayFast.packedGroup 6 0x1a0fac28f232e07d42288059096a00247fe84db045b049408a41f580b20a3c02d81f50816465c97b85ff087e4874116859b25724b12116c4b51b1a12d402c805b081e177497c82a300123ff439981150e8e00f411682f0a5f30a8c85d52f780b20a3c8cb8009088600fc08a8ffca5eb4b7452752d39b924b4c3da8a2ca5e7267c3da89ac83eb465c25a828f00b6016400485a5151214fc7fe84650926045401e8125024e048c11681f525df114426d50e794a2276451f8a5b1316270434681f98732439a0fac4b5088617742ff92ef25e22a5c32e92e90e6606343a581f903ea10dc20252f18e9218840c28732a5df1774322862d252a4ba639587a6a52b1ccc0c6874b03a5465e94a85dd0bfe465c232848b09223d1422084510c86173495752e78e961e9a8cbd2950bfe1774147805900124b9c8cb8f45007e04542a1859b0f12191c95cc641255a281a8cbc28f252a016402d92e7081e102c2ff85dd25d24ae42cd84950cfa465c21d921d25154bb68e892eb86520b228cbc2a30882465c97552b9a5da01640048543022a00fc09381230882114422685cf25714bb615185ff0bba016c3b3863103961104975c18d008208b2974c059051e016c973840b252a00243218bc9088200fc08a92db0a854b9e94a85ff0bba0a3c02c80090b4a4a9c08a803f024e048c3c88f4525cb1104228844d0c864b8e2e7928aa5c31ce45255295851e016c02c8009088e0f1c222803f08a20454953840f0816396c1478059078e0024223803f022a4a549588542a54f16942a15295878e016c02c92870816150c2cd928597924b12147c05b054e0a3c9428ffd096a0df494a85dd0bfe191431692a6a52b4a1414792950c9a110c23b9287096a14fc31a859b0c9a3ff41b8879125bf293450492dd8f6a28ba969c5ef184226940c98988a52b4a147fe83710f220a3c94a92d325b7166c96252d98ed61dcc52a52d7883e1c6296ac33f201d4b4e14792851ffa0dc494a810b096a14fc23284930916010c3c88f992263496489852c1959e372294acffd021612d402c85a5250e1194245844308a2114c32885cd07f6010c1f5817509b6330c85e8f23033e428a942c28f250a19343208444a50b0a3c960862d250a4a542cd87890c294a5614792c1250a190c22084770c5a19142ff85dd054e016c94a854306fa06340e983e524b2281a942c6430b4a1b7494252c1851e0a9c02d8447078e1114020847d0c6e1944969872d250e4b542cd84950a724b040da817d070e0e8c7c252c1892a016c95c82a706de4b040c652d5851e0f1c943844708fa111431b8451252a173430a52878b4a1b7494352d38a8a14fc1b8859b0b4a4ae2968d0df258b4b14940d28114be1eec51b52c5947229843e38a62a583074c1f28f84a5731e4430aca4d0c2a4a063d887b514693e16144871885e31ccc0c682f10e9d185651c87c714c10a3e153805b0c2a4b047fe84b506fa4b2c14785dd0bfe19249628732851f0a9c30a92c1096a4b2c7fe83710f224a04147859b25710a3e1538615258212d49658ffd06e21e44085837d2502016c02c80090a7e1194221804308a2114c32984db051e06040cf8733014a1d1c2068a4d1f0a4a3c52452cf94c6164c51b52cd94ba164c519428f80b60164125828f083e108c1f28d95217a0292965c5e115854b0630a8e6b25814b2652792c78f7e28ba962c7472587074c0c652c18c2a4a0422383c7088a11f431d92b50b364ab43c492baa57f292495ec7c113d54aee52d8a630f7e28da95cca4d255b4a3c52e87b514654a3e3d9928e9eab3d5451c52a7831a074c1788732a51f1f2c51c527594ba1edc4f7476d8ed61db452b4615a5020a9c02c92a70bba17fc9478ffd096a10f421f837d06e2042c399818d008618548cb927504960a0432e528fa5624a9c94a928f25593d8651c8f6114354ad64978585092d4ab62ff85dd25020a9c220928508ee24bc2a1858506fa184c0c652a7a55a3ff495a84650a76122c22184510b9a4ab49538ffca56f164c51a52b5a55a3ff41b88791096a14fc2cd928aa56718540c645ed8bda27f2956d2ad2563166c957c78925154ab6222844708a211f494a928ca54f0dc495352ab85920b3c1a180a6a553437c94552a78f1e4a2a948ca5b14c61ee452f5281854e016c1fd85a5252a4a443a192810bba191c2ff862f0c921ccc0e984b5031a11041be84770a854a062d2929525221d0c94084b5153214fa940c5a5252a4a4422383c7088a11f494384510c764a04952d29d14994a8e3e687cb13cd4a8694f896109e6283294fc4eb09de259294ed29914914a6e4f187d714194a663e58a2ea52f1d044de5295a52611948c952938a860dc43c85291a52217fc2ee85a507f60a9c02d8ad52526192c0e9818d06fa150c2a08493203d4a4e1f58a07228a292a942c44108ee4a12948c5a515aa1954947c44d08a24a362e6928ba28e296c52f87d1146d4a2639c874113852b563a48ad4a50f14fc25a8447250b11f424b52838b3e051c2e75281a426173293fc44b08fa110293ec2ff060e0be4819527b80aa014c405822b04761e443d98c2ea4f3032c3f05277808611a46d95117a142445a93ac269081949ce0a58077018d49c65268551144149be01f8041079549b63218b829ef306a419e82d097bf3de45ef526b89f6130290ac0072429) (ReplayFast.packedGroup 6 0x4aec7d2859b20f94d4614c82cca6973b7c4ca530b896a4aec985845126954c2e9858d9309161732985c4b50a7d4b4e79c8b21262e4b4c207826d04be1c64226930aa69f1ec4526533f938e0c1c4d652d3a5a64d1c79c8b21262e0fb47d2934f0b364cfa9a7cb2125a612d4825934aa69b0ca448152d39e722c8498b92d3081e016c2d79340a5a74d1c79c8b21262e188c9a6934f09a616bc24a848d25ae4b1432786350a121c64142841b1b72293496992f3110a20d496e8a4513be25cc4c8831b12114d3e72d92c4a69b12d4962864d26973d7429f53479e724be479c93470c9a18d45268a0926931edc4f553479e7244c29a2c5bf0e314d0659084b500b64c266c9853ea1cf4cd438c4f39964212d40fa9261029a08b479c85a50f4a16743d1933521ce00149848114a1cf0534116825f08020fcc38c90e6a5474a8c99cc9ef0f9e28ca873c62300a601f494584db198211443ae863d1206281c99c92a321cd4ce64d387cd132d4cd6226847d095d3ce65909261029a08b425a853f08ee3ce2590c78916414bee0d8824a988f1dcc5004b21a66a2c841e3919703ea4ce49a092fb268a311a620c63d0e8a31029a2c4450c76293c95d8a4d0b361ecc9a1c0050015311e48d8c4708894bee0fa8b21266a4bec9a0d339078e465c841d08325b64cfe90a8005267b30bc99dc7b11e11420e48d88bf210622c283ed215000a41f47845339878e465c1f5932d06da001461784450f923c2499bc63b0fc14cd659083c703ea4a4699185450226014a53aca7513860c044f84a7594d629d2590c1f525221e24590533385322eda998c7bb14654c8652e8a390fa22982590c3c7232e188c590840f08164c842228ae1184214fc2cd92db265f193495d532185e20f1c2a285430e521cc425c8445002e320400c845126420be2590c3c7265a2b84590532d8b4a14fc610c4b900a92c869538543000a30bc2ce88ed1f8222a444d84eb0aae2c846104ae1800a2b84223532ba5b6001490a9083185d4ca620e85d6a5231e249485325a64a1ddc3b989d6a64b277c3bd8a56a603291452b8a5d18b2298295fc7390e7a2982948c057078e07d49918545045a1114228853f04da0bc431192bf1bb24c9498083ed243618ec3299303149e4aec2eb841d02da045403e844700820bbc82d89dd1486295452d89c5131e26ac14b8cbea0b71ecc873905aa4374a4490d8a610f662962116c07104594c061e393230a8a14fc9928445226218ec9805325888a16743d1928b0c764c92993ca5b13e61f5c51b4dd99bb227743bd8a54a64b330402953238972014a990c4210bad4c7e5038a49263b1ecc50452bba55a4aea621ca4314aa310c52d531b80ae4c3602d85aea5f7193422252bf84da097c17887189b93372453142f1889a11f422441ff807e01041e441f583ea07fc98b800705e24afc98692faa57f17742ff92bea5f70bc40fa81ff262e001c1fe926106e21e441f3825f04da4bec98892f9a6364be4531531ba4ea29743e689f4a623193438c930b88fa110a97dc2f103fe49841b8879103ea4c5c00383fd07ce44c2178c1f503fe4c5c003825f04ca09b403484b5261617742ff843d087e19fc0c693111b261cac930853f05e2049c091879112764c6c320875d0a0210dc97d8a06a63701a400382650bba0634395826d1276097c98e931b0b7e1c645258a4d24371ec490d531d84be09b42ce931b895e4c6638c928aa62f05540a68bf0a62b05b40215311896a002498853138a0216ba988c4db045a498297bcdb525ee290a987c7390e7e270a985d30b261b178c983530b80ae07fc25a800924c204541169309807e3ce6977844283ff07d479c81ff0bba17fc86792bf000e04440aa85431b2611a411384410cfe18c432186f6a57f0a9c134929384420632867c3fd07fe001a0ffcf39054e07d422383c7088a00fc020847d08a2114c9498155000e01a411083e707fa4afc0ff86530c9a4c0486f92d9219d4c06527927525f3296c3e089f2a4eb1ecc93a52f794aa1a2452d41ff82aa001c1fb83fd07ce088403482a7001244c486f80ab25b206340da81ff0b5e031c0798fcca5b31cb43c883710a894afe11082a70c76178431f818d036a437c8985293a526150c29f81110e52001c13683e707fa24ec898864d25074afc527476d8eda4b6279cc00925061cb42fa8447078e00fc79c853ea50707d497b844d08a24be42ff86470c864c046c99307000e4a0c957530784da099433f530185e24c040aa800700d209940c687310a8a049c09187910bae4a2a982c59d25154c062a18105000e01a4132818d0e6214fa97cc1f525ee11342288447078e465c01f82f100820024003811504da19f497c85450e5224ec9808653036a2da45b582faa6031e2412f826d031e188c98291310e320fb498053059b824b6696c8a62a607293c39f89bca603195c0cd9301148629143d88a40a60334a42f7887d1346339c61b52ff89da286a97cc009022a150c003825f04da0a3c1f987a30b3a1c6449d878925f14bf6329928aa5f3188c97c52fba546292297cd29725f627745218a5b14aa1dec34492f8a5f74a5c6da8dd9149228ec97c89c90fae274297ccfc5052e26c43eb89b8a5ef111422085dd0bfe00fc23b82f185e2465e0aa814d0a850bc6004800700d2045413285450e620632147c4030802)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac2b685610906110c2268ae124f233243a1863b0f4e124c2a38cc102294cde15182a500a933266648f1d25154c5e2788a369e3b1b747cc4cc9880a363497386eb0926332478e52799e1a364c7a3c0051e3b0d6c2a34f0d80b205346c985469b1b0fc43a5873305460a9479a8f0d11712b860fa87a1089a15ac2b0826d04be1e9c3a193188f432f5c0fa4379852e3f121adc129029a04520fac1f506b62b847a385f50bfe4c1c78e8d8d262e10f49bf8379096a4c1c48d91cf17e2015410f837106f619fc1258ce10e12184437b4379896a1e843d287a30cfe0de439947a1896a473c5f8821f06f619fc3d08ce09e3b3c741d883b306de010c23b86829b1b0d6c7a385f5260e07d493c8d8d02aa4cdc323932aa66f36340aa8ae106b63d1c2fa930726ee07d44514d8d86b63d1c2fa930715c207d448d8d8d25fa015479c92d98c621f8293ccf470bea2b841ad92790f4a1e8c9ab867f0a6e0de4670527995c20ffc1ad8f470bea4c1c0fa891b00aa49e286ed0a1059d3d1e57092d9096a43743c883b107660dc47a38042a1bb4d0496c931715c24cec86e937703ea4e0402a933726554e0698b937fa6ee228a9a0d2d9262e4cec86e835b0b4a4d0286ed33b25b24c5c25a8ae106b607d402d826d07ce0ff402993571eba114422690dd09b602647e685aea6774b6498b84b515c20d6c0fa891b239e2fc429f805300aa087c1b88f5d0f224dfc99d867f0bbe1f8299dc8b100a60154617937d26754dfe0fa835b15c2246c0298055262e49e600c9278a5b32b841ad81f5078e465c5e88d8d00a64d5c3d2937f25b21a0c1b78790a6ff111402a932b26fb193431d86f6a6af19f4340872d06fa15126c6c53f0a861cb41be868295c32b849ab81f5087a4c5c1ad85f5260e36344a5937b800a228a6c6d3071b1a228a9abc35b15c217d498381f526ae05544a580051c06191c321800b26f61e24617537b82aa4dd600287c51e114d5e1ad8ae10bea4c1c0fa8e030c8e190c97e8d8d0f124bba6c6c4b91b1a001297ec14d00a212e42a052ef917e4a4667f88b29c073ce4701844095c31e2497e81f506b62b8498b84b526524d5c0028ffd092a08b49779290a6af4bf40fa835b15c24c5c9ab840f081632047d2932aa6af4bf40fa835b15c24c5c25a8a89268301a493c52919eba4a442215329896a14fc2a08f5d045a4bba97ec1f506b62b8498b84b500b6099412f8b211eba11a40298451089a437426d822d013602645f8804325fa16bc9a086530362092c9948fcca6831e2412f826d0e32486a97ec09b04be099413683f30b3a1e2438c934125fa06c2570c3c7232e2c845708c210a7e12542239291808244fa570c3c715c21514223872d1c0701048a44b2184da380c89f435b83ea2c841ad92910f220dc41d883b324c2010c21d9374a52307d4590835b252210f4930811311454a460fa8b2106b64a4431786471e724cb65e8889ca52307d41ad929126ae4cb48415379923641f429f532d87d64cb2948c05b1b264a429bbc00509222f429bacf3911462f4625c8bd0a65b4d5c1fe932d0b4a33541b687c9185d4cb61fe9357123641f4996836d185e1f24784435b8f120d6a9b3cf9900850d6e1ad8b2126ce19049b9c62f26dd4dc652787b314914dbe527936d94924dae3d98a4ca6cf0d6c590936724354da618389b2a6cf190c3169365940a29349b1c7b114114c3e39c930f14c14d8637a806ca68f18b490d528d89da27da777ceef13593ce623b844086b70d6c59085ff03ea0fcc117928d096a10f421f92611e721d243d087430f4614fc6c9848b20fa04240218f990cba0a04125841d25cb174c9454f39a6ae08b41ad83f307e22c842ff85f503ea3ce439985a50f4a167403e806d266a0aac8e882d11ef24b5c1a0865ca51b0fcc9ab85f525ca4d1c3a187a30a7e364c23b848b08821144321928ca6bf474416752e58972308483e88bf25ca18bc3f052e59e124b942ce93598f8e3f02972c543022a00fc09192e4a68f4d5c79c85a50f4a0014036889c86b71e241ad5341813602641e2824b00850d6e1ad8b212682190497c5341a2620d6e59085f503ea0d6c25a9261268e16743d1925f0e6601f49a05347a68e1d2c79c435b964217fc2fa81f506b616942ce87a30f12364c9ac864126b61ccc2a2807d1b9600fc7a2535b89724a8c45f535986b61e8c59085f526ae16942ce8d930f1207d49ac87330a8a01f49ad82ab08024d766178fc10f8e33529adc5f519d2014c202535989724d064749341117d4d5e02c8d93232d4d5614a838d06cd0d6e0fa835b268e12e4991805108094d1e2a0853f029a364c985c05b08090d6e59085ff0bea07d4201874b1e721cc425c8019002a005c83e82f90a8608b408a803f024e048c2208f45059e114432580ef06b53ce639985410a7e01f483e4b2183ea2c8425a93171e724984089837102161e4483e853f26160f9c1f593471902166c28084db18b64d4e3a287e0a68f32042cd933da67a4852985cb21096a3ce40fa9261022641f429f83710f224c5c985934700a610329a3c4b50a7e0ff4996859d185e0db49a0c7cf11714c2e1fb83fb1902166c90a8c2f25a71edc1b6507d80aa364a79cc78916424c5c25a81f51e724d1c969907d081e4d04985921b0a02136c1169260a6174c5c83e930d081d41f698b83ed2616) (ReplayFast.packedGroup 6 0x4e249624f0d82aa3c32973c72f0bc64b9a9c4c1f519d215842b5808507d6437686e8a3714be1f544f9529b935627143778970a1bb43744f887cf146943763e38fb38f92279a6c5c29b21b933a60fa8bd717b2190c6748fb31b15410610d889c9b172d045eb4ce983ea2f5c5ec86430c9618c422685ff1e6a021431184830a9233a42ce856507f64a5c1f58d8b1e8e286452f84ed1c162e9a6c5c3eb07f60a6c85090a3059e0d6407085d499d32f5c94582e195660ec4741408583ea120c04285f50bfe0b846748641274a3d12674c1f519d215846c54ce983ea0b840428bd90c8633a47d9c56524353cd62678fb29b170b8404281f5274233a65ec864316834b145e3939685c30b8404285f5260e17fc0fa84831e6a33a432086490c8e3d143a18027096a15842b684d5099e15ac8b8873320824a6c9c483f51b162d029c4c743080a3afc0a380ef1b394a6e3a193a916d21012820c40307e24cdc9518c2e9e6b14b43d2867c99d30b8404285ff0bea07d424185490c463cd42b385610aca010c5ec8fb3089a18c4325864319d212e42988683043a4bba674d2e100864c1c674904121ce4c1c1e784051b1644445a08733227611ac8869033000a3fc401d88eca0834c1c201874b2756362c39982a5208223b2674cce921ce101488891d12732444e16482d1053e029a873c1470ba93cd60fa82e1010a17d49839113096a10f42b591711e6a303c873864525152d061558cf116820012873c2e1010a17d432e86d10cfa19fc235823721cd303e2fa87490c662afc3708c0e9e6b4c1c20183f10e961ccc99b82a51e6a3c2493ec7d51f81444e53382e1010a17d498385ff03ea120c2a4862317b218c4325864325c24e9c9c487290e6212e4298867d0dce444c0e9929b07ea4434003927ca227100c889828f15fe49f66ef8f0924fa2e9c4765389a60e120c2a4929b07ea2f1c2c581290a8e11ac9c453af9e124eb67e087c7185d4a6e970929b25154eae20183f10e961ccc99b82a3054a3cd47858f0911da0c8c5d353a7a7564e9c398853116421a0c2c5804304762c1a9d3c7331b8a4e9a9d5c72b164244dc2c553a98e66371414f805099d31d2c6745397a72e4e6c51987c113cd4e6e3df87c313dd4e5e51c8a5d0fae27d298cc991135a3d0c4b952b994b21efc51a4abd8f7a1ee44f74a998ace010a170c1f5010a4e5c2b0843d0ad60b8495c82e103ea4e049cb42e183ea4e5c8b8856b099e13542b68085087a158454c81550a5617fc2fa87a30b4a4cd49cd86490ec6009c17083f30832107c0038abc85c31ccc17081551fee4c64202539b8f4a4a2c0aa8f9915c248060028fc124023c229cbca9903ea02142ff85f5090615243118bd91e8a18c4325864327364e5a9d3c29f11394e6e2a4859d25c24c145e3929a964304cc09a82ce953307d45908a9927364e962b585612575332602c8cc8a7470cac9a853a18ad64b1254cc1f5164215b404284b50bea3c349cd93a10e861ccc67885471532364a9d0d38f03e94e7e059895aa73b09b43d3539b83ea0214590856b087a15843208a0513f61f1c5034b21810a17fc2fa81f5090615243118bd91f663d1422686310c96190c5909397a72e486a9ccc4210ba94bb614c92ec9643120c7a2854916424e5e2b29395978e4b8494dca6700024a4494d938b946a29643eb89f0a53738345d35291a53628525d3cba709812c862418f452516159c948938b272a12e4053911116414e56786822d0a8e364c249805b080a17543d3816f0842107439582c901594e2e1f8934da7163d1e8a28f46a5234a2c2a4929125c20f3c2ea8b21084205bc20e82d1269a4e4450c89c5272726ac01d8970a7231f1450a896d184e269a9c5c9f314be1f4c52d534d942e270c4d4803b12dd4d0627a84ed12c14a461f88b219642297c7a3ca590f9a27c2590d14514991e861969350810b1e840fa80850a5a2c840aa8bd722e2362c2b585610906110c2268f47257615ac2b081550b4a00147e09217a00a30ba7a3c1551b16193499581550f4a16947cc938b080902160fa934117ae15842b580851e8e4aea6c5c21d000e178c6c54f478ad6158432692c49b1b0a649a6467582a2053402882a5010102160fa87a126822f5c8b8856b09aa11342298451242e19d41fa83f31e8e021437380071b1902160428ead1b1b30bc00292908ceb158425a8d8d271e1d0c3298a9704da101475f8763028e053407783510a8e371433a8da700a14e3e2b5938d8ac24a2a974c3990726265a973c08100a1363620184011b1a3d1e31d8f470dce1f827a3c0850fc13636200840325ce363437386751e8d485e0fa87a12682113424186d1088e12d42b084d50ad645c40428ead1f321b4454b938b242e101475f814d00a24ba404052178da2485a9c5c40308024e266179383800a4d5e7e087c71e114cbe8e882ca95c309b490b47a195c207d43d0856b0ac24e0c9979356a70f4e1451b87c313e54e163db87b513cd4e0e3d08ae103ea4e062b5937f8ac24b129abc1f52683120c2214cc980b6103a570c1f50f4215ac2b0848315c205543d285a5266a33249a08005185e001c7e084430c9a40129a0c25f07e61c64221863b26774a8c52653198e664c646d3807924f14c6602980c7053a49e60778350999316943d2815526ba097c98c4ae18f4212d478681f522e2)) (q (ReplayFast.packedGroup 6 0x4eaaa18c32313d541e63c49078a85f1c4421a542d8b361732a15c4f512bd50a628190b8a84f001c9bd5425809e377c179542380ee005a83cc453284241e276cced913bd5086316941f8c8627faa0ec7291e49506e4ee89d10aae2732a0bc153282d50661ec89c8a56f4adc53054178296150aa08c59f2822150aa0ac5c30865504e92d867ea823050c2e9540f824633c2a06c09f23cd40062359000a81709dc1254f9d88d63e72a04c9ad063227d2a02c29906560b229fec46b0b3614fa463c59f118d41e690d878920f14d062a085450b4a364a972ccb912d144663d793890a85307e506899f183e259283cc0852232169ca029078a33f4d0450b84ef12dd41e604291190b4e114c96c919f249e015c02c85ff0bea41e42a084770286043c9f080510cf24ff439592950c9612c497253fda232169c04287aaa33f169c02b80590bfe17d46c9853f0e521cc425a84b90f5e014437986310c2611040c68041233d4b662d38059010a1eac39490790a8211dc6c986d127c1446622985f5010a4b6425a843f087a4ff42ce8bf10a7e5024a058a890962503488c8114a81b001408482198432010aa05c59d27fe14faa04c59d27fe501e36887aca7fb4a2c96c84b527fa2a2499a84530bea1b449f5867f0e32496c142827f04514ff69fe928a9b0b049c6c253fda5b2498425a84530bea021486e93ff0a7e169499a93fd0f3e1c6413f935ca7fb1ccc3d48cf10e12049c0918432a5b3114c2ff85f5010a4ff42ce94070e5212e43d794032812150c79c849325b1502608a803f02461104228844d0b9d501e9fe859d0a7e4f4c79c53fd810a4ff425c8729280a4a2c2d287a90dbe4ebaa02c7290f55500e3988de72645237e09888de9c073ce470193f5000d4ff69fe928aa80310bc21983491a954ffe6c993890b4a1eb29fec4530c863ce4220853f0a8a00fc23e85a5278e1b7c38c827f21b94fee4f783d113814fe614b89c2a65301b449d890ca30301bc00b4c5998b228c2229d3bb08a64604994872d096a12e45eb8447088a0bc41e3803f0082114433e868322924fc494593e78b3e4f9a9fbc33d05994fc608a8223092a150a994c45327e24ca490d53f58cfa099c34153f3860e0c7c4ac5329a78216749e7853f0a82114422683c70b9e050c99453f188a64a2a9f7ca191356307c4b853ed80ae1bda10cc6e9043219fa971c10f00a148fe152923ea49f1d24927518188a6460425a8bd7088e111417883c7007e114497153e78a86173c0a18114a5c712e497193dfa516167490d52e38a8604540a192e2a77f1ebc9c4853ea303114c042918124354cf60d282c8a60b13b45085181a67a46049df93050b3a1144697865527ab1bb46c153c9a77e49849ec84daa713124c6c9533da7824a2a982d3bf24c2136c2d3822ca3032f5c1e393050a7d114e2299181266e304a98ac9c907b226ba8c0c45323021cb425a8bd7088e11141e380410cfa1a0c8a486d10da6088c962859f27a546069ef93d527ce4f7c8c08f251eba1144962930d82ce3f6a8c0d3e727be114c98a93890ca20a1c01f804108ee11149e7854527ca372c26d800923024d14340930d04514c569ef8453262a1b548c086d326794c5622993e3089a11449f393df279210e499484db27ca11ac2d78fdb1f324c529f5c5e3044619fa9e4c447078e010433e86810bc64f2411453e98bc6087434153e1820a043c9f08042a7cf4f7c89853e58a7e4f642a253e39eba196c3678c0aa7bf114c36893df09062f5c8b88443089a3e649ef93c121b94f7e22986d1010a2a249ef844d27c61eb43d48f990e32169c393827f0cfe001c11453e3a7be114422693c321b94f867568050a7bf114c3688f5d088619f401f80410e4e45029eec3d113893e566738f949ff71cc439482fd05ea0cb47fd53db85ee0bd400b81c71bbd4f660a7822c88a74eec22941f19b92196c19593a303e20bca6e4c74d0e66183c17e445388a6372431b8a4f269e292a6e4c4531b9228229ebc6db279129ae5358a751325243e4ee83db1389241607b8905121e03ca9ead3c12589372650387b114092c269878a61138e37244b98acd06262c229e9c45127a311342e653cf9eba110c241853e88a702142298729096a1eac5eb859d0f1248e469753cd832626aa229c45327771e2499bc56b17ad114e9dd8451089a4f0c99b808521ba114c69793cb8dbe4f2613f87189a5f16942d3935c88a719442298d2f0f561eb421c872b0dbe1b7438493bf1b2615b426a854724e64f149e38143086a371c1ab53c7800a04529e2d1d125aa352c21953c38b3a17349e0c56117ad4efe29f932900b2364a99bc0850e961eac2d3859d0b4a4efc1a986df15fe377c17e8bc9266d4efe042874b0f56169c2d2859d24720db47e087d519a917962f29239000d4ef62ce90dca66f4cdc15182a51166014c0289359117d4eee0428d991eba110c222865b007e11f42418e37250e41e408a80050dbe09f438c53b987a227a29dbca490d92291a9dac341059533a62cd8496971f2e3c02a408599d239ac04253b385520a9c44e533b854207d63a38732810b07d42418ce92762021422384430ac215ac31d92bb07d64cea9d8c6410c9a110a1ebc3f705420f5a9d5ca5b0fa627ca9d3c9bb060e26829d2c2a121754e8610f8682a7131914328844299d307d4674856b0ac2) (ReplayFast.packedGroup 6 0xa6c2f0819b037e4a4a44fd2a9096a136c463809b014642e414d8623087242840218381043e086c459801726f2227c0058dc90b3a13d43dc8b08a55312d426d88c7013642e495494411eba196c01293cf1e4a166c45194438536066c0038221037609f41c082c30405510625a84db25a3026c051904f8536413a954c8c70136028c14d927b8caa413e21c9041a142010c8208380918f026c05184b5053610fc85080430702337410f821b02224de42ce88b124f6413c005422f83f20214117848317ae2f64850863119ba044c463422f810a07e486f822f08a21114954862f0c5a144c9f3921aa55308bc22889fea0b7166ca0b4fb58b3a1eac394853e8997001c0dd9292845f07e4042822f17a2437c82d8447088a0bc401f84cb0c9a18ec7da889d25520e8c99352a985360e040be9078a23304442d391189f6b2f4414d8453233a2274497858519d21f84110838107464a0a265d05b088a4aa431b81f921be4a2c82d92a9088e010401f81f921be0bc4042822f17a20a6c9688fb522620e8c1c084cb00a608aa265c29b07460e045e8817d099550fe3e088e8a7e30a6c2f080070392088413783890c2214e439952d183f20214222863721be423490d52a983f24fc495492d0a82f001c9498de704ba1c62954d05b010a07e411790df17a24fc4954889d05364a1c96c800704420e041d190dca5534fc495481f8a7e3416c223804103f2437c1788445010a4fc43288fb5282e0a6c0d7817d07020e8c898541783f2021411790df17a2416c22393f1088a0bc47da9417007e0a6ca1f8fdb074605bc9e98381014e166c168842b0e32099c37c543f9f6a44c2a0bc92f11394fc60fc905b21be0bc47da921aa33b04442cf8542a0b707e404285ff20b619048ce8d9521be4c9a9adc3770442446495393f0a33b365486f845325f1416e2ff81f9010a437c82d8ea3053608bc2fa863108822f442ff803f0996467490d5293a526001a8cec74918ca4f9c6c187ab233a4d6c37593f18b4e001a9f3c74920b94eee49788a2a0b7507c82d44cb85360e8c7dd84caa7271b4493b505b83f2437c042822f17a2231c32e8d5120b644c29b6c92f00aa41f633e93f50ded416e0fc8085045e2f4486f88c7088211f49458fb58b3a1732463c5ff053610ec8508d8b07023374820861e845f0a6c23b83c7214217fc1c08cdd1b16044c30f821f043641f20fcd4332776380c11781f9118e18d495d48c783f208bc70188c70c9a4b7a66fc7b513f5231e70192bb03f308bc46384b528664f042808f8103f218ec66f4dcb839a0bd20fcc22f118e14047c09433278212d40fc864d19bd07e611788c70a023e04a1993c1096a07e466fcf5d27c907e611788c72866380c311865319be4f9c7d2936d148a277c5318a5d132226b40fc89c699bf231c21c822f0a023e0404280a300864f9c1a091d116d210bc395823f0591231ea198e03045e111432692bb1b9608bca1984450c76194c3268451088e010401f83c705e22f5c70180850c464fc44638d2927a6175c0b78fb5149e416c66f87270ec60bfca0b8a19138a243c9c954179f2a3ef43d989d5142a25b41cc8fdea0b7161482d8a4c9f6b1d1c19a8fb4a7e308bca1984450c9a4f9e70192f899bf337c33e91490d0612e49f393f09f6b3cd417b94171bca150c2a2859b09724f6a6e5c22f286611143268e03257608bca1984450c9a111c01f83c705e22f5c70192f90ca611441a08b6927a61ca439593e50a8a3ed40048dcaa87b12d49f292611b2601641164cdfa7ea400466f5439a82e03029cac50f16d1380e11780850e864e54701862f0c763d742218445007e120c25a8f350e6618343d45395845e348c3c4878b09062f5c55982450bea3d12701c085045e114c3118e03286650e4a1e84510ca64e548948341066a29344ea8a490f9628b44c1899f137207e634b81f8a87b12d43a18f5d08864f3c01f8e370b4e16946e593c718a633029cac22f010a380ca199394a87728ec4c389eb11f6268a9cad395287312d43a1864d27621eac7ae803f1c6e1ea42d385a50dbe4f1aa1bc299065e4d443998181120550ce735822e9c07021411784530e86380c2238445007e0104228864d0ca64e545b487ab0f5249bc2d39069085e10cc1a68172a72b114c9934e03845e1d0c04285f50bfe19043238f4517b23ce401f8f350e661eac3d485a70b4a500c70186f2a64f4a8c993538d94b6155c5195079859e0b241a380a69e6b1cc42a28f2519e1114e3a1905c845f114c83c822f0ad62f64321864b0c6215942a48623272908be83c822f08a618c45ec862d271908be83c8453045e4b1490d85610eab190c5ec44e589ca1302117d0790906114c2ff85f5010a1d5479a84b5087a15b426a91712516437432294350dbe1b4436e822f27fe08eca198cd50f56151c39593c7252a043c459543393f64eae3e38a4c845f0a14219842f04964eaca19822f02c60d5aa1acf990f5a123499a422f8dbe1b4436e8007045d50ce1998ded17794eae9af833f0e5637b43d54f3597b2190c9454755a0f23cd422985ff010a188c2b08bd9089a192c321875514954e4605e8dde8eab4b842418567008615842ce85490baa1eac3d687290e561d2c8a2911102ce467c6fb8755114e2c649c891d1059e0b24116842b0a8e092c33c9388a7234e449f75145a28a))) (q (q (ReplayFast.packedGroup 6 0x177c17881f9010a3e1446b85df0e5618443c888610cfa0ecc23b804291af235c82ec2a90e65410617881f92082205a7c2c4cb243633a6042908c981f1e2417884cb03f240bc2ef93a5181e4d1a265c2f103f207c40428ce9099618dc31c84451eba110c9e7926117a23c9402081b51b32417415385e11f0a1e44399837725653e161788ce903f2132c31b93cf1eba3c940f88639088a2f440428d9920ba110c02081b5054e4b6c7c250838d1a27f282ec053265617967c3878e89970bc40fc80850bca4984088811309962b6a82dc4950c41132e3a493bf0b4a132c2f080070dda4ca2265c59d0995179667482f103f207c42238445078e010431f8bd11e4a14fc0da85e511ae4ac4827c2a71f0b178494981c9000d235e45988d7001517963a4859d0b4a3e1439785e49f0b132c2f092930c264ca2674c2f103f217d4316863119d2498421f810b00863e1490d904187621e427dac21b03193e160898c651ab70a9c4514ce98c6207e417885f50c5a3ce45e8853f0bca2b6e3c4921a8bcb31942ce82a7099722e48fe88b285e307e425a84cb0bca356c1e382f1125e4722178c789096a132c56d8d5b088a193495d8adb0972356c25a84cb0bca1114326889d0b0a0f1c178873103f202148ce8ce90fc208841c4853927a52b6e26584b51ab61114329864d088e01042f281f1010a06d425c87310e521cb456d889c9ab712d426584b903f2191c79c93bb0f12356a6fdd2c91491356e26584b50bca191c32080850c2a4c7c32085ff0e621ca43968adb8f5635fc2d28de70de5185625c88a28bcb18bc31d844489971e2404281f90bca18542658adb096a111c02081f1088a19440da8451078e0bc46ad92c5233a37ea74fd3cd131d37ee398872d285a505a6adc4b900a601448414adb896a111422882f109721cc439493c30f56227429c8adb1a5d132e30a84b50bca0f1c17884b90e5a07e404286571ab622749b685852516467467487e1099608840dd81fd04dd356e3948d4fa0ba4a2a30ac7890bca12d422286370c2a486a661ce9f114d231e1498cbe913f014c02a805126c118562f284b5088a18dc04293e72515179625c85e508a2228c30a85e508a212e445181f90bfe179422884b524fe3ce42898789233a1cc43968085113e3ed482d8d572261227e25a8f3903f21ca4042865d0996166c3d592b48bcb12e42f286311146179430ac789096a18c479c862d0bfe07e4042892f0c2a486a3acd38d1429185639887290e5a446430a8d6923164a4a30ac7310e521cb49ad8389031a14e430987ae8bcb17fc25c85e50f12185445181f9096a3ce48ce844108fa010401f87310e5a07c40428759113e0f3482d8d56913f1cc41c185390b991d6625a8f3903f24674220847d0cba50b426546158f1212e482087892516185425a85e5088211f42ff87310e521cb40fc808525b21eac2d2941689971cc439684ca8bcb07e421d91930c864a2c32184b925de1cc40fc808527a2166c2cf853915b6001a117c227071107c60fc8085053608bc0f8848309aa45c48508d5b1b1507c611784b503f20a6c0f8889f0bca1144269875d0eae3d74166873317a2060445145e583f208bc25a81f10536136c04d85e50c764b2c45145e5845e12d426d809b118e07e40f8889f010a4b447ae93cf0bca32040f881f9045e437c25a889f118e42e404284db25a24f3c7ae85e52576028c6f6844300823c942d7805b092a28243ac81811b2a4e1a3acc64f05361ccc3ac93111a9e0a222f2c4b51e4a136c04d829b0e86169439988a30e86437c49781810bca365499348c783f208bc25a81f1053602142808f8108a6026c46387450c6a4b2c5b48c67801650fc45848c7845e07c42808f810136028c04284b5285207e444f904f1eba110c9e78f2508fa166c44e829b000e08841c083a31f99227e14d85f50bfe10fc3998759214507c60fc90df045e12d414d8085113e114426988c71eba110c9e78bd1008211f40f88cc322d2319c02988bf04560e041d18dfa98cf12d4792829b0bc21ccc632851b0c2216bc02d927b1f0a066c6334f859f0a197a93dc29b07464b528b4cf250ece2afc2d74cc38536196c661819b208322cc45f87c71171330e32d8c670a3507c611784b5113e11440fc84d3118e4f3c221847d00823d747928bd121be0a6c0429429287207c4661859d243618e482081af12060b3c1d18358a08316742cd800727ae44c26e4c9e90d1a27b2661c085045e07e444f845109a6231c14d8f5d17a2437c32d8fb51146066c9fb9130918f17fc21f8d8a913f07e486f822f096a021426d80a30136227c4638cc320823d74792927b0bc237248b4527b853631949624dc980a63722820c29b08724284021838119ba086c10b81111166372645f805526b1330e051829b0bfe10fc3198cef214642840218cc30702337411b93c4918f08bc25a84db013622740fc822f096a021486f90b909b6028c04d889f118e410423b8439004a196c7928dc928864a1c962504185364102463cdc9053617d42ff843d087e37ac85088c69b930a6c93d829b087a10fc8508043118f0e0410d88a2913f08bc25a84db0136028c85c81f9010a231c954889f0c6e3d7422193cf1e4a11f4451859b27e2001c13f8fcc913f02140fc822f21be4aa425a84db118e026c44f8f5d0cbe4f3c792859b1146) (ReplayFast.packedGroup 6 0x15842b584cb25153c769ee89dc89974ac4042852b0f56029424184cb0ad615848b881f9088642642268a4d0226044486e93cb1e3a4d5a265c0a50ac215ac94580a50ad6158404292b103f217fc8b8856d0a56120c3d5909902224374a1a84cb0dba1f82958d38101494abe1429195049548364cf8fdf12c9464e51887d713d9380e95d8bc3272d2c263178e028a570294241852b088e029424191930a5617d42ff8f448a574abc8c980a5090614ac5848e038c76110a584d2af014a45c4042852f1c062c247ea452b814a45c404291930e8614bc295862f15b607e4584d20d16114abe0528483255e111c95892af27820292957d193014a120c32392af08824ac6052852f010a45c40fc920d1faa0aa464052afa326191c05284830ac21102954c0a509064ec2949c9f709ee27ea943c7b9266149de9c58a2f0faa48de3e889ee95b30ec456c4a81950230f28c9c0a5010a07e48c982e1266d464e241852f213214ac8c9844708822b6c31893b2a32714bc8b88561241a3f541549192a41b0a9c10d8388a327014c6978c80a2330d041644fbf8e8e3efa84dc4950de941f651687cb147d41d631d8026a08326e42ab89b4a02328544e086f112d9401614d83a3068240061c0825b085d132e8ca84cb00853f5e13f84329f7b4e1c74dca6314721f3c4fa4d4f89de257a607d3b913a52af65398a6114b21f044f84a73957a4832459c75914c227c43e18a348eb31d643de87bb13cd1d6651c87d513e91cee4cd819312fd184685083808997085ca0542f193860f644f8426f94e60c34188897a81d3123424a8718814b02140fc82f109961e24052891b0a7e303c23b93b1038e4aec07493d326f2364c7ae82a72596086c02d85ff1165071e3a187aa81d307e410f84772762021497c873b074a0dca052c1f909961e2417881f1010a16340748e9b17a21514792810b014a1d0c22985a51afe2bfc0e382a72596001c56d822115720e049938d4f232a06041378451087244a472d834d149a4a642f2c9a7146628543ac89c11fea25b2137cfd70889071e45f88b90f961792052c1f905e2132c3c480e91d363c945e881f1010a188c3b68611054e4b2c05292f9257616142cd80071a5208841c0919526e64bdc800865908a249a4214826f038e29345278fbd0f6628fc4e082931f89400613d91929aa7280c98e8a06814b07e417884cb03e21e240748e9b17a2184415392cb0a8a042c79280850c82193432793b1088a010423e81b51aa60e041e680a50b364b7a6bad2dd1499354e11080070b36316e97a8a4c8c2322fc45887b30bcb404400540e9810a07e46a984cb01d2114c3088d7f117222fc368900481d302140fc8d53099607c46ba80e925f24aec62d85e517a222fc83a88b098b70bc49fe84cb03f202142fa862f0c8e41f479c84770a7614047c084b10706175c39582a90256316a6bac6410c9a4ec47ae844508fa2f4445f88b10f6e1ed447488b90a0235d448048b38bea19244594fd78886196402083cd109a09ec1a592369a9f1d0c3994adb8bea1cca55cc7431a09235e4df86f112d522ce99d92c2814b505c3938e47014a4c4c26d473b88ee4ec4235805311661cec33f40e9810a07e46a982f101d22f4439d8ada81d3235c04281f91aa6132c17881f108ee124429d8cf7078e3d748ca84510c76136c07481311fae1cca46bc08503f2354c26582f103e217d4317864720022b6c79c80e908ee14ec1c48ce1232a087c3ab8fd702622d22459c6f726fa18bc7ae45e58a763d741c1863b1611132e17881f9010a132c2f288b311ae205c82083a52699235e3c493de91671e3c90d8ab91a9e1eb429f872b0cf20e022f2c4cb05e207e404288b311ae150440b904106ee0e942f2913091af02140fc82f1099622cc6a988d721362f442a28f2500a60ddc34087890da24caa84dc477078e3e1c8ca93bd2261235e04281f905e2132c45985f50f12235c56d913108ee4652459c3730f1e2ae448d8817116622fc10f87b10bca22c255cc37315722f4479288b3117e014c3e3932b0b3a22e255cc3730a760e0c1c282a9044a19e40288ab92655354e497853b045d33de397853b19ed0dce1538d5281d30aa41b9805301d12c26154889c95b715141bb868291af0bc42fa900103f21b442ce867f266a087c93b83a7282508be153822e8c23169c1548113203a4dda2f2c6d121361eba265c78903f20bc42f28e9b0a8a042c7928adb0996235c30882a7223207c404292c52262166c003822104fe0e041d2804308fa1c6457f8b090ca24d92584d131258a0024311865b036a11447ed8439031a109c0b7872727b6467c5268b0923931ec452545e591ae446417881f9279e14fc9e983c70bca4b128c9c1bb04dd462e0c98986a2d328ec7c2c68d148d235e308911909960bc40fc80852682044446b91690cb63e1422685a50b3a001c9e5905921b945a63288f5d250e001c36f8221037609f41374f8583f20a9c1788085277e303c393821b21123e1288cc4cb283e2b6a7c2c1f905e20a9c96c8f850b4a167499a94169f0b0a9c29f8c0f1b26086c02d929495b7235c56d4c0f8a7e150423b810b0085235e178808527fe14fc2ce92ae8c23132c17881f926f23a6c99644cb83f202142658767205e303c46b8611054e089c0038ce982220e2246bc6370c724f8a308c4cb19d2)) (q (ReplayFast.packedGroup 6 0x93c29f54b388d623c2a4ac26d292913662b08b2b27a611540a184d8a8f71d2c3d5826d28f53ac6a1280bd05323ac2a58c14702a203d2a57c33d03360b42997c33d265d52b653289c0a9570fcc1fa8c2ea9530a0421644d9896a158459584ff045a1362a53c03f090e3252a52ca19184a26aaa09c6df07e61eb29f5c74b08021eaa9f1c3ff00a2422625c93e29c2f176c70b4f018bb61b4434d90891e0219fc9f594131f324f2c11454a38a82174ca50c14302464f1aa4fc561165641bc2e981430459527623c85469e9715047a58546a9333c541cc9142a6571dc49954aeb85322baa99acbf120de05341164a8988d6526499a8a8890eb11ac43a54718d3a51c2296c26522e614b4609549b8da21a74a3887a6a933225c70b549787e648e2a4ac3f50fc1475e15091d6a9271d2c1a95491a28244eaa47c31d121152362768a18a3af0fec3a591d722c52b6e2978adaa8f327cc51b89c528f225c2a45c5650e015226a1d89d4a90f2b443a5948580b2016c36e84050f5931a6a41814d18d1520e9e38c688e031c0439484088e031e9c3808788a8fb1d2c96d947ca9030a5c1b3547f88021ea2a3ec74b0f4e1eac36f947b880630baa3cc15d191d51de0b685d288a312d446f906f09b6114428d865b02d251d61a48434a8e70ff46eb8052990b1d2c642513b896a150411684de9e033c042d284aea11300fc02090889e031b443d387ad0e4e44ec70b8f00a8e351c45598788a8e300f4368872722a208ec3c552b5807a4ad2a19c72b05954e4e223845aa1134e4c8448042a2830fd42d387ac8f471ca43d1874b27c21502844c72708d24502386c70d112e1a842b394332112048c2a053e1a7c20df4202534f949e4d3c525946f8f722922a36c0671bf951ae2b584b50f1a1e241d78ee9090a11ec9f2906ea8d32a2c2b89467956a1e32a32c21f1915518e18389c0a8c311a48c8545f813e3e02976c9eb0632268a918c33d077215bc55981a50502080c97682c9053a0754134842e9a6f042c69b9116a2270cf41dc856b156615c40d29112a26f44dc82b487591e2473a2afc4f1145d06ee0dd9230805f00bc43a855ea8bb089c0c6545b825604b4165534fa69e293aa2ccc9b0f113c5e38c8f170d01515e3c7843702d22df2a2ac5072171514e1538386a69f4d3c52554178e1a505c5be4ea982aa3aa2a28c265070543de13f86d521ed325629f8c950a85513e10b8380a89b15ac5f78c130f122df464d81272897498483751a58b8205bc8d2534fa69e2f24a2354498d6a0eec3c754478f7a27aaa22d19507ce10caa21c009014d080e19e81a50405510625a84d6a7430ec410f93a10e5e0e1aa1fc9d1052a267a86cc2a321b14efe8ca93bea77b12ac9de54358756069414d82c8a8672a642e685d302d61462a16cf95186d50a61a4941f82de10daa0bc12d0ba54ace47685571171440e15492b322060012a05d11708d21a0a88bc29b222e010a9ffc65113fd4fde774878ca7e33c249f3c1111faa4bba6ebc5e3054e375a9f1c2a925654f761fc83f71e11473e8b891cea7b70a6c85093bea7a31a7c23484a9087215a424453cd800e226a785c0051e154f162548488a7873ba43c853bf87060e0408593bea77b1a7c04293bca16b474414c83e5216a0e049dfc21f00854ef634f84690ac612225a0c4b509fe2d02870c23921c14eee0b78bb8a7730ea43c753b38286048c0b853b1a0de141c79153af8ac2412a9c6c19318794e0690882f6a6ff12ac021537386460c944aa536d80b2167c665493f8b1a24fa9b4c0bb002d4d962fe86a521394d6e04e82d0a6af0a544d153358252151a7add2ef22e23d6a998d36913314cb64cd830713694ad625a80a325694cae1cc829506c94c7e18e832712ad16662cc879ca63b26cc188897c83e317ec0f85313a32a4882988c3a5047a0e02910c2a124410bc61788a60a5df45c45f852df87fa0ffc3f052db8b4a2b4296cc6dd0e314b461d88ab2a5870fe41fb800699170aa464552b5a2e2137a959c11312363f541c1854722e22a6409a84790b15422654c84549f6b0e946b48fb488ab174c22a85d0814b23bc05281aca07b0cfc92b4f09800a3c227ebc2a120792a662b18a989f3742240d64e1788d61b4c33e4d5b87ce3f5a5a0c56109ad2c2626b84df0142146a56dcfd522e114ae0208e16899733741c38265045502961228384810b029424181f1161202120fcc5e913f90216052808515b64cda042c08503e214ac265924f0e921ebc9c486eb2246029456d81f90906336c5eb93c1096a151c08893ae95b702140f8852b0996493c3a487af0dd602940fc86310906336c5ec84b51ab62b6a265c0a5099615ac2418b41088d132e265937f0149132e2658b41814a4e040f886312565132e5eb80a483e3029424184cb03e2111a3aac9f1073a26a22ffc75722b107c60f894328beb373c76c42e18ace171c7cd804283e317fc2fa84cb014a120c7a282e103e1113602986f285c30b8405241f196821d5429580a50906021495a8451089a192c0f8934d251646542b3804320be2ef4888838106ae08dc2174b418bfe17d426580a509063d143aa80a5258615945a052c38eaa486a95ac4cb25672f6405252a98b9210ca3aac4cb0eaa0292265c4cb0a564aa404281c6a55302942b08dfb2552132a958cd8b053608e430844cb814a) (q (ReplayFast.packedGroup 6 0x7c458083410e521da42a0853f2a26452c8e8846908f611d4a0b55138a2a4ef4a1991d108d211ec254941788ca1c4c38e82610df14ef60388125014d452ea1980e3045a05342184ea5869e1d9257bcaf712e51c06243847f0e3913661cc92f288ab0edc099943283e313649de8d23277a136422a87010c8211342b281f0889b527c74181c7152e1e243518b3f29ae313409392a683e31364380864108aa4ef474192310c922f1c0f881c7152e1d0c2a48ab30f0e091475290910c123134a81844d0e5e124c8a590a7067654da380c4d9277a1154a9487010aca325c3c48249282e50441e194cd024e5322380c4d92a261c02a9ec85d12c949e64f489b113c625ec4f3895d03260c0c58f47018e0249e4a9dd53314915326a648a96aa731524a9bd5332a0954d63ae845aaa6728bc3eb89eaaa63265c3eb899eaa0b262c4ec89a713de52f418a82952a0954be660952aaa5b071c201826d0dce0a3c7e0800526f720141b652798e02196422a93bd09b2071c54b874317863ad471e83f5189a124c247952715661e1c12192790eba0d340118bd708b549e63b184370a2205ca380d529277a136422a8a97038e09b43a1864d29362f2456880270e0215bc2b8937b080a3afc0a3814d2a5602aca96875d24f154b63b180ed0a2954ae25c94d70a8d4dee201828f26f554a622a93bd09b2071c54b9511226e313424995270ade5494774952901ce5014a815529a77a136422a9511226e2a5c0e38c4d0926549ca928743238e545ca81832f1855549e0e387891a4a5462a92c56f15663ba4123878aaa47049c0968ccb0a86122c2e9445589b239ac22a52319d06527c7744455a77a48c4a918565192e1e24a0b8249282234641e186bf024e04b42a185d308d611542585411992e159475a8b2715be1204a088c94aa471364a8984d92a4619346fd5523a77a19645e49521949e547e51787c313d539262888e48aa3b32fc518551b948a27a43e18a2ca593286c50687c313c548c691893bd22264b22918d3bd2a222922889c565192e1e24774847b09025044a5340e7868a54445e18825222648c48d98ab31746039c8ab5519a32e3252a8bd51117860d0475a83b9104a46cc55991c72a2b091c8ab9519059154464738ab323554ef626c8e6b09b2544ca8884d92a2a114c3a187a704da29349de8a4914762754a8b89a3052a1dc44c387cd13d62ef481b92970fc232fc3738a46aa3301cc053551789b239ac26c9513149a4ef4524951109b21d0c32c95150a162da44685515949a4ef494e55138ca627faa88ca4d277a4dc2a87c30306362562a86c50f02de0d348ac80592179542e45a8784a7db01649f654a5a94a25c2a84c4870d89541e50d885d12e5541650a885d12d916b62ee85acaa071d0c0e387a726163132894c3412251540625a856129ff140426b54fd800e4d0a864c29d219153ee0628080a9f3460448154eb8a162daaa65c40315fe377c57a54b98f9a278aa5aca0d0f9628529e6c0052799522e18d8fde920b02841a38509120952162878e48a85f19343278027069a05bc28780f50baa42f40a8942ea7c305ec00c53bd8caa1362884c4030fc1195632689fe89b34d3c88484d929364d642b294cb0caa4e0e3518788a6b3526c9ac8a59146a1f5c71e89f0a6b3526ca778e3d246d47fe1fa91fe99ff08fc122843289b3292c26c94e494d70fcc1fa94ab0e1b001c0028cfe89b344249a786d10f4e1eb480f87270e962a243d1870d09b252140f894b88f471eb486e941322824e0ca55470d94964d3c88486d1203e1e9c3938a890f5a1c3486e941322824d64a55470da69e4424368901f0f4e1c9c544874b0e564b843d68623277a1c3433f930709fa49dc2028ebf27c21e8ca5a854904763ab402880810106522c5358c0789da301a535c2ff059229aaa45ca190f92278a93bc6d122821f82884d34f221253aca4594cd24ee195aa7bc9d10faa2722a7ac4b50ad61022a75d109269e53ac3288a4b299a53ce52494f18fa228baa77c7d30faa28ca91bd23713cd53ae884934f2916533432a9277978e49daa4fc6b70ade1e22a45ca4b269e4424a458bc927ff28bc9f5c7d513d54426525910927d613649d553eba2124d3c52594eb27fe196c0f893eb275551f64e287c713714faea778707293d44269a78a4b29d64fac9ff87391bb2188c4ea8987142226f418884ed22114faea3e87c927d552464ee87c713a14eae9d58a2ea90b12d42b0853f1eba5244a4294ef0dbe1c1ca5154efa9721eb2a48c561096a504ca4887070dba528a9ffd3ff29d54fae3a58bbd27d61eac96d840306d953b625591d0a9d7539452554e993b21f144ee54e7a9764502a72ca4929c71f1452654e1860626a28a5c53f2296151a9f4c0b3061e0b6a298cab30a621aac9f454df908a0d9aa6ec3f307ea3c22a6dc6b903421822a6cc9e3132e31e44ae54d7892611baa6acb3f0f22182412283c2a9a73fcc4b554d1852e26ca9d1c1a9274553362b294c52976533c39484b9192e1eac61894cd1899533e2b28408a99b124c2a1444d89723084226530b80b24c2aa65c56508aa531437386e9294253262a194c78cda1e22a62c565203e10229d8d3b12881530e1e88ff2a98326e44da89931d1e2562a5fc73910d952f64f7838d134d52ee02c80570de552e62b09334a96f2a642a054b59532) (ReplayFast.packedGroup 6 0x385a06dc1f11106036c76d81d31c7a15948898c970f12102468c8a8b0e52049c096875f0a86174c285846b096152de3968ae69cc34a844b692cd1cc14b9697289bca66f278c4b094c313694bd67f394c2a4f311ec35f51099b62118276dc88303a622862b29113192e1e2412494111a32548c1e14457aa0e26b2226c7bf1491074e06d844d1bf5036e226888303e254445e488a10d3a304c3c585490aca0e2c0e980db0e8e38ac3b082ff08ae27445e0c9c90f86277a22bd137052a44220e9c5db2b05036e34e878b18262acc11d856525ea090438a86d5048a4cdc22b8d710a22074c3af876908be1c9c394872b01b60394341818d0a6a020400a445798261a743c58ab32a223e542b292f5048209141c585491792115c89b91091db649e222bc71d08ae0bfc88444578ed2115c10648a191062f24a8888a10aca325c3c48d1916fa04b409385d3094a332a450c88303e222843a3875f178249fe74186ad0f122acc122824119fa49fc38e4bc1889a220c0f888a10e8e1d8417f8e2b179254445e085490ade15c45598b7d0f160e2c1208715112a1be4a97805704da09ac06082fd0522442696491372a0e54f43e1885d12b922864418bc903e22284a5b910925e952de5e4878908121e345be86b30e52049c3b0854319960d3ca6b805b0916482a97ac56f0ae22acc5be878b048243fa884c5110ebe547c48f50ff8e3a225425748a1910654447ca844d179207c445085f521fe3a0c35695830f121c9c559875f0482091428a871d089633f287fcbc92a222f042a4857115662df43c5838b048209148848715112a1be4135820505fe52da5e0c78908121e345be86b30e52049c3b0875f088e150c66585151782122c87f845c914327344e889c913be256c45089aea21344dc93c8edb2212373ca835137933e265c3e189aca21349e476d94b6889b220c0f887430ec24424226913706820cbca81444da212220c54b81c704da4bd45de8403089a54b43738565192e001461894c8889b220c0e38a9725ea1d0c0f88761238a0ce47158bbd0ebe4424a668c4d0a2a123c22e95272a721132a93ca9709262f5ca9352f59106442454b81c704da4bd471e8405029a53242b2953aaa6354c44d352f5910607c43a1875f22121d840e38a97299a540c6268bc706960d3420c848f004614543c6933708b944264418a97038e09b43a192db1792442420292f5028e159483d8788aaa30acca4dcf5110554bd64418bc92a22526c0f887430ebe1d8417f8a97038e09b41e78f95080a053497a872d2b065604abe94b7a52e52dc4da89b1132625644df838d2b0952deaa894b72aee55ec4ae54b792ae2694a5b8ff2aaef0e34abb55859ea220ac5ff555193362584aa88a12ab030d3c288958113a9560ea4f86ad174956064d1929714023d44abfc82b287555f64e689d1139226544ad8c4b135d55ee4f695518dde52de3bd8fe6a5eb4b6ca4d84090a8e15bc23752e9941a1ed450d514ba13e06a4106820904f60752441d2e903e2554444183412296555c58087690e4e1ca4395850b25ea47442b1853f1e72526623d8602a5eb0b2416581ab277a52da8a5c1f12aa2220c8a58341221a4aea84fc1a3213d452e0f892e92aa2220c1a0910d1602452c39384550d7a162c959c4830c0544363a18760910755440f88e652aa24acc52692f5110627544d181f12aae28447ca839929321ecc8865577966625a2a4cd5572aed44364e0957b12d9220e97a81f12aae3e543a18453206e1e9c3b083cf07e6108417f88830dce4434003800529323fc48198b3311d9220e4ea8f95189a268c24788830732284442e8968a5eb27540f8955725ea293c7ca8a11134626f44b483992af70f6c599c089060a2cca97ac743206e345ca0992db000e001428588a2a567293495992bb2aa207c43a187611f2a268c97a839913a94bd61a682ff14223f7c4b452b39f2a55440f892b325e955e63da8a4eaaef286c4d69575938e55544b9557390721bba959c743038e504c3b092db07ea0bfc1a69499221a001c0028ff1256621744765551aaa22932ab8c50f2ad555be28783470ed155b63db8a4eaad70d3c3b45569aa8a0c2c4ab51018a1612b43af87690baa1734393910102d62a6457486bd2acf08fc38e556583462b9a9fad3f509fa1a0aab1c34f0ec155861a388f6aa5b1d0ca9687a6aabf4c2c3d7555d92ba0f444ac555b869e23daaacc14d1e95554e506954d8f9e278a974d2e91499525628587692a9a4402974d4952aa24ba4aa989feaaaf143c7335555852e0e641828fdeaaa707c49b8850b0ed20d341a5802308a640b49e0845ea1d31d1c8745551a5d2553e4688a48a9870a5c18594c2a5d352549748fc913fd4ba6a4a81f12a9e1d1c9749549801e272a974d5492a9e0cec19c832f14224ba44d1898712d20a54a45554f93aa4a5ca4a954905fe07c44f589bd07a20a5caa3954f1fe625a4aa689feaa9f1dc47f3554d895a2ee40758460a20312b42ea85cd025e2a640b8805900ae4404aa5c71d0e361a8437c45cb850e082c106817b22d606cc21b82470b955526a4a81f10ed2551e28589feaa8b0c04182895ca92b2934a4a929caa8714444ff549598b61d0c54b81c725b65254aa0ca4d2a7f28bca9bc7cf13d554a67c58936aa270a5c436883905d92bde4fa8af71359505e1228042a297))))) (q (q (q (ReplayFast.packedGroup 6 0x1b14a848a92ab531abc69a55a7868a3512360c03f007a1b02ad2c03d03562ba29f1c649068a4572851c29b2142428c16581ab013a010a88bc6a5222d3f5e30480850c093b1680e8ec507fe1f842d28c6e9d8b407476293e30fc12fe60278ddf20663f5c5fc55a39faa08aaad0c74705420bd2acec5a71f1f0ffc3d54cd789d6335c7c784e6916f1d1c15088b6a8e75674a9d4c4b98963bb41e7858d038d4b463c492d10f154076a3982a9022640729f1c111045e169c9f1559f87fa0ffc1b64ea58a22194c752559d8ea24e0caa0959ba0b215bc2b8919116fa1e2aaccc2a91ab23f54656808099331d1c15082f719320bf2acac2931379039e06d80e70b3a4dbcaca89feab2f143c85e55958c9a563aac9c9eb149e56463db8a4cab1f142c2568769212e1182ab6c9a301b616744f58a4f2ada2934a8887c1149155b606d859d2ad955e63b8877714c54e0e9c18a4a99ab55e496d8cd529ba48e2abcc7ab25b6537224cc4990b6d545e0ae830b298631cc6474f338bb63cca9c1d3832b1e036c51789a301ce2934abc85a50b4e1f84a4b8cc081cf2f1c71e80e72a2d419e14890671f29563e9c1953b134627ac51795110f9e29326aec3451ab956364b389bb2b0b32e454794c2aad70a940605503852e3b2e7658cb8a8771d0c2009238a70711345254ee78dd209fc34d8ee703a514b62969238a34b15949c150938696194c3b44bad8a1619343b484ad175a1c743028007047e07ec0d6444daa0611342ce8d290b36167c4ea8a4f052a1ddc61b882b212650ec52685651786325c5938485090246944ff543b855a4dc4ac289fea1270a5450882ad13d60e345ff87c10f6e25a45248a4d0a1e424ca1d864f2ad5469628585d7084e1da432991a4ab17247c3af55898ebe1da43a38350ab0f142c7ed5585ab0a193428584ad119647c2ac2d55702de0d3428790650c9e009c85e80f701ea02ec6ef80ab04fe0fb446f45cb8696172c465558393ea2ffc4b952d3a5a648525d6c64d095a2eb2ac0c9e917fe259aabeca8f0ddd42b61a5828715ba16bc0aa83e09a1b1c6c618cd0d0e291136a818a2f215a30c4527844d0f6a2932226cbc9089930c685687430b4a169c3f083f30f522bfc1308c31252e0cd472d82f3085e10d409680d902e530c62d285a70fc21d0c85683f30f521ba45239497149228444ea8a2f18623304abe8a4d178e28ea856ca2f13d642b43e18a4ea15b169c2d287e113d628bc856953aaafb0a543bd8cbf130e55ee6b889fea15b1d0c5089239079e10044de8c4b12d2548c4ff4d338e8e42b2660c7cb1491314e1f98c529863169c2d287430b1a0ab46998e3d1d6a37b46188fc10de61ea41f8957a98632f0c71e8bc70e860fcc3d48261086a10cc1a58b27077600c40da847b280615146608c30aaf73fc477690329a674a8414a87432af630bca5589710f522bfc3748dd914aa21b462f8863138a139c19a8d32aaf70a541cc877110da1c94431883509ce02bcabd89651f8232e47a189b9124e260aabdc2950ee230dc42a8557184a1f2c4b65065869a14448325577984a25caab4c9731972271aab1c33507e25092a4bc743292d54be002952e9ddb1bc47768ff4aa7b0c5c4ac5539869e3512a97c00711d942b632990acaa5b25943e18972a4ff0e3414a8bff11f62552849c64124fe424cac155278c9e558aa91c64d0a22345aa89c4810965541e4b287cf12b9540e06d8a4a90330a040d38c008abb0e643b88295011230947a182b70f02156c2ae866704622062a77d0a9299722343fa5411a8222f0a9e4c50d02ca17425c0c4a917010e8627583a09e0312d49e44eb18eee3c02679ccf31d6150de3a394368233002408c4b3385262cca5d3c739174d48660aa92188f0f1e1c6bb512d8c8644b28aac3b722a94e8635593a0a45f0a949174c9f8e9a327a6f1d25f1bc52f864738d1b23552f7e5ef8be1164d50be37087430f4e177c2d087a902aa01a477843a1860a0e829e4d3c909ad461639c8f189e031d04a8941d383a63c0269bcd370085440e089910280771d0401d4eb186863ac260fd2a1183d04668c28118a2c71d2c8b150458e72411274cc5011d3146962e191a4a76315ac9d84c078e72301a978d42f2aad40061f3900089970a6c2654fb5854e3ed2170c56305c12e9e2768ba6a4871784978521980ae490a8efc62724311e1e3c391de956319cc55851678082459a8aac03d22a92a7e3a08a9e9fa70a6c7e94a898b4a2a228a2c26d299529ae5359144a00b0f9c80252af80824aba958c041256150f626a943ca5fb055497e52e78e5a4b9a293c76f0a4d335e27c8cd683d31d240f44e7b9bc639ea613c739184d517e281945ea8e71ba4a3950378b4640da101c2810405372e3a68dcaa9b71ad47cc5377a6ee246a917c74b245d3d5e3a48f56993f178464f51e38e96478a933c33124cd49763dc925c998b1d2c6625161890e458271bc4b51c6d448e3a491229f6312b47d84e638e7e398a6f0c5e31bc117d61ae85f4a9931044ab454c58bba536aa20c59d2989503e2b59440a46f53bc91b4a75855a29d2a01c72d28054cce1949332a4eb1e4c93a50cd8e9a43328f2c29d23c9470e3a391c2a06b1d2481a494f8bb2253a83bc143281d3b860a19076806309240184c018692300276dc6a31dc1385e201948291071ab43c441d38d36) (ReplayFast.packedGroup 6 0x4de6153800900ae0fa4674c6f519d13af6153817b02fa3bc48a783809d03080406d87452c5e080406d874519b6227a45cce811405185675e8a448403036c3a282010012185400386e52651185606d85310402467430a88b8a64742dc30248b9abca586230ac3e925f1080606d88b90c7618541005103a646509a100c0db117218ec2988745040257a4258910328ca4de44865465923651940028031205d440eaf4803d01b6589c8ce80572c1e01448818147015a143c2ea48b98a62467406d8745292a583c1f4858b8a62467497c453181b614c4acd962d0e5a17842ef88b90226246c66d85470a56016c232858a99b7044c66d891aac5b036c29886350e8a58cc06d87450a6218d4acd962d292a58fe1f48fbc8a6714cc50c4bb3807e2eca701c6350e8a3a42299c4eb146d14c606d853100b614cc39685e10bbe0154089891b0a8e11e4701852b0b17162c11581351915380e29885330e5a036c2f080550226151c48d84790bbe016c8c88c8b1016380ab1ec34d11f95276235949c8a6714cc95d549d8dc62b92299d49d054e036c3a28733272e019c2999638ac77124c64f5639854e15bc55991912c6f086c1c3549d8a62016cb1680db0e8a52741f29637092631048f856378a6258d66108b8ea93b58b42988c2100b6016499d840c99b7527466d45318a624aeab17c4b9113d36c625c8d808a63036cb17863b0a62177c6d8952f0ade336ab17c0db0a6217642ef85e11b6215bc5eb84b319b6005422e952e8a6358b406d874520ba58bc15392cb0a62453c99483e9272d453e13686f48a630a9c8a78531044e1e441c3810b151558be3a2905d28d2227a82ec4b920b958b6b16959b2112036c31a8745117258bcb19c6d90c2d22e62f088b111721ed445f562f81b618d43a2962f054e2f9400381112c630e240c1861cac5f566c84480db0c6a1d146c0562d81b64e5cb15d625257558a63a2961aac4f0a6c5615625967a1e1ab11ca4314b627144c788c7135558864fd87bf1405587e30e8d69232a122424786169b63246c06d872d0bc2177c6d8952f0c7a55b2b0ec9a1052626eab0dc61d0c2e09ac37a56199bae1b940035227a44e4ca29bcc6e5284d36c606d85df0bc21cb448d853f26f254bc6d89152ac2f1b245094ee59dca28e2674c7451de24ca40c18ce8ab1f1b24501556d923614fc9bc80151b621172a9ec9e313ce27d44cb89b112ba164c3784d6b867235aaa97c5e1114552661548d80a92b187457f8616a5bf18f43a288c51b0147c624986169997150c66584772931360600c861c81b7039ca39859d01b6114c1ff87430f4e40648ce89ff0a161d7c3b186470c9a4b7c25086e70b9a175435d8567010a05c4075845a8fcb27ac3f28a4c95db5324a9e4817868e2bb2226c64f2ae108060208563102d039ea39875104021134ab680e713450806a3989ff04023f246c05101a77a0e1a6c0d473040236049b74bad8a16424caab91f0840351cc4ff850b25061934256875f0e8e2eb4ac78200975b57ec2cf90e68403585ca3989ff0a164a0c326875f0e8e1cac393876920e612b45d694950b36167c23096190c9a35c4100952f0e361c741338fef2b860e025d6c64d2202166c2cf8bad0d621af454c810b2b0e04b41c15617a8e627fc28592830c9a1d7c3a384ad2c2e52542cf95fb8be657ec2065617a8e627fc28592830c9a1d7c3a3876920e612b4b0794950b361184b0b9619ab1203acac385630a5e4262b0bc64d1ae20804a9786d50e355826b049450ac2b26c43e089c0ac27129c7e655cbab965142b08c9b1179a2572b07c59f2bc92e361548b8cac1b12942cd871b050a108c54c85d2ab67352435e442b850a2a642e9853f085656ca2e5c64f0b9655c4012560b8e561c9c1128b8aac13322c1538052ac0f077c1c45605848e06cab01c72921321502b00c4ab0b8a4db2affc293133157f65998970abf7097c38d552f86da30bca97921520663fc454f8f1484ef09dca2255f98b3e166ca135597869a05bcacb55f79cb60f9419a85c1086a568412e9424abeb143c81286590ebd57ce50187c113c157c64158cd0abdf009410655edabce180c23d8042abd7268c876c29321d957a654c8816abcf181c1238602abcb0444844822f00a146762b28c9725a2019c1d9919109022b7c2e985cd233a143c0b855e381120ada362c03f007a1b124a0c9410fdd578649c87eeabbf0c1463c55dd8696193c3b047878f0e019aaedc27d0382082a861c5dd21855146a288386abb31c7438982610511575e34689a49e530a9c7944af795ee26b2aeac46108be11f4259541985b2398ca0c55d393a228344f38965133e0e345ff55d195ea01a45a3428d851a070460e82f2851b013c14655cf826602b26a2c3391a892bde1498af698ab0c0462a55cd937626fc34489c0ab9704c405655c98ae22acc59f95c7834e1812ae2c2450369570e12483ccab8309245495469a8d24b42ad9c7290ec151cea3995c10ea24e0cae18743292e56caae1d4732b822f2462d55c1a8e61d449c18dfb254a56fe1f583a900ce15bcaded1dd0f0d30164c88c0512e556ee4d389c11dda25b2adcc2931c250e861498bcd10c621a45b3880d074156de2358c210a8956d61a6851491ef0d3447b55b3a5b656743f055b18e86341aad7c8552b5b2e6497255aba1c206bc1228c8a9527)) (q (ReplayFast.packedGroup 6 0x1b9481f4fb5a98625c2689cd1312053af64e689af179a256a645d61113c532063728684981300640298d810c36177c37a43c781b61d14173959d05ce036c3a283c70c6a2ae496d88b78dae45da1e3c8b7078d23a60298bf8916f0b9c06d874507d656fc80c93d508a616941ebcfc1000e001490b43c785ce036c3a283d70b4a22c41e3852b000922c600386ed127516e682789a08a730d1c47e452b87fa4f521e3c2e707ae16941e3805326f63f021ebc2e701b612cc29583d70a722b54003453981b618ec29580db05ce12cc02a94268a57036c17384b3000a1bac54b44b387fa448a1ebc3d7000e036c3a285e105ce1bac30b43d7878e036c3a28d810e5a177c2ec801500aa228cab68bd708ba11fc25943c785ce036c2ce845315aa0ff4867800500160b9c22980db0b3a2b54acf83fd233a1f3461742e781b6080429c85e10bbe0b9c088815517c90b9e06d83c70c6a16e473282e70b720f1cacd80db0c6a14e42ef85e10e5e08042d7931b1902123424a811326ee186c2df852b038a0a241eb80310e2d0b9e2dc80db078e18d410082e72bf21b6c405c1cd0c3516e606d83c70c6a14e42f082010e8a202c2dc95dd0ec21d7c1a685af263614540e791788b73202c1e3959b01b614e42ef85e10e5e08042dc81131d79202e06d83c70c6a08043a2875f0a16202c45b95f89017036c3a28201078e18d4298859b2bf6202c0028b8d04b62f4a405c3c701b614e4acd85b98bc222c447487b7117d0f1e06d83c70b7214e42ef85e104024c6c64092bb17860ea44058c8a878f16e406d85390bb21784397872d0402166cafb8b3d078e18ec0139597018a54bc08995ab000a02046ca95ca8b73036c29c85b90c763024a97820126364ddc29c80db0bbe18eca9785e104024c6c95d8ab30762322c40592d09de3257c04489989d7b4c6c6d1c40d0b7d3026100859b01b614e43978c0902260014a2892f90aca4644633cadf17a130262f08c668b734e5c1e3c0db0a72177c2f082010b360f1c034914f0c350f1e1e391770c36014c1318b8c878f426c1338c0885cf036c3a282010a7214c417385d90bc2142c2308459002a0f1c5e845398402036c3a285390c6a16e408881551b461cc4b188db09b4708042dc859f01b614e431a824b215a055408880570e8a4cec6d186cf045e40e26d1c0db0a7216e4100811102aa18d43a28be5054e58c26a9c6f112c92f9602b8051055216fa549d5b50ec116e606d8745040214e431a8ce9049616bc67488b7000e16e245bc6db04fe2f4c1f185c3288914e610085390b3e092c0aa962b01b5112624184488a7708dc11545398402036c45b853b097214e4640949d0b5d14e629c873101b61d142cd8be51aa618ec8814767a1c20e1a29dc24b116e38f410080db1d7a18bc29d8767293a001a3b3c0db0402092c45b8e3d1d7a18bc29d863b284e38f4317853b0c7a1d1482d8491092a1d9ca5981cf0d0a368c54983e5066a0ddc2174ebd8e8a3af25f2c59b292922de125820101b61d1445b962500ce0f941f3852f26c2426cb1c8c4119d122de10080db0e8a22dc39884b90a72227c5f28d52916f036caf488b697cb166c95d48b7a576036c12582010e8a166c9b083e7113e2e3c5c6424b8402036c3a2824b0c6a33a445b82a717ca001c08881552c610f664f983d9138922de06d8745049618d46d896272b36080445b87450c6a3af6a4a8ce9892a185a125c20101b61d14125905d1d7a0a9c96585391aa6015c0aa822f19d13af697c946901b61d1482e889e9aa71d140038221071209b449d453ba05e1b9411286850a765704b044c09971a014a5c7c26304ce3bc245bc1111b02054c0aa95988b7f568c1c445b98b3e00146c0458b84c2097430c45318b7e1d7a24ec26304ce1862173c5b90ebd092e10080db0e8a016c82d84950c2e18f4125873326762d0a125c05b00b21cc4610853903963022100c0db0e8a14c48ce82010e5a17842ef824b0c6a1d7c28582e7093a336c0298051284d127602a86d92c1a4222173c7450c6a1d848ce85df0bc21cb41738cdb00a6014496988be85cf18d48ce805900b6015436c84a52112482c20682e505ce22da125c53101b608042ef85d90bc21cbc396858b167a092c66d805300a21bd48bb842b8c76509a125d19d01b6016402a81132112246cad583e50ace2f5c6ca9577004e543405694fa840314c406d87450402092c31a86d9094a47c438d871304862a642e985cd0a86143c21593b28497036c29882011d7a46745c796010b16092c31d8d52888b26ec3778966883326b44e386ef12e5092e15380db0e8a18743b0875f02f6060c28594b7088a1aec7da8419083e092c1c38a99021612740214fb58c3a05ec8f88fb51532587a24ec4650939580606d8b8f2bd30a9c96555e5ac2e2852abbc4a122a52e3e06d853104023af402d919d0e8a30842c58b8f113e044c844854707ca124c6204b8f98422e3c06d5465832625f25c7c74523e22e3a9bcd5771435413e507961d2b013af6a4e846b0dc652cc6108a990a7d080629880db0e8a080431a8e031d7a00241538be5000e04443b0875f0a1e580496f861d1a42060c1c383890832051c1a885d30ac6428275ec0db0402380c31a87451b62336c6c04e81843e1a8433f420181b60804740858b167a58a43179379000e413c80295c51d79) (q (ReplayFast.packedGroup 6 0x1ba43d6537b896a1504791906e97f32fe43a59032a66b53d40e990dd2516504c1f587ad0f561b7439593e727593e262818f88a49f074c66a872b28260fac3d686dd27e148fe14181a5041947ee1928968a0ab0094103502d804e03b20d0c5dd034218127c3c74b26f53e0e8fd89ea99e3268c1cc8a4c80db01b44ff4ceb9a4a3e0a584c24924f1228e91b938a90eb3e1c3c6410f821e3d2a03ec069019501b603686e10e921e9c03685a50b4e032c034908c80db1d2425a8875114633ac676806d0ac253d482a853e80db2c243a48ceb0bb212d439988a310ea01b466d90550a7e151c2b6807d19e248fc81691039686187282ac5d923e2364c30186c12bd92c2667585d9114621d4036874903a612d42b58bc70a7e2c248f88d9299d721d40368749096a33ac2b0853f1eba4cd43d54ceb83a6440c2b5905510ea33aa8c4c1c50c35440e0e9887500da1d2425a853f1eba53d499a87af20ab1b5c945502d98d229f40284e4394b618945214c698bc20142451c8a310ea336c2b4856d00da1d2425a8dfd18d21eaa451c8a30bf61d2425a85d90e6621d4036853f0a8201f499a913b0f5e01440bf94d708f618222fdc5fb01092c2625a8541161244ec08294d4914721d43a48e4303a64e3c4514f0194b629548548a42914712d443a854103a6336c32f87491bfa1e9c3d5860d029a00144514cdb8e921bb43d3487590ea51342d285a70b3a074c9ae81d30b3a21d4a268c29a06a4372458c6ed281d21d6a5b85a510ea1d242d386ed20aa186a43ac1d310ea15ac9ef48758b4a169ca1387490b4a169c458859d00da074c43a85d9256a3c040298c2920dd21d637687490b4a169c25a8733265201cc03e902c80db1d2466d85df0dc240747d48875249e0ffc0364fa98e9216942d3806c91471d2445188b1037e462266dcfa90e9212d43d386eb19b63d2c08888b111453ea62d385a50a56509a721c6d70f4d38de0888f4a98d7058c6354b8f94a629043468a5e921b18a44be48e980d2186a1ebc8fb162a3dfa0e9c74307ae141472181d287af074c3a184b511d20f5c2ef86e11c6e16942d3890d00da2e3c6bd93410cfd38de37085df0e86493c0658617248609a4620490d87ae074c25a8abf0dc2177c3a185a50b4e241c458806d09be01cc02943d791d2074c1eb8743096a24342ec862f0e6638dc7d495591e96525403e861d00ae4b7c5a14fa98b4a169ca4a4e378e8612d40e98d038bb21ccc31795e92931243647481d307ae1d0c681956d121a12d49e7890d1f52340c47481d307ae1d0c2d285a71c6e110c930803f278e1bb4aaf4d0383a6340c5b6890d1f52340c68b4fa9810a3ea435d4e378ad2110a681c1d31c6e1d0c3ae8dfd2b3a340c3769426921b23a40e983d70e862434881956d8c6a1b5caaf5103921a5404881555f8f4e1ea42d3840504d2186a486c1d30e86243496d86350dae5674681490d921a074c25987431bfa5674a13490daa0238dc1eb890d0b4e16940e987430eba340c37694b69a07340c8bb4e3783a6545c71b55598dd6557aa8bc74318e938de71b892b22070f5c8814e379c6e169c2d281d30e86545c00286ed1a05545e25a81d32bd2014ca5bc5a70b4a509aa07c1c30c3538de0e98e3723c71b5c54b4e37925638da7adc05522ed38de1eb94f5264d385e31e8760921b503c99348e983a61d0c25a94fb11d2177c3708f2f121923a625a81d329f61d0ca5b91e303a612d470b8f5d11d24f3c2d285a7088600fc71b950d278d23a67ae84b503a653ec169874308864f3c2b485a50b4e2f444744e17865e0cec0e995171bfa543470b85a7284d385e0e9950d1bfa1d0c25a8f5b0f56010401e8e16aa2f0b4c0e987431bfa5674a868bf8a96f17643178f2f1b01478e25a81d31c96478ca5b550d88024f52a5bc92b0e8652dc3b054fb85464b2aa5bc1d307ae18d4881549d8c1e0be28f1c74307f64cec15085e105ee478c0ef85bea92f141422f546983be0bf27adc4b51eb54dee1518ad2a6ef176c89552d3899e579a952d39f135d3076985840500d23072762c09509b92e3659a90c683a71d0c5c681d328d23b120e9c74303a614042ce81f10ebd074e1eb81d322052e5e0188247172d3c5e7ae93410d01074e3a18b8d173a169c8de92db03a62ae4a1341d38e862e3436887a9173a169c8de92db03a61004a1341d3971a2e742ce85a7237a074c3a186d10f524b6c1eb84b5254a099412f8f170d4245c49a084d709be13a4041850925a627aa9a0cf5d0bee1a125c6c3d70e8612d45c685a525b61e9ca7a84930a7e158499353098a1240925c6cb8d096a1f842d39559038d4a963a18a970f52169c2024b8da54a2e348de89fea5a725a451789d52a2e26f2968c82f29114ad62fb8084a54b12d42b095010b3a4c225c6c3d70e862e343d483fd22052e361eb8b8d0a124c9c8cecfa9281d2e361368267171a448c1eb9326a24712d42b5946b0f1a3ea47f284de971b0f5c5c691039a464c9a844c5050ca61d7a816c4b5268241ba1ebd10307ae37f62d28ad487af440c81a8dfd205a422482783d6a20737f48169089254942b64ff8b058c8e2c126fed5bf1bf940b62b085010b3a114c816892aa1374ad40215089a09e1d0c96d91bd292e509a82ec74307e20cd45fb48b78c6a22da827c5a707ea071a81fc745292940e614f8ac28dcb) (ReplayFast.packedGroup 6 0xa5c454813900161d043bd8cbf1e2920160368a6d01b61d0c8fe956d00da29b406d8dfd23fa4a4440281c7152e1b1c3768405201258245848549156615c42b791ff2a5633ac4589525077e1e2c83c868705224b7c8c987d7139227a43bd94eea5bf2764528877b1dcf1ff44458664916301b406d929123fe33ac376840518d2567c4584ceba2761f5cadd48b1916227b44f792df1dcd22c67ca87d713b257ec528480580da29b406d959f23fa16342d38805080a33ac45893ff2b3656ee3a089b0ab3f13a47298e72ab374ffc4f689c913621deca81895d0a7227829ffd3ff0fae27644e0958512da14e450153ff93a24bd429c89fa91634a44116854923fe4ffc8c987d711623b9a9ffc22d0a9247fcadd927d9d5e280a8ffc9d12c023abc97a48058b4e37f49ea836d000a001c4028fc094db29b45e48a6d24fa47fc8fe924f80da493a8ffc7491bfa33b481a87ab23fe537293eca6d179247f40368a6d236a493ea799382a36b169c2d290351e1200140038fc10fa22f240054a6d80da47f44518a6d19da46d2536c8a32a2201b48fe8a6d236b4ffc9c14a6d914616942d392010dbe4a240368a6727aa09a48da89f113da29b4927927ca36b01b445187490b4a169c90086df27aa09a488d8f952512299c8da87d514a629044d489db0ef61c9441a88fb0c3618e44c651b5a51228d44dc8a31133e46d4186927d914a14be2978c34a3fb47f493e95990b4a169c10c87e0a4fb01b41e3959b114547f603683c70e9237f4ace927d206a0fac7848005000e3f046cc91fca4fb1d24b0887a907fa567c93e8f08ac231bb436b92371e11583e31e8ca0a97352e450c4e27964241e208ac0051e96389c002811508dd582631785d91d06527c6658031174958064dc82971ce626e4b008a3096131e243c68b09232d422e3a0908aac031d04afdc77b189d4bd64dc8a3113ce25943a082970ef64bd2afbc1bf1ead497e23587270e5252cc342925f001208a2af6c0831ad9572e0c181ceab8330040bd81d4ab7f270418389a6ab6b178448155ad8352182aaccc3eb07521eac3c5872b26222acc0335343847208aa1b1c3630cd10a3e201828f268555662ec8749000a001c6c08631284d5286002800722863c547a888a8a90718ac4be547f839e186a53ec5e114f93e4e6dd8a592ab228fa6ddcdbb1f2626329e8ca0327a2281288dc5d9223551c64e889b907a2279a9e8c62513f94ebe57481a7008529c61868a70a71f00841a1820a871f0e3c3ec44518c5e11429c4c63b13954d76036935d01b514b6a3886e90a594d7613480caa66b10bc21a919523a2092409683ca84330fcc1d482190f194a563a5947ea49f27247a88996a36b3d444e8513b8e8227025d4cba90c3542fe0db861a9dcf3e544e4899712f627a44d8877b0e8232fa675c06d01b61bb46bd48b18c7a22c256cc29105260bf44de452f8c46186a228c5d929290d6e5188a2d133e3dfc4c142798bb21882116c78d19d61e2210ccab30a5e2b620e9c4c3141901b6036822d03a616749d741d3845a51340e984b506b61b4410c90bf271d0866116835b0da251340e990dd228201b49e8901d1852504c13f83f318a609e47738727120e114410c4f0d8e922e7a6c9c2850e2909e6116806d27a21b4425a827f07e609e438d856d11be41bc22584da84f3225c02182790e29086644b821886b708b4a26806d03a612d486e8f0d266a504c927913b0872364c8e8853f0a8e15b48b8828527120d6a85fc5a70b4a08b4a2681d326b93c36116944d03a6437403684b5227610f421c933528262ef49278dd91b2614fc2a385490ada45c414293890f46520ca50810f0dae3c340288433086a4b843d5838b236a091417f87270e56063494a81b706924eac4d48a5f171e25bc4e190bf0f094e26116806d2b322efa6c9c06d087210f4116944d1b2656649c4513b83a608b499a913b0dae292c99a822d289a44ec36b93aaab5728b43e38a42a277493c116944d03a64374a0987a3227656666fe81f0a49f08b4a2681d3249e437299ac22d289a074c86e85a50b4e4cd43cf86df2b314cd6116944d03a64cd43a495a3a756292aaccd3ad19a94cd62d385a5045a51340e990dd19aa1ea41f993aca49f4cd4927435b821e52841ad8432a7134e246c984a3177e1c4c14286c2aaef128c230513b845a01b425a9141227615b48b88569050a2efca41410f821e520aaafc1c524593ede2838fb6a9eb008410353bf8fc2417e36b86370c352d0635e926c96570cdc01095da845b01b40e984b51682557c2b0859d09fe2caca7a853f08d24d342e8816720be08b47c0505f87d6417c9df555f9682074c9458e3f11455566314898aa2cb00c48b250bf816642fa62bc9711356271418f8c56a4bf01642358e2686ab0d5410251af94ea29b44d451158c9646ba607d3f3222a255a5a0c06d03a612d460793df2516158427f853f0b9a12846c98b40981f497c60754d58c621764af34d8f8692363aa5bc8a71869045601f8051022942460d19090a89f0ff4a27549982ba0c2c647546bab5a2292a07c5d918c94fc652d89a707322762678ccf113a94f9e944950313854ec631f940e981f15aca3587890f1a4ec412486be888b26ec6078444a79f195c011845ca78f178402953b1896a10e423d93b10a894e3e3d187a715131c9c544538b87e6)))) (q (q (ReplayFast.packedGroup 6 0x4b1292fc7e70a9628a2924c34900423504230845f02d211f490bd1d12492010a8ffc017018e066c0de8208a3fb2edc94551b580da16ac3d651a389361174242871d2515465e3a492c4a2fb0fcc21a516d8a1a4a2a8adc0b902c635b28a4c5d90c62180a8a0c7890902175a89ec48f092a175280dd01b17c229ca827c3411bf1407e323850522b53e8e05183470a1245b407b4f478512096c12f83809d0f180c44a871d08963a1a780c78b0f1237f62bc8ee898eb1d1463a4ddd81b646c45044dd98b6654449cb47e98ff61fa400f4a6d8e8a09e22d2c1850e561cbc30e41898e5601b434281891bba44f402d8057234516762ed8ea70c1206ac0d191490a5b11e4021445383d61e240988b3e843301b4987858d2436114c5298a61138629643b986c90f7e1f0451a89f10b36167c5ef856504323c245208825142e26a4149886d197e218c460898d179a1e7413d896f079e05bca3a445380da486c2c6930f14e62f1c1478565043220942298a5d14a2270451f8a15134e1dcc27683070526461461b886d01060224452886312da30d4273816f0c5202bc4c58a03069235b2229c06d243629cc5e3828f0432159441287b9148a4bfc99f8625186a229c5b29300851f4a1c99042198aca51b20f8c06d149d045627689e280db01b410c859d03e2036c1e38743285e114c45091e319b637f43d3811528f629b43e6828e822b045403681f101b608646fe859d19b60f1ca178453201214b431785a48a5b01b410c859d03e2036c8f18115078e50bc4508ceb0e861e9c36392f70a5a44ec4e0829725bd14b610c806d03e20f1c2ce80db285e22848f181150a5a33ac3a187a70d8e37643e689ed136227a43a08fa29b4326c44bd895d061e332a296c21903e2114c2ce806d01b6336c08a83c7201250bc4508dfd0a5a169403681f1078e08642ce80db285e22848f1811519d6271414b87410e861e9c3638dd90ffa222c7804ceb93ba27643e689c8822b07c43a182190b3a1e9c03680db1bfa336ca1783c7209e045457f872d08561872665c9b112ba2c2614b908a94d752e450a45a596161764665850b0ac62a6422095e68a5b18ec50341f18a5a07c410c859d0b4e292a185c30b12dd14b60f882190b3a14b402d86e70b4a497c3d3452d843216740f885a714d62c240f882190b3a169c2968f8296134e2c93b82190b3a169c5244a898d42368438a4a6b843216740f885a70a5a538a402c243049210ca3efc1ab0c09169e3a487de8a5b08642ce94410a5a169c37087ab0fc208642b29441298e465a2d2c46b0dce08642ce8ae52c690b863198fd083e307c41708dfd14950b860f88a4b03e21694784880514be08642ce87490f4e40dc36b8f4683e32c2410c859d05c237f40f88a6b203e1b74b0687ac94d70b846fe8c2915110b8654485a505c222a410c8a6b206e1d245234a6b8f9227b22aec95b21da2652170c5a51612086454491b514da29ac8fe8729022a1dfc6758c2902ce0fd44de91ff0b4a46d45368a6b137a485c5848219151247f439481150efe33ac6148dd9254e13b461a89d5052e24f48a086c70432059c1fa87390b3a30dc3fe88551056222c96d917d13fe4eec2568969294617542ae8a9905c20ed44d152db850e3354219843512d20e2c19e95eaa54f2c2453589d50b4a46d453689bd052e2a243bf8dd9249f1ce461c521780da29ac50852018ace2a640d38ae8a3ff0bfc1888435050e261a08ac2190b3a001c08a51fd93d640dc3f04a6d843216745de8a6d06d929ae10c87490b3a1eac544877f14d61e9a8dac7c9151130a63bf8f82961316945448c29161208642ce877f203e1b743d683eb1f05407e5448b09203b1dfca724c29961230a43f04fa98e960fec3d54b098efe2c22454c005000e22a2697c97b064e257267dc4ed14252a265448b09149933aea73934c985308642ce83ff02225674b0187290ac61502584c2190b3a1d246fe87a70f5629ae36b8a6a9513201429685a5043216746148b0904321594a208a8920b21bca614c805043216746fe8ced000a001c00587d306da5664a084b09a99a414c3f04a898432167429687ab0aca510424992a706e2325a402c2190b3a14b43d58565029a465c56f936c8b4b08642ce8cdb0b4a292a2d3c2190b3a5104296826d0f55169610c859d19b616943bf87c51492504c7c145a58432167466d85a50b4d1e8e4528c348b4f08645268a490dbe51022d2c5a50432167466d86fb299a53922d2c2190b3a336c1fe87ab0f5a14b436f94e48a5b1ca410c859d299d086603682190a5a036c3a1908d0dc2177c3d3935d1f5114b629682190b4a4a2c69786d10f4e407c54487a28b4b08649ac85a50b4e38f4900452d80da086480e852d100a2c22296c21926b238f429688a2843301b410c8c2901b637f46758cfb0b4e413c8f1932699f700140038fc1116e485a675d03527aa1bb413493270c6a186a66ac16328e930a610c88052b452c269d59382900b43749458749185237f46768cd50b4e4eb210cc06d100a29b410c80db1bfa543445b8005000e3f0400587d72ac60db210cc80516122f244028b09177a16943a583f10f5246d43798219249d2c26536874b11464b6c458920094db1d2c2d38cfa91631b7c94a480580da47f453680db1bfa20148278bc717922cf481a93cd1e1640cc8a18005000e) (ReplayFast.packedGroup 6 0x4a847148ccb1c0e5614581c7c3138d18464b989650f862572161c6350e8a2c040ff8fbc857b18d43a28ba103fe18d428a8cc48497178485b41ff8e8a18d457390e919422c040ff82c30dae1d8415e82c121c22f841258387070205342f942c38c2e186c2f081cf218a0974123871483ff18d43a2875f0a02142c2748ca121d255bc5808e9103fe40ac396872f17c20b0c1e38da11a5a1db430886c70db21b6c76c85bf1b460f3c0a880510102020c58189f9098a2154589938314112c0e69689b51436358c505894716064e0a76cd3bd27660b3c814803120f6053c2d846118c36073c12e826904c60f8c3084da18c6a1b5c55c947e85871d1431a90e917c22c0412586d7152e1ea430d85a304d21012125c6350e8a1d7c28589cb0e8a18d4650875f0a163a448748b0113662824ab785f5264a34b46d082970e4a20fc3db8fb483ff18d43a28e910ec20bfc3af8501194243a4ab78b0100120a742f080c30c2e187436b86d915fe06dc12582c32716167c10082fb27c20b3c1c581ff0376510407c946d0beb3b642fa9314a8db34b4a3689b1138e1edc4e2546d8eda0b7441c884329024ffc4ef54418b3e150c2e38156a7ff27243db89dc9beb37d44e242dd9c0a4e7c16e53e1a77a029c0958156a71718d43a2875f0a0212ee004829d09764b2a6e6cdcd14c54e0e2ca879ca0f3287c514868d144540a61678d8b075640a2161c2c3059e0efc774902989565762161c2c3014e04cc3c7424b8dae18d43a2875f0a02142c27490e92ade2b9c5808be104952e364fa89c712e656144ef424b8d0e178414e80090eda3fbc83c838b04920f241258a09140e1edc4ae89b113ca278c2a88595171a1e12573c6350e8a176481481a30ebe4e0c285850115cd4e0e3a28d790dae18d481481a31d461ab45808fbca053176431a87451b020a7c9f190e920514db62c58bd2a05317648148d78a6bb1d146bc86d908a1012e02580d2998b1d143af41c183823312656cfd5195a0e0a9acc59b094217329a7c57510e94cf62a68520a65f26e43e189b0a5bf1dcc3ba8a22a5570a9cb1b5287a67a010a92ac0b30e8213cc80a4ec58a1212dc76251ff8f1a1aac68d51f18a021d7a8bbc6ad24d945b60c782b8a2b715449bc508fa11e285a8a5c7e7145228dc2a58a189c2f1e2c3c483b11a3531ce37784f318e65262679c7451c2d31ae04189029033177c237c63d14f506ee8f8846e8123054c2d5401980421184283850d00420d2498780b9012206ec027816300320a046798c00803302e404881b31802106c0108349261e06ec02783f51ae20064021845d090a2f5c3c792c48377082c1048281036502462ec80910e920fd4a4a4091903200841a4930f012245dc0288c6b0375024640c90cd004216bc1a4930f229e117421d80430032082c20d8091160e0fa461794fd0f66485200cc04f18d60062048c02106924c3c207816302a203b40288091037706ec0214d3580862cfc69a45af80420d24987828724c6300402781630b5e33ce12284368b5f008405c82870692498c60081bf0b5e010c9f08c6b869202448ad45af808212a40d981bb8876117205cc349004202e495581bb0c7e4c3c92a8c6b008616bc143926319e6013c0b180ed0126452a679c4a91a721b6424287168b5f33cc28885af22d931ae0dd863f23fd06ee0dd85afa55633cc2838c6b012616ba8d1c3f5086131ae1dc8349176e52bc14f8138988b024c09c41bb99e6468c07192ab18d606ec02d850d0a224b7c94391fd18020b1c62251a3a55631ac0dd8cf30a1a14441a48021242e4b7c94391a2a55702e41a4809d02d235b2635c0b900420d240b180ed00ae33cc286851125be4a1c60091fd058e0fbc63551fd86920084ae0820a837733cc2868511069200840dd8093000a485c13d92df04162bfc94584a90e2e2276242845c837700841a481bb1139452e1a4828700322c32679c0b9069200845dd8cf3229647f4955846108be575423e923f008547fe0d28281180147f66b8914b017200845dd92df25160084abb41bb833606ec003514b817200841a480f30126028467985afa3fe04e22d5c5ab00da16ba86bc4870b0533ce1a4809d01af05a46a040b9a296194c32880d7069202e405e80bb0532435c8fe809d01aa4d3c997935919e6486a9acc4a1094e377c1f6935899e744443a583f10b4233ca9a7d1ff23014cbe8a592ab8ca64b7a8fec0b92296194c32880d706923504999816f2515435e06b8349014245bc26e932f0906515205cc0d7069202e486b80a122de058c26e9455018e120c14f932e8173452c329865101ae0d2401080b9217a031c0b780d523f94926036934e8173452c06b8349004202e40b18d41013a46040a8935902a6194c325865124924aaa92fd25f09854aae8ff928aa493129c22d8bd70b9d47fe0cd829d07724aaa8a5d35d01ae0d2401091ff017a058c8a590d7184547fe06b92490692008404991fea6bb035c1a480210c7e49548c09248a6b34744a548042a61f070c13d820aa50f0a1c94540d7a50e0d24288850d01ae03649878b2d08620fd41f880c723fb0a7c8fe530fa50e0d2406c850d0a220ee496f928b050e2efc5868b9507ea01a296fc65125154b6e05d90d9002d4a1e1a480d70a1a144494382d1254f0ee496252878336005c06b850d0a220d2414f9277976e)) (q (ReplayFast.packedGroup 6 0x1e3424387e10536002446d8e9700863f4c038916691b700f409982ee917f0ebc3c5878d090e1f8414d88e3047a34740218e27026605f417748a985360ebc8cc90aa913737fcaea47e185360ebc3c5878d160e2cfc35c81291642068c265436d8682278209cc9cb12be27dca1a89b2809f0d0457983b92252209409c804f17be142c32c413987722bcc1a08743238e2cfc2fe935a809f013c21881c7025e37b2027c3f507e6239421b8243051500561df878a801727f43448a00800f35cc5074005800a4f343f080152ab24852002c007000a1f840278015242a032c454813900162fe42158f0911b6367c83f8c34827300544999214802b0054785842b1e12367c00380050f26538c3d887bd117e0db409c8f15063a3f747e0889b206718a47f8c1931ac3358461a4fdd88563c243dc94fd29c61f8400285df0d9e4ca27e0c7e10bb20014913862d26c13cc6314938c9bbf13fc7ee48db802a3c2c2158f091bbe001c02780050646236c1b64d658d46176c79848db85fe0c4417988da98131d24594c633080d005600a9215001a0db42158f090fa653f4499c04f277e509a45bcb3f0d721a8c1d98d64911f22dc70b401588563c2400687bd06d9003600a8fc108563c2400687bb24291c365458790801b0054027800d17f253f459487e08027152c58f400d9bbe013c0069033002a10ac7848d9f000e00140098c35060e1c32009c04f00da24cc00a842b1e121ce40038005114e1f8406588a90ef22ca4005888f117e04e478a801310d92ca6143905f0c721b5c686470d9e2a04e49d646f5895a1944230401588563c2439c8d9f000e00146ef804f0dea48540069033002a002c3868f1500260c1c5948c3b17f310ac784804f0c4618949e687e10bb21d2430e4b2980da24cc00380050ede1de445f827511511c360038005027230bc215870d1e11223e2159374802b00543289426802b0a1c0278007000a00541058207067a509c256845d0e3a1804b0246f58dea1f8243dc2870ca234f237ac007000a2ca445f8275284e1e4c027888f0c7e186c43d8bc90de92ca621587b11e11223e2158f091b3e001c0028015009e1654a7187b90f6253f445f8639050e498c748907317d60d24454888f2066317c7f848b7956a47fa44cc86709cd10ae3f0828d885622dc1b6828d181248543a28007000a2c0478a935d167a226245bc007000a1d1445b800b0fae3f04215875f207e142ca97428d9812485445b8007000a00546ef804f11b62ca41b68bf9113218f419c828c9813001c00288b70f263024a134bf9800e00143a184511136013c06588a9116e002c6ef88db17f22bd444783d71e2930263a2863b18114d761498741000e00143a28451113622dc005804f00da032c499956f11514d4e42c923a96530cd4179c3f105e522de0038005002a509ca9588b706da3f043e1959a91db0a4c62748b7916e013c0038005002a2ca44768f15068231d43f04b298c9e2ca2476d42726ba48549a982e71266001c00288ed2b3a40cc00a952b20ca3f047f8854b19654d4e9a99427294314145ae535dab3a40cc7858303242a367c0038005111e0f6ca5093531c8e3fc437780b3107220f45b38867128e21ec5e48c2f12124f349ae87e0a9434d4c003800511da56748198f0b06060a4c15692150e7e1f849ae86351d22226c3b08193069a3fc463c94a110555676ace8e650c9a509aacec007000a22dc90a836d002a509ca9587c31f8154ae285952aab37485445bc8b70fc156662ba8c129b3f367ca13556f8ef232fa6cfcd9f09d2394c3f0552b8c9a3f72a77c09f02d603ba6cfc4e91e12001c00294ef0016367c27688ed09ea54ac7f8556d83d615d41248788aac7129c6d5552b800e00143e287d3117e0db40f5857502de450459355118aea136aa77cf0909d21f840038005002a509c6cf84ad0c6e1182a73d5571e460d043b454e38e6a0014003804f0f721ef43dd87b129fa0db47e088bf29ce41cc5f08bc911da223c7048f15052a21b445394e30d8e1f843a6861b2066188c27683071869538e3dd8fc10f7253f400380050f6222fc5f087bd06da2f2449987351e2a41cc44782951c121ff446194ef29c6236aa77c3db2705539e00380050f721ec4a7e8b37117d538e3a687e0857b0af4a67c34518e9533651b85b31f79531e09a8588a97311f424185d2a053286c2ab8a629a1334244ee8297138930c668690292415162e9b6858b0db630c2a51c82515e6526669290d6a90331d419782bca8f71d142ec8d7b226b44d430e54758046118a826c72b0e52028c82652f1877233922ffc7472aae05bc978959700b217faa36c8c30f3951064e38a1b12e627d44ef943589de56129f0c12f02e1424e2859092959f18a461a8acf18794f1e19e9434a76701b44db89e5144a288c3689492a71724c40368950a62b164c2c789c700da26da907c485164d42de2fd9500a057054c07a4f818a023e02814c4af00820a227dac03d0b0d0e3e1c8838e9eb70f1c7034ed9a2f2377a714c6171be3178463493c71eb5368e6f88a629b43474c689c1510ecf483c30d406f920601bc68942c3878e452a15ec1ff15ce18d43a28b01057a3ef414d9059075e1e2c5be8b2102521d9a15ec1ff0c6a1d1458082bd0a724a84161951118ea381c17f86111782279c4dc958513a12f0630885f51782) (q (ReplayFast.packedGroup 6 0x1fa458189b9155635c44fd4b038fd20f1c2a48581117e37ec8ee90510c9e42bcb2896572cc626dc58194c11a2e215428a88532cb659944df56638a920f1c2c088bf2cae0f1c2c088bf0a92598c4ab899d0f8649544d688631a2e21ac28a965b134a59963bc8520acc71d041e38581254215241498ff512c61f0c9bc958b0a2a596c4b58779189d596e34e86d10f161c4c2549190acaf265c4d88ff512b959466fd90511ae2549c3a189e10f8628223f4c3c70b0222fc6fd91dd20a242bc0eb899b13c626d43f4834f2c9f33cc50847e98e820c041498a0d125a4a844b08d6319720574434880d107e034405a82550fd155ee3eb89e0a0a34144abd89b91a6627eaabdd0511bf655ecb2889feaaf734cc4e087d7136135163a38d44a0a3595cabd96572c9e47741e38581117e1524b2d8aaa95932b24828565b93463fd44b4565785a637ec1e387450c7a33cc3af834f0a2a4e5cb2b965b1b06071c37585ab029e2f94b30c2a72cbf2194965565d9a4a1e2ab2dc3ff07fa00143758a7d246a2b54246924b03ee59665eb845cacaf18f4b2ac7451f5d2aae4cf8965184a2aac5e6565387fe0ff400256518e8a18f4679875f069e1452b27cdfb252147762c68dfb1eb61d0c3d387ab04da0ffc00286eb15a254ea6fdc3c70b020d2c1d48d77090e477459e858307d604bc21b82871bf559367fa8962ab7b4654ade564b8ada036a988c383262204a402156498a0247b426d964781320142b22c0db14222884659854900ce49c2aefc2932bbd246e48d8050a04313bc81084e696ef2ddc1cd5643a8b605caa29c22728a5590620e9204ac7312dc028872d222b10f488a563789ea25b2b18c5e10392379c30c542ba8562812788d19f2c6258dc25b8051034628143188f10ac6f58c48cf84e9248a2812b18d6310c6250aa8f6ce3b23d958c68cf84e92c624914a1556358c0a180c0d5843f008558ce051857709b558c625b80512856068c788562f92e61b244b5562d9a36173482b878909021afa22dcbd70b76116ab15c005039e416ab08c247035d2afe3198abe982f1cc460b53cd8bbe1b849e680caa8af177cb084b53873615445a9540582a642f28f9c3e9070131161f4800480a70ee48f98c4500a61aa454586ab013a40f4a579608988b0ee419e828716fa2cb4097945680a70cf48f98c4507720154b158053038a480c999940501aa45340fe8436ac570ee40368825090e589c0998f791a49589e021858304070a04a144053a3e60ee419e96270c663494029829b104a121c90b8043050210dc21780df02c63324034820280a70cf48f983b9176e0b240498052988b1cbc2f08c45176d589e8f9962b048e06a4b1386beac570ee419e82d1013a209424380430502083406f8436a3e70ee419e91f3053e2edc1648097048e010cb13c487104947ce1dc91f3295e01428f9c05523e62092b0fc7b9147d58664b98313138d585e25c8050ac130a7c02853a9936e152c4dc5287862625b255fc5d922b9227e69295150d7d0aee397829d053e227a02ac33d00aa0aec2428487250e2afc1dc80530591441e0b39107086144963648a58957f015415d8485090e4a1c58d833d00a206fc0cd85e1031a081435d866f2c12449455f921a840b18e41438204a50f026c25b84de9b031d34908920680a7066c028c05100a50aee19e8df923a24a1a02ac72f0e560a7414f8d810c6618e414f829d0e561cc439782bb0d764ea4029c05500a6001215dc29f053a0aeab08c66d0c2d583624284deac131ca431056038e563a42b00c8a70aa22b1aafdc69f09561c4aaf5c4ad141129ce539921b22624b14367887b141157068ca83e9086529ce2ef8a6114e61b3c31c869d151242c43ac8d1b182556ee0b795c094e72984add8a72ab8314346c755bb84ea4c82ad1c74d038a18e45e05319877240fa7b0c4bd0efe3d8442f8835258a4aec527829507320ab4ad18b3d2631568e31a8745069a1d82acec50f16d94de69bc8aab2ad1566e50b8551144d563636d86d9000916662e985d1095a14621eec3dd0b322a0aa96c2570ff5472e59384309f5b177c36c87490b4e2fec248905b23962b5a5e0c5df1f5918463c98ce71c0e4b24308932f13d61e4c805952c8c231e4c7038c7505fe2f0430889e7201626e2ac0c9d513d626f4a618968aadf28b43138982a38b287c31389809bff1d948e28dfe86ab53d41aa555f846e0a2aaacc4ff1dfd1bd628680210de93b1e7638f30aa5f190c89553e1a7c21732a7ec17b039d538e3fe86c70b1a51b2a6cc7770efa50d64fa806d13c9509e20084032abe00129e6c9170d092d3e1a48b4ea77f192488653ad8e8640dc6298c6f800a168463753758e86013c58053619c2e2cfc2bd83b30f194d7680f8b04a6b7176c35192638f12180c913c483174948564c48339137d47fe5ff90ed136146662018004a07f1e342bd8e968e770ab41c682b1207e49fc39d516793ca260447d8a1ea2030ab44f48193168a536283fc6830cfe124c236503fab02283a7eec6810e3212942364fc18f121a042bc846c9e2b27a4ac689d291bb4c2c46e87a89e17347426691a09e13121426b4e2780b610326cfc29b075e0e1c265803d008208f42c190de9ae70b2c870910097f3293c3e18a2e91c7135c26d84850c3d22fe1d7878d11c622fc03689338ad60b9a471c3af0f16) (ReplayFast.packedGroup 6 0x1b1c1558565095a247c70482ed11f24b44461879d18d3165451048f9889a4152176d6bb18f61be2155c7150d8e1d1c7ca87430bea1d1439a872903f643fc15585831c0e14143b484dd05fe247c0418e090f3a230c417883b291235c499782b312ae0bb44cb45c5932626ec47c897685571d14a269472821f306c3c4878b026a1d843af8cfd05fe010c7748b272322090438e8715112a171436390ff0a22141473c94731d221b6c30e810f05561ccc6d888c51a420d42155c2e3030a0aaa087c1b700da4c940048f2f0972043c0e785f51a5a1634639879d118620ec16e932e98371e243c581350e4e1cb43af8cfd00863ba48c882410e3a1c5444a85c521fe141460d8e7928e63a44ac686db18d23c9c0874cfd8ec204d402087010af215f423f84252bb21fa468383c283f7190435696bd2d861c9c3b087890f1604d412084250086120c23f8cfd03f65762b61c6ad0c82498ab60d2270f115af635686410e3a5af45f38ba4ad7f26b44ab8997133a26544c985952b095af635686410e3a1c9c3af87890f161714380813521fe010c225824519f95aee135825d0e292bee3a18afa91530a6c1d78f6f070e01c409288a8a1f7456401f812f21f55ae63d583f5000956a632195a8ad6f121c12388970d7a1b0ab52c29905ee2d440a2964297730bfc5dc8df726e625ecb5296a92d7226443d887b92d6d5ae65dc937312f637dcb5482ff07e25acc4c587c5131e0ee4130842ead6722c4b4c4bb9ad525acc4c18bb912f61f243e996b7931e2f844c54bb9ad525acc4c182ff02de2ee44c887b10f72263c4c5910b2d461ab4b4d4bb9ad525acc4c1816f05fe2ee44c587c5131e0ee4412878b086e5ad61218d1a977305bc8be8767177225f28bec27f22f95ace3ea87c70fa225ec4c7898b07725ac63c592f122aa2df2b54c2ff1c163834b5496a4930b26243468984a623121c0189310ad5b1d2c5de8d112d5759e43d4510ba216346ab54c975063e2554706816f1c160bfcb5489910f621ee44c7898b24ca5ab400284a52216346cb5585d2a2170eec88556ab894a1254a6d8d1b2d555abe3c7841b01d15ab60b783ef239615e43598788a4cb09fc93256abad4225f2b54c16f2d4f0fc41308434ad331d2c5de90372d3109863a583f1177a40dc3d485a104c20012b52c9830f761f444c8898b177a0fc43a588b129261b5c36e809117ed5a8e0b7833f07722cb421b9155050a2df468d969aad4305bc28685d6ad3f15d43c750bb8bbe42ea89ad1350c2d5a763058bd90f21041e0838050ad370ee43c750d78f1a435c3c5565d878259728f5c3b91be62bcc74b86ab23d5227e3b3889ead3316840024dfda0ae37f481f56979972338c4314e1b9c36164c03689ac9e8b02cc1878cb9151e398a767cecf1e893c3e04e8f0eaacb1774ab2409381260142b4ac8c32d2720ecac056918d8e35ea2d6c8650b595a3e0aa85aaa59b4b342c78a24a59b01b4966568d98ea28ea73cc7891cf21e2ab45c03d0b055a262ee81ac990717646415687acfe0efc1e08b3f2d055a0604e9680ad0b346caec878f09563ba2b41cd1b0f115a0619682caac130a74b04459d8fc21a8c82b8b07000204d42ce567f8f161e3435c8d1a812f025c02847df8d721f7a3b3c5a10ecd430e43290c2acfb071c3d4967ba97659e624a85aa9d0f1c9c74353e38e4e1cac9f15677951e4952b3ac34723a939be2ed869b1cdd01ce16882c900e60a740285673886210dc12f828aa3d704cc1a084551aba36e27a2c5db0d462c1c3c48135008609147a24ecf8d521e246b2cadf09063592689c6471a691d9e2d1800484fb18e43a681c51d9e09f417e914d23d602fc3b3427d838a1d3431c827d0c3919d614a94be84fb3b3c6898da10672298439c833113ea0bfc4d695a3038a18e439685e1141245e433a800504fa1f5451c84ad17a519d652b867507f2020c4ef8295071a55426d0c1c50c7236846984d13838a18e49018d13240d48a619b9228ace3178430e566fa3862822b36c31f060a298485789c6a6ef14149bb566b9e523384154c2a900a11b5636986d500094de61278f24a6934d2451c8f7514114d269a48a08952718bc5498b0aa6932f1c515858f09d6152c25e8e4d0c8e23dc5808e6523934de44d64e2780b2389a1aac65106a91dae34e86cf0ed6293262dc29b070d1dae36886cf149e1b44367869d0d361b54369800518b61daa678c2971fce38123b5c14702aa1c1451d934907d210dc4ea966b0ed60d048e4476b8ed61a1c67887850f6a152483d8a2eacd70bfc45d882f0f62292c1a0834b134624244c34c5b828e0554018907b18b559a650e87b51455599e39696658cfe124c34156638cfe1a1423d846cacb71e9c3d48d052ca3055400251dd86622d2a7adc48309b936f61fb8dbc9eab027c09a84da9bbb14241a380a101e5102e02c805b0815335e2a58a2a98e731cc50d86530a0a562a639c6532ca226b48ee8a39097a377419c834f0696271c4b989f5011234b463980b30bea3d6c66b4ddd897a377425e86532ca226b48ee8f55147228ac703854b0ec21d1c6b89378aca30d146798a4ea3bb142cac54a85950a474a8a2d515002937ee31e89fe913f3c043ab850f177a1e9c3d591450dce123c6928ff90ba600c42bc889e96070e1c1c0814d08191fa61e38581117e15248ee9051215e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c6ac68baf000909c60878b7d017e1e341de9059215e14c434e93250ebe1d8417f952723563e54096838b03f6157400885011a5a2d14129d3250bea09746968f950d0e16e417687250fea20fc5668419266e17c40c78253132647fc4ac42538ffa21141b283670e4a20fc42781d719e20b640db813b11f209c438784170ba601842c690e52a5a2c44129455d821e2df405f878d077a416485785310d3a4c94a93875f23563e541c5855d0a0a31cc696953d285a20ac3e195d28abb1d7ca938515021e2df405f878d077a416485785310bea1a74992875f09d21d8417f952723563e5464d81fb289a200c70384b700a229f44de89d51a5a204c6788867036e59c497245318ebe13a43b082ff2a4e02fc8d59059215e043c5be878d025a0ef434e868700da237429890f31e4e1b1c36b9297137a27542ae83cf2aba0f443d589ed0b1a317a2aec8db1f2a1ff4392888b107e3dda298c53120f62a5a298c7670a623402238d23908931d9c3d542ed935e15744e6425d9996272205fc10f0d6a1a740fd8bdb1a3a02fc382825d0e861ea43d38f270ec2107c12f85ab05121fa485788dc84bb02fc08786b51a3a2acc0fd869d17b609743f48287215e11243af82ed2a4e13a430844498e8a2b1a12ec1fb021e1a7435a8bdb1566347405f870f0e0a2df4099812900621acc12e8dad089236e484b82ed0eb61cac2308bf8889334a470385491b8e3ae43af8471089227fa75ccd291e8e28ac52b87791d713d1e96f8eb9942213a462744718b521cac84c8f4728a20fa40028471092d371e1488f951e8e0e0c20f85c50ec136b66e3825d83f6043c34e86b517b62acc68e80bf0e0a152463a94812b3e36b4144825d0c3536b617f8e07066a107c1a68d2d0f0e3e5446d8eb91b5a291451c8c0514353ae619a899313723ae473f89b49b5b3e54765895b07b642fc67841758c36185c0c381ce817f043c35a8d1d156607ec34e8bdb02ea1d843af84e905da02fca9387e9067257746d686119c0e5afc30894409b5b043c34e86b5156634740fd8bdb017e1fa446d817505da1d8419c8f952bba549c3af84e905fe15243438fff21e63c9c36386d7252e21b43fa87fd102620e4431888d10de2c94a608dad0b1a071c1e78f778cca534a6d6cc8b1d7a3ddc63f8d9b1b593c9e3d481550f4d02fe0ba82ed0ec207ec087869d0d6a2f6c05f8f271ffe40b4a9190a521e700142d586df152d429635a869d16fa04bc0948ab30062152482a835116e6100c3d5858d1442291c4ea94891c5e20aa82ac3f5086540b605f89fe9fff2b745684f27821e1a7405f817505da1d7c27486b51a3a2acc2a48dc726063c9c50489a314224b7c47689bc9e4f4c0c34e81fb0ebe1d8435a8d1d16fa04bc5598bdb0d661444703802306a21124a2295c1000a128cb2c4dc7821e1a740fd86b517b63994a9040dd93be0a544d640bf821e1a7435a8b7d025205d43b080dd1c561d7c0998d1d03f62f6c35980be98f722c436b8ced177e001460dc1550f5102fe60d8514802f02fc00b4c1b9ffe306c6ed861b0e5a37c4175808098371c0c2239152980b30144d640dd82ea0bb43b0875f021e2df409781290d6a347455981fb0d3a2f6c018854901ba0d4421984e90a2a306c6ed861b0bc2491a60dc3cf0d8e1b5cac68e071a5a0fa47ca88db21ca472206ec75f0ec2306c63d872d0bc203740284c7b8e66219489a4c1b8e5e187430b826b16850bb608786b51a3a2acc0fd803116fa582417648dba37e275c3be8a2285db2c8446d818121e505d60878b7d02661ad468e81fb0d3a2f6c01886b30e561d0c3a28c1b05da59d4165817517f2008c3ad84471fd90bb660d871b0d8e043c35a8d1d156607ec34e8bdb0e861d1c3a287350e562df4099812f00620bb43a2874318f61be41368433158d0bb670387e905da4c947ca87fd149e230c3ce89b307b6275260dc10f0d6a34740fd869d17b61d0c3a287470e562df4099812f00621acc5eb8c1b095e2fe463d87e9149e3324219844e98f71d143a18c7b086e2b1a63dc7451346247c63d834d089d31ee3a1891f0e8e1d141a8843319923cfcb22896897f30b2c5fc836c9837043c35a8d1d156607ec34e8bdb0e86381c3a287470e6a1cac5be8133025200c425182ed183659d416580230eb6117a60dc7431c0e1d1c3a287350e5611241c19451000a0fa4563c44f149d17163a289a305263cfa227c7452a3d11269928f95102630dc433882b08924194a444449a5424b92176c7e91ae24c9495081751f2a0aae409886725c905d61a282ca821f07ec3c4878b071604d460d810f0e6a1d0c3a28747055600042418043164e464411d824504823e542fa871d0e2a22543638449289a133c2ba84d51c0e370c176876921fe1a0c17f891f089e4c9437c879d040e015c461835102ea20bc41d8dc70b8a02bca0c44498906112407384ad0b050aae08787450e861e243c582ab00821c042bc856f0afa11fc3898ac7149e1d1c3a18af3117e17d436387890ade15e470387450e6a1524704879d118221ac2908a20958f1c4c36387431c0e1d142a48c7b1aee10943b48a4f1c1213a43a2873514223cfc4ea83db158e429267ed02d0a2931ee09a95d90fd20f0a155c10f0e8e1d143a1873518361e243c58135071607ec0218ee9164e464411d8245048217d438e8715112a) (ReplayFast.packedGroup 6 0x2f1c4128f95140624ee63388a18f7e267c516951d1305102605f939686db559489a42bb817e22dc06d806d2c7a4e5a0ddc745162d029e45080a7116e036c3a28789057618bc2ec9231293e2cfc3b08f2f037632541a842bb8f121e3412488a1017e22dc06d874500da0b9c11686bf2c1e12142409153017e22dc06d874500da029c45082e7045a0aecb0784b90f121e34124927927ca40e4ada9437081216341b6893b0f82510249dca5d13b225b475889c09143029c25c80bf116e036c3a2806d05ce2f1c5e18d250f1a20941c58b2715be121424085451e6a03e46f2873312662cf48a98d2d141224cc7ca88a1139524ce3a28335293a3992450c3011266399445049338e8a0c0431d860f11420cd417c48a18ffa211449b89b2814f02fc45b80db0e8a01b41738933170e029c5e38bc3167a34943c688251e6a0e2cae28051114218ec504893b0a2a396c7ca8e7892775044afc8de7127539e605f8a030a2a1d8c3df82ff1b63483450648a1817e22dc06d8745170e24cc03682e7014e2f0c3c68b271142586a633ca57135a29745228cbf1321228602c8ce9294d029e05f88b701b6029c3178b870e8a01b41738c6719d222849cb4c6780da02fc45b80a701b618bc3a28c66992b22dc06d862f0e8a23146d88545024e3a0a053c0bf116e01b417380a704592e1e2f08050814f02fc053803f1a4a4f0a053c051116e029c06d893300da0b9c79a92cb2342010c3a285e128720c0464a86231be23c048898687090216342cd859f1f9a5744002932909d234b42fa944128061b1c78a818f170e1e726f8c0bf00da4e5a64ac0bf116e036c03682e70e8a1784b14805919d23252633c0510bc2586a499c789017e22dc06d874508f624cc31786bf04921e32499d4d71be206ea163c131048a0b1c1e148b786fe348a04ac09500a10c06180806d264a1db41bfc06d12660f1c8ce878d0a12464463391228603236c73c8cd7017e3ae46d68edf06024f543b3837f1d86236c73c8cd71d723b7c18093d50ece0dfc74c88bf25be1de44d289ed1eee25ac45b81d719e618f490a958b1896284c2828a00916f236c66b88bf0ef2269473c8e9913da3ddc4b583171d723b7c18093d50ece0dfc3918989116e28f40c98a010026394c2828a129eef3ae43bc8f769e370d3c679430191b639e466b8eb91dbe3a6445f8723079e0fec1fe876706fe3c6c3bc89a5137e27b41808f471eef3abc5004f4792d659dca694f1b91b639e466b8eb91dbe0ff43b3837f017e3b0c6d64edf838e2b5466d83ff00093b0e74c8dd38fae279245bc8bf0e8618bc74a85d9218651ec74582a12a1a0fec45b96c099af374c66b8a549d73291c3bc8a209d33019c6bb83eb090e56f274ad18f1a3a1ae4838407785420fec7d487a9092a52ec379916304ce248c1c483b300ee045a73cd2df14ae1de45154c479472286c5158973188e271a71ad13d091e4f826dfcdbf1b8f051c8ac446f8e5a11ba6dfd15921f605c26d6ca250ef229426a7c75f210a1d8a66bc77914512f3e4f1895d132e2f3c4f24ccb8dce1ba40024c7b945a28c43448a328c2308b4a4c8610988f0a4c0094bf999ae286a5d7d4c92a8a265a5a2c969144228bc91d89a29623177c84686e10b4e05542d588dd193e252a576c0bf0a023a643b1480990120342563c295102523e617b82f51b7e00240e8484f8b8e442a419c579164d200e5b184368cab001405e83ef17ed18463c58d191cf116e6020803d0b0651222aec8db10d9113e11d82411fb902fe05f86350ca90bb65f7857528b25442138c13913c107ee40189c8821f0f6c7f940e7937e275c4c48f4512d502fe0fd810f0d3a2df405f905923561e341c583bd01ce09c43b0875f05fe13a4176855d002214442dc8793264a1cf430887932a36113c4ca89cd1dbe256c0448f1b0571113e89b844f2591200e3e189d08c23265c4bd89c9052a44022dcc0e7017e46ac1388761021e2df43c683bd0ebe1574288835100220bb417f838b20b21ad40fd85b900da22c41448c7b147618444ae89e7132e25ec4f189c913ca0a5439dc193002518464ea89a3052a1cec4198b250c2225544c08983247625fa308c295032628bc5108969002628422dcc9ad01ba25cc4c8948b1435157617682710ebe1d84073810f16fa02fc3c683bd2356416434e855d0b72143c19d8a091f2a07ec03688dd11b643cc79386d7252e094a2dcc3510a2a2824238d05308e222c48cc455d84e21d8405f878d2356039c087869d03f6311c3c9875f16fa0ef482c855d0a1e0ceca8d8f951a5a30dc4cc89cb12fa38d44f0455d84e21d8405f878d2356039c087869d03f60bb46238b7d077a41644fe835105a626644fb89cb1d0a1cf4227cec324fd10664bc829512e90bb607380bf04e21d84087875f0a0a0bfc34381fb13fa25f48d5899920b2272c0c9878d071631dc58a8f0284e3039c0878b7d017e1e341de91ab20b21a740fd87471f2a1d143a193250e6a094e39288352911039e0878b7d017e1e3409683bd04e21d0c0738c732b0e113a073c10f017e09c43a1878d0e8a2df41de80e72ae22b1a073c10f0d3a02fc82c82710e864c948d590af1f2a07ec3c68c9b0aba1d1439a80e70e4a20fc41a8b7d077a17d4096838b05da106499b844f1a9e3e5412996bf15da47fc4ae455d8e523a52040c08100a1)) (q (ReplayFast.packedGroup 6 0x40a451c434780da1a8c34d80c325750bee3a68f2f1e560142174c6e51abd093e54c9378821304240284201a13e025c16541c9aaf237044ee40c38e9e02663538a991d4e176c04c8009097204242a093fd2c92167c06d87450c5e5252054c3c5026d0266028809900da3a9c35281c901520a740d1909d068e0d0419782fb0186036c0518f808187068c14e85db0e8a2b0c31796310402030c6af816102ad072635380991d4e1a942ed861f020a3e0406d87450c5e1694399853d03921b8c8e6861c81531a9c54c85db01521ca425a80db0c5e08042a1866d1c5108062cf859b0a6e07261468223190102a63538a991d4e15149fe824f0cda00140e480db28be02a47c041c9839229b2054cea702561a9c54c93fd0d4a1a6c0548f370a02487a04cc6a71d4e042c174874f078e12d48b8820128be3e04b2480991fca514a3a7c06d0d461a6c90d4673845e484c572420184023a9c08586a7096a45c42a28ffd0ce60aa4b4783888bfb2f4402842019d4e042c03686a70d461a6c977820124350ba6753810b0d4e1a948508d3728a619cc17496170a8d0ba63538d370cde3a9c08586a52142514c14d945100da35640028c2105d256dc6708d51216a115459094fd068217f430d874e9a6f176c88b940a85d3176c14d806d18423e7467086a51d4e42849ed8d37026650cc1748e268227044c02842a9854e0aa26afcd5f00093b8683b8ee1134d41de14a829313b22704829c3e50752019c81c878a9dc33b8482989c105224ccc1dc82c9077220943c581332a4a2cfc1238a8b090e2f6c8b08582a0a70a4414b829313b2269c1d48bb7104a1e2c8fa82c89dc32964148928b243601b4829907713820a5c14994e9134e2a1c1d184310702059c770918300e250ca83bd21b20a64a2c148874b05ea1ea41359698a0e332c461a505387e20fac4e0829713b140e62438431085e04bc12180429f5f16cc9664fa38e7218a461d4f0d8bbe23c49e64d158772014c3c540ab8b663ddc52c8a030a0e4a2c1478d1513820ccc1f8874b177a5ab43d484950b560a64152809102c6468c21a83bb077a02ac8344dad8dc23c3268aca031f46141c50a8f7714b216cc147806d144a152c2c784f11a2a215458c88a7186a188c52487491f5e214c5128dad0a4140b641284870f1534567bb8a590b660a3c0368a251406141c68a8a14815702ac6b6502b84be47a27d1cf7714b20c44183898b0172269a762c0a1104a0cfc8dd91571a39377618081ed1d9d336614d8732920b17442eb85a1096117fe1a6816f2b2e40ac2ff429f81420d1c28480271f4633646ee81451d8a031c482829f087e403ca0b82cc9d8b37741a3850919b2051476280c69fff02843d04fdda3d646ca7dcc3a3172640148f484369eef49f45244f4b996e0fec0e38d7f1e6b168c2d08afe9e2b1e342bf8e9692771764317893a9da30fc43d486130dd648aca124ec38526064c61b95f09d730a4c7684eb58e8a177c370908d285e169c5888f2707fa58ac2d5849115c939d63178e2b1ce93ac61f584309ceb1d1458595390c5e176475b850928f639d430e4c0d8e8a3032741c155292939e639e8a5c963b2c746124e6b9cd61d92738c0a106e937c62828762869f379c32782bb0a021da415d834f068a3e04a8085611e4649826f3c0a705761aec67c409b8136014267cc06d25764be42809501069602143b44b878e5e33e45c34b1785762c5c3a28de72bba01b473885010a0a58826f3c2bb162e1404053806d1f793796ac6861a85cf18f419c82e6992b2ebc4ac8993062e26c20d9c20b041259c414181b297874c544dc4b178c7a331249dc7450c3924ce17d8156882b14241a78414914318f4ab842bb91420aec03680a7126611347de4933914201b405392f89143029c15d88a101b618f4aab88e580da4aea45bc0a72575228606d860f8e8a577215dc0db0e8a183caee82ba85cf3ee44728be885770aec06d863d0e8a01b417380a7116e00944508339038a3ee45f4967111cb08fc0d948a19142278c50c87b7143522864508997135a26544ab8eb1132522862fa88a113be25cc5319555138d228645093ff0f6e0e644f1895d166626c245bc0db00da029c01b8fbc914325c44ee89f31d622712307c0db00da029c59e92f888170ce420a42bb81b606363a2960e81c70efc3ae91448177016ca3f40a7881602ec053856f0aca2acc2a480bf116e036c03682e706022f1c5e18b2704862cf406c833506823e540718f951a5a24ea071ca1514ba28cc4b689c1134e1cfc73f40d9886e10bc0a388e48177029c2b78565156602fc45b80db0e8a01b417382bb0176102c5e38bc30ec62c9c11e824704863c6c21b842f01c603640b191571142063439890770c1e103c664931b1e95183e79782a300a10636036873309720144307818d03963322450c30114121cbc4998f951a5a2284501440b814e15946f840bb814e159403680bf069a4e5a053c0bf116e036c3a2806d05ce029c05d850f16161d8c5d1834d045902ee05d88b7014e2c5c19d80bf01b61d1403682e70e5a1cc425c805103960be417a80bd0c1e58ec205905b1d6a5462307d14f265102ee58b80a7116e036c64a833b0e8a1cbc5c380bb05f2183c3b04c95962e22dc06d94fb0e8a3cbc0284b17916e029c06d8f1b00da34b405382bb116e0b9c05f83011be2) (ReplayFast.packedGroup 6 0xfc458841d9866a1da202ec9d5271227543a28e39160246fc4e68cc512b613bc9cf82d31a5607ec49089951f2a02241828c2510aa217c54e8b99101a20d486a8255019e0174aef87fb03b2207271cc9c90b6a27644ea87450fae55244e84cc59c7233144ea4ebd8a1e1d7a2dac5b516da27522dac5b5237e272c0fd851112b6142c4e889cd13aa18d43a2908513922c044ca8e8f10be20d473295dd22b226ba2dad1bf139607ec288895b0a1627444e689d50c6a1d1484289c916022654747885f101a21545cc808909d23c1c60689af1d7a0bfc2da8c8ea3ff14045b651f98c0a58d40d581a31b8147d64e49085a10a27428f4c32f05321d140e591e8a3df53ec04d51e985ea2bd48e6c151018137166e2809aa393040439941fb83f627348dfc9d5139646ee2828e52a26f05ec0d641fb897a44dc2d9854b2836273c03689df0b6612dc0fd42fb8bbe0bea8dcc50f174544de89b89d097a31d1c2e08bd0a36719043af51a58a12399a8d0c74315d9463e78a91b920ad42163e787d7210917fe28088cb20ca391c01385fea30715d4280872909ae1e349078788a2b34d2caef4e318a2238c28abc7432be9421684289dca28714243b24e899d12450c81a89d4a2a305bc1998434a2873a244ea87670e922b5481b91429d13272489b89db13963a248ab5101967e2e92744c9db0e7227248618be108e212b44ca89af14ea3e5488087670dbe3a244e9915112f23e8c76184ed071607ac4e651518ca23402744c6431d1144de4ea80371395430e8a2913711b7430c46d514593ba07240368da4a26f45444ef9145226d455e3e989d8a28b45444ef8275089e45128a8c275213342644e4514f8f72277a856c74b215945164ec87d3139144de4ed942f13a93f0681f806d0f125a0c2bd823b1f8245443939232889f01b434e86d11826346c2bc844f207d44be0988a8aa24758241674b95850e0fc45bd9117172a05148fc511787e20cc4217400d850e12b4328887b0e3a1a7435686b516fa2f6ca3b816d092a3aa4219826d0019444eb4e878f034e346a6f4cde90346045a884c34924a5440667689d488e31d2c23850fb815e4052861c06d264942d61f896aca15b17046428448a14b1d2431c86d71b32237479388e8a13310449ff912f0f82421605f89d8a0ef17848c0502b9d4e58d2814c09b09bd406e04a84da9fd3045c399404b8096130a1eec73d07b93f7605f8fdc80ef01b403b4fe5897a497a7cec7412a053cde05f967c98af1ce462b404f817e013a797d43f2ba53c36b0494f89b83045c6e04e6b8dc23c32087c297021d39a6acf8a6697cb04345f24e3d85325a02714c575209537fe80d875888a715d42294dbda99e52026cec2a11b79302e3708c0a851f1d441474ceba34a029a582c06d24b912de71e80a682030a8c582405182020142086c10d00a101fe03f805080f301e4028407580ea014208bc4b700a101c603880508013002408b40c180120302063c009018d323671a87a694ff3214b4c4899813e15dc21e84e08d4f008453f46a58d361a8c29b806b0d4e226432486a51a8a55c49b78d17275a2f44640850b079e4c2c4f084b118de26ac50c89c5007625c2637c7cd140530865128a290f6628aa44cd2bb0e862262495ca290b1e28da44ccd97264d1a9e03589ff0c9258e49bb43d9825a048ca29406b80d61a8c34d936e868f3ddc4b642a5938228540548a2482ef28a44e28a19253625c441e80b309de165444c416185521cca054c551196501ee1ec8a6280d71d0c0358e690ebd01ae4ff84e900d624ac0b087430a6e0d1c35386a50d461a6c2ed86470a2201ec629910d05160bfc05481890b1a05dc1c585e51f2a452c11484c1241a21543e58b99191a2712114d4b5143106263a18c530f4e1eac37383f5085505de6298ea9000a59e44a5849110ca062439940a98e86406457d91951d5259e203dc6a302c23082035c6a3068e058449585810e8614dc75385db045201ac3238e6519d6014415287331fd201fc03d8c8503a20bf491783fb02ee02a2114c229125605843a186a70d4a1a8c34d851506764c9c62983f105164cd2114c74304520cec7354229804627fc1a3892b19d631bc1144ceb90ca3e1a114c64702c21a9c34d85db2baa016c373822922121a12637c64702c21d0c34d83fb2baa37fc8f7415d946e27cc0ae8970960b0a94028492b8e8642b20b0c7430a6e3a9c352869b275a2f442e08161125615dc2808b0506a205ac48245c1990a100c637416199022f449d68743068e3a9c352869b0bb623740b0850f1d6e43ec3b387a504ca11b434241618a6e32045e893ad0e860d1c75386a50d461a6c3438d9d19d617040b087a70dd210126e0c5772c9104e62c6813899d71d0c46e850b096227ac6759693117533ae5268da5027216342e985490f0a0e4c6754db7868259ca6d3cdb712ba25ec18789b09abf280c69bd57b13f532063a18bd107fe0ff463745379cd214dc4ff4bd18e86071c3d486e90ecd14de29b8bd10a16345a5e8cbd106821a8c610c69b264d2f46886853694db01ec028466d9b4e014229bd6090a6e1a8c34d866d26ca1d823a7d271142119b61a092f88a6f1cac75386a50d461a6c29b909d0e56516c9f192f923a214f22d2ca6313ba27144c78f4512e114f621b902b086114de35183412b2512e609980ec878b))) (q (q (ReplayFast.packedGroup 6 0xfcc3b3825d87ea4ff209cd547175e07fc28587432c1e0db4a1785010a1e13a409c832f053247a4481808313c22f544fb84c510b62b346378c4282730db4aa3942f175e07fc28587432c1e0c049f1805d26960f3c280850f09d2369c985825d09761cb439785e10272183466d90091d7e29ac0408083098a215454e875d1376259c14b8ff28ebb4bdc5ea8b228c1b168c3d288e882731d0c30681390f4d12ee3a1850126964f8caa38baf2c1e4ffc3ae836d2a8e1d0c5d7960f0a0201b4b0484bb158601d448153ffa6161d0c036949500ae187489a8b432cbd0db6aa38baf0a1614043a18c0d0c5e1764197836c975f551c9a58baf0802100c3b393fd95aa00125d7d3e32a8e50bc9a583cf0a16143c9fe89b31f2a0c049ff8b3d175e422a9ffd08b061e0c144ba53fd8a16143c4af53e597ce12c2767c59d1d9d4f8e285852b13fd4f86150960722c54f6e4d18a21279b28445b78968a763543c4ab830f13254e7e4ba898112fe2dbc4aa53899cee4e0602d8057292939de73b861ca6ef288c509896b134a262418d8b6ea6cb059c2188435076a0a2a9a5d3372a8d0db6b07836ca65f2ae49975337a7aa4cbe3b381c6a4ff00dc4cc452b9dbe14ac3b352718a16194c68b41b3a64a1d1c19c81c50365497e24a8090a43f45a473286350e8e4846a5089fea2d326f48dd89b2a21f14043b450798f6e271a738c3431ce1409e049936901e5404e196900e9f0b424c2e54dcd812a03ca6dac2871b69372671d904a9b6b12b48874ba19c763e22405c005094a4b622dac80b0b6a28ea405cf850b6b36d43bf9013171e16d436b8dcd0f6a1edc34691691b9116d63bf85b51b9a202c3da868c90171dfc8098b8f1b6a18d434390268b6b36d43bf9013171e18d43a286870e2641e434692150b6a484493f95171742202c92f52158e8a3b7c246965a901736d43bf9013171e18d43a2880b242249fc58094cf24e141e66da877f20262e3c03690790e8a202c8ff81ff2312487c93f8f950b6a15441cc959d18ea497c17f885ca3133414841c7670f4d404e3bf90131b6a1b5c3d88dcca0c3059c38584ab2b81404e8098db50d0e1f1c3469027a0c21c4a7d3c5a31f4d404e6da863721053f9631c91889bbf1d343979026901736d434390831016261636c9214901736d48418637130a56344058004930b4cbc9b2802324be1dfc61789851b6a18dc809927f266e4d2c5c784f526ee377c90f8089098a2c644538c350c523f944e953778efe4c6a9a5cdb52a5616d4908868ca66f36d431b8d2107f22f92809cdb50efe4c945c7901306524d2a809c77f1b6a4c945c78101266e1d3417b92c90806404a9b2d33702021dfc3a6937705ee0ccc19d9364a6ef4b349bb5379ab1a23a29bbc77f0ff64d965c7934b8f92372299bcdb50c6e348400b8db50c6e1a1cac6861b039a4854002532f8efe36d499483311b920ce43e48b8ea65307148bc81011a62474c0a880052b1a4ec296fc715112a1be2908c77f265230bc15685b325be01b43a1921120f14b7e3bf92dea6531dfc96f8db50e861f3caee8dc8a4231a342a6927f07320a546da921121064194a50925f10ba487a992c32f18e94b7e3da8dcca4e303241a881ff24231a343e78dc88097022402550619b6a12b48414e59ab1a418472c51699b6a3f248414fe58efe30bc1cc82950f0221727d3c3f524113966ac6800504fe1c526fac19b040912be23f84ae8e2f563438b468d8d1a28b2617c2ff1cb23e9c617898525be49c45c783111bea0a648b4874d24223f945975211a5ee45a472c8c2f130a49c45c783111bea3e9c96f82990e9a3444ac6868724224854841531bab561f1c346c68d146145a68b48c2ea62b14347ed5271985e3e9c72c927125ed273668889cca5bf30bc72c8fa725ee261493f831d171e49c68329082a43f284c3468a0ea107420c5004c2f9f4e396497b898f185e26ac18e921e985f263c7d38e5925ee30bc6fa8311243f49c45c74fe585ea072c9b44c2fa5ee0bfc72c8fa724e23f9490f92df017a30bc932816f25894b7e964874d14994b361f683ef00094b2614c9380a43f281c97b921f00b25634526521fa5ee1a1c90a8a4c9fcb4bdc17f8e591f4e49c45c7873905321a1c036874b07e22dec83c8d1105ea02bc90f92c900b61b740e8923117e628dc98b80830142405450c886316323f92964caff185e1eb48be93cb0b860242938d065140d3e9e17f92f71f4e263c4f98323171e31d45264fa785fe4bdc4c28fa713d20c8cb468b8e9f4f261417f92f70d1a27b41918b8f18ea291a72ccfa7130a497c1908dc91f4e497c4c28327171e0bfc97b8c751f0a3e9c4c2925f064e2e3c97b92711bea3964732527fabae268257ac1af218a030457a4fa7a4e237d44c78971064e2e3c18d89ab25ee3e9c8745271a4e2263c1878970a4e32614187925f92d61a344b3525da3a210c4217816d24a70a1402152318ece1eb290fc74925ee1b5c90f87a8a45f0a5c1888fa2a43f4bdc36b86872956281c90ac63709461c4a907c6d707d6360a906c7490dae18b4751911b2d7653f20a5d423029600228fac74326dd46feb5089fea2b31ca4a7f50d582ce4152842d11127961d9a71cc639216134ae0b78b4e998b0a14402871c939b563430b47fb867623f202ec9d5139618ec02e89af006e39948fa41fba11a) (ReplayFast.packedGroup 6 0x188c09c8e7313fe18f431781410d8e2a5c2c68301140225f44fe89e113ee0f5c2a589991206020c6494141930628c451689e7141a1a241eb8b2318d6267a071c0e31a6637ea058c0b10281038e0718f3b0c2318ec3238a3a81c7371c3638d7f07f601741f887431e4e04e42f386110c763e3c1978b6b2cba14140718af518553e3e4d18f8f232629427c7ca49130e0f5c4f546118bce35fc1fd805d07e2196464f8611022e336c5008a0312fa27841eb89988c2304e4053851516d6184272ec2992d4a14f41f796429b8f371c72e8a009e971f2c3d98a310272295a72ecdc7140e397409c8dc714061f2c4fd4ebfa4aa26ca72ecdc72b1e371c5044e53938e14045b48d2d1d7226b2727c50116d138d64f2854d13e5371e31d8dc714910d4e3a183529b8f18ec52693b7149e04e494c4dbf949e33de31d8a0899b747bca1b491b896a1d1c99d8f2b1236044c6ce85451ffa001497e8cf6991b0e648764c818c5e3972637c097010131862f387511bde31365398a4e954b2a94a2885410a8a12440024aa582222a92621c7730d9242a25e8c63f17d12ebe1f8833302de45442188241051641a494a453d877214f416444498e9240d42244b89902e4d3256ccf231959234646881ab1692582416548d1ac120b3244fc58f0b2650d240bc77f25f204e4951475d887a191ca4b452b878e1d1425a8732877f34741df852a8dd3177404d452b9a3a06ac8918d1d09aa531404d403380821adc01944bb8ece3e3c002445b878e01721b6ca25068e48ec4d34253834e081a0b8c0b31f2232e209cc13902e2345c3238b0b13fd05c6295836d0dda1d9c3a18253102e05c409c8b690dd607fc6df87aa86db094c3a181390ec60d1468b862316d205c429584bb0cb202fc36f86dd0da21c1c3b38005060217342ea8549028e4cbc02e8a4d0b6a27ac1c9836c84a705c4295813904a61b5c37686eb266e1d9c22d80048a3b0e645c4445b80b2371a129c52b0272345c12981c704da116c36e870721ce001222dc74302721d8c68b81710a56455c32c834b1b7e016471a42538e8604e43b18d1702e214ac2c685a30ece1e9437486df04d6455c32c8339018a26643a181390ec6345c0b8865906960ce48ab83010c4612ec28e825300ba2f4422d451d8e8604e43b18d1702e2196419c91570602188c25d91a125ee116e94b8ad91f890db628e878484e30aa41c0425386ba09c20b8c52b04a61d9c376875d13461d0c09c876306da14ac12987670dd21bb436f85a3102e425caa78a4d23423c04b2e8171113e116c3c6489f9dd200c48a048818aea08b23aec52b04a61d9c376806d1442220443782ad0e8604e43b182ff24e20db429582530ece1ba437683010dbe163425d875d00ba2ebc727822c8ebb227c440888b055a1d0c09c87631a2e188c938836d0a56094c3b386e90dda0c0436f86c709761d7494b83511eee23445e8c6871c2e4bda468ceb9215226fa440c4bb0e8604e43b182ff1a2e188c938852b04a61d9c37486ed0dbe462c41788810bd61a1c97b8e170f163df402e489fa4e214ac12987670dda261a3f2c7cd14490db609c874316d214ac12987670dd21bb4180826b0f4a12ec68b8e5b0c464a5c1b68e9920ce3f14379c6870f1618361dd968286db14ac12987670dda04e43a18b690dd2099c3d285a300da31bc154838107120e9c004807f18c1094e29581390e86094c0c487630022394c3d5939909423132129c52b038e09b409c874300da004472992710c1a0db4379805d0fca2f4494b82530efa2882129cf9504a51f9609c8743189a52ec985948519191bce0e3852b04da18341b6813924e2394c3a180110ec632041fd86f3189a0d44250913d0b9a03ac2bc93928c1b1d0c09c80111ca61f92295c60d0a5604e45b589b30c1a14ac3a1813916d2278429588170e862b0c02e81390c1a1d8c17f89ff285e0c044af83d11611183609c852b16d6345c31d89bd0e862b0c09c852b16d22dac68b80110c76205c94b954f00ba01b414b9581149a20e46fe855c8a5714ac4ff87431886227c2958ac300ba49c46bf92331e4e00141f992970c1a0c0461b957e8c1b04e49388c4311a214ac94b8d170c4612ec0368fc10d0e261c51089a3137a183475c48d1a4e204e468b864d0e861d8c621852b19b64eb41a88f77275a23445264cdb8e8614ac5618c6fa4e204e468b864d0e861d8c17f805d175e12ea621c74314d52ebe4d18a49148e29348db8986913f1d0c561889f1f292b0e3d487a707fa1d9a44fc52b0eba4d5c02e452b8a56017444f829524fd227e3a1889f14d748cc79392950009227e44f88e9806e26ca44fc89f0272345c31e803712f9227e93f874103ae0b4ca178301097604e43a1889f017e1e9c01b87630ece40d41a8927d197e280244fc741285e0c0425d81391a2e2db431192f71d71216e0b380048ebb1d0c1fd8f4b1f521ea419d85a30ece168413393e08de715d40f591a10e8604e43b1934f01c3464427080e122811836180877d1902430a25dca3b006e27f21b6c8bf02721d0c5b48b6b11ba3c0405f88170ece1e9c6df962d006e1aac37941398a160db409c84bb13f904e609c836d2a8e2ebc0ff934b0a021004874832f113d12ee9f1805d2a8e50bc1808743175e583c1b681391e021a1c0ff850b17aa26cc14b87411f8904e6aa3934b0272)) (q (ReplayFast.packedGroup 6 0x8da45ec8bd00462fe43a28ebc97f303947bb8ebd257a247a075c0e502724be2072c64d095a3ec40728041090a5762072cbf90a1619343b480e52b0e03aca9540e59f620394285864d17f212b405f813916da036c2c4803d02d657642ea84470d363274905913d0df108de2fa92d128d903965fc850b0c9a1da425680110e5208dc26e80e51fd908de00887290e4e19348ff8bf90a161da42568139087254ac07280eb1f02479c2ea8237193b016c02b85b0846f482c89e846d2a961be438282370d052fe6011952a974726b45738a4e95db27ec7578a2e916f32745768a6314ae291452e8689116e286c5fc850106021f344fa8fa52b16188c72687630696394c4c84aed94ae297464e8a45116e286c5fc8501174626b443a80e115da0174723902513ea0f5c4c848758aea460c8ac887504592e8e5fc88b7143614046df8ba319ed36fe2ba915903d63c042428ee899ef22dc50d8aed17f1327645b8a1b26ba2822557c887155d2fe645b92bb149e286c67b8bf898cf0d041dc842f086e051c475817297f32fe49cb4c058e5a327408b429f8a720a7a5fcc745014e0c047328e79167a2c043af89c712e626444d68e071a5a13a4149956918ce21a42ec883f0c3a06dc70848b7897a39cc51c8dbf116e2fe495d93971cca271c5278745167a2c043b089ad05fe0d341498c052692291245bc8b71ce7282401b8a4e9bbf18f452748b98a1628220fbc0e30272039c6ef80371411038e07181f70efe377c59e8b888c2b509c19c81011a61038e0fb8e731bbe038c363861511723b944f3898300da2bec6db8353143a01748dd8e691d5e267c9d88a0d16de259245cc8b90f9607da30ac1f70f9a22e2259c05b00ae16ac25941f79bbe039c07186c70c2a07dc79d8ebe9f1f024417e4f4ba84e481a75fc0e70c2a07dc6ef874501c62c3c9cb461580da029c53141f78d8e038c6ef8e730e8a3afc7a58615152e1d7c6bf850502aa1d842d5805b19d248b424685e1039e2cf40fb88dd08ba41447f184468c2b3d2c7398ddf0e8a22e407380e30602295c77289c71a5a381c639861513221a243138eb9135a2c0429c88bf171b25cc2798b8c9e975a446ef4ebf8d8e377c6bd8ebe9ddf1414922843d022e05ec5e54ebf9172295449580e714c6038c6ef8e73060246ec51b87451432452c75f89ab1b6e1f5c4f94ebf938a1d041568ff52c463a944b84e739ce61b1c0718ddf1dde3d2c993806d0e8a0c043a88a970ebe35fc1e781550b56016c67488dd0c36178445f81b7039e3c6c7bd85151f1e3afc6514f8f92ba25644ab874105263f9c7f54ebf93323e3c4348ebe9f1f20fc37789b29ef726e44cf8b2312c93d2e7778ddf01c61b1c79dc7451afe1d84172861a9ddf039c5044e739bbe2cf46ef86c71af639ca75dc60702f63a2a73cc34d228539ce5ea80e701c61b1c1808a091b6e0d4c0054e11938e34b49f44ddf81ce293c3a180e30ebe550c07388b9149e04e436380e3145e1d0c3b0953312d201b451082ff1afe0f3c3a18b0115f62c3c4de8f952cee3f8245cc0e701c6294452e86c7117201b4512813914660d1c99384f30b1e2bec02e835318be27026e3cb891b6f0d0488648b98e8604e454b8f2711722c0445f90e9196b23742d548b98e8635fc1e78761027201b44d38c2b05ca186c5244611942a152ca8240e781c61e4c9db874501ce0d1c73c8cb514b6029c3088db71382371c059859509ce21a441f88b92bca47c477287c31d761d8458082ff1dde398c37789d9079e589245cc0e7276e377c51980371171377e6e380e7196a296c05386110b2a1e4c73c83471b6e270405984e710c62c649db874501c61f0c1b68b011d75371e9db874501c613a43af4db781ce4edc3c980e31cca4e5c01b8a02996b039c3c980e3196a57946db8eef24ea1e549568dc7066a3dec3b44dc78f261dfc7bb8dc718420f1c9f890109b8f270405483469b6f4edc3a280e3160249d265ac79301c64edc3a291f125592bd62f0809a81cf1b240738f4b14a9039e07387c11d75039e05386110d924edc3a2879301c61d845808e650ebe2cf41a68eef09d258bc57a95e5137e165465980e70a92019a57ac0e31cca26fc3c993b70e8a2c0477782930ebe13a43b0834d05fe2cf4053861123e23b947038f47079e1e1c07340e18a021d8c2ba934f03d603845764611944a1b2451140e381c64edc31d88b881c7371c36383011b7e04e43a18a971afe3c9c0718af50b564a5c5248a47137a32d498588bf13460a4c4ff86530c2232fc4c34cb595ea371c0538a2101c626f46df8139145e1b1c3a18a971afe0f3c2c68301009e268c65a886310d221ac41f86ef12d238c47238e1113ed32d60538a2124aa25a471889fe809f1d0c09c80a7009e0d14ad394a3104a2bcc984814098570d1c5128c2b14652bd631d862f0c7a038c6e386c71b7e35fc3a18f27152e04e431183010b562bd40054c93868e289451989a718572704abe92548017280c4be89fd001626cc615899895eb1d0c09c80a7117e2bd414f94a311b931ae4c18a31145a26e44cf868918571d0475c4b23860a0a4c8454a8fa4aa2a3c7f941419a3a00c40a04af580b61d0c09c88bf2cba32d446e8ded0f1a1e2c6db83410283090c06c40e38d8e36fc6e38d7f014e0fc41fd805d01c639247bb833b1c9627fc64f8ddf13f2) (q (ReplayFast.packedGroup 6 0x25245b388f10c1e2bc40c78907122a064c49c935d1251241e465864f06960a1c28485052bdd23c622b8949128a22e63e587b31143254409c89348c1f0bfc0238045005a00a40158c751d190ade04182b7031e3f5c30585db287914d618e8307063e245448e8911050e0fc48a8436d8ee20a541b694bf12910db658c82ad0a6a183c49a87cb20921f3c1b68911124a1b9683289288c1f011c022802d005200ac746860f027225443d989450f6e249458c86352aae30944884535897a2d9c28f80db27161edc3da87b3124a24d44a285350c6a0224aab89108c1f12f45b385570aa224d449884571292036c29a808301122444287860f161624e2307c50f16ce228448a890911f60bfc1818925123a394483a81d88a6b12f406d8047008a00b4014802b07320a5415982b705fe14d4488850f15f257840c988a1122914d625e80db0e8a0e6414a831b191a2ffc48a891d124a365c40c834e88af1ce415ec7711c1d063613f816f283e10d40188ae08187010401e858880f301b4527806d00f246ec504407980da06344e3845b01b60f1c31e874513be030c4b98079096e298c50d8b012aaa26b203cc06d08b6036c31e958b00f222e49cb40c380da116c06d863d1daa562a03cc06d031a271c22d8549017e193c53180791436036c15e83c72b1626b44ef80c30a1e3d847de40c380da26b405f8a63078e277c1cc80dd12e60c1422b407980da116c327818d018612d48b8856d0ac207c458b86cf0c1e10543a286a11d5a177c47894b3120e05e437287331d0214d4146807912650636036845b031a09f4b3780da831b030c036845b1bce0634036845b1032036a0c6c06d2cde116a061c06d01860634559cd4508b506360368ab3258a01b40c68ab314c62bdc772921a95ef01b492c418d80da2acc0c6862f268d2ace03685650ae23a9c59f8ab3031a3204316932095672acc2b88b3f1da61d66122878a818701b40618a4e831b01b49248edb08b5030e03689c7160a030c530875900da2c142b289c72262030e2ec806d08b619240c68a992402069c45b80c31fad06360368a3900da063422d85d90c925724531958b1e362bdc50d92d322e10636036818d08b52c16582862d1dca01b458292850c1f183c22d4b0580da29740368b0514c22cf422d4ee580da2a6414286b12bd61c725ecc4ad17b13b6e32492489da73a9c59f860a9d7f116c4c8831d14c13af64e3831113213a9e0368f490bf62acc35c92269d3739cc8c68f149ce7519c3c44e67ac2e04c40404dcb8e9a372c9c882f69ca71584088859f17e1393604a84dc9c23178c83f4ddd848a04c402141f5820207d26ecd61702261514a308aa499ef4be445ecbc708b60d0467b850b006e396c5b480db1fba22f4508805d18d2116c9b58f77068e13bc6234cf7978e33dc31d80db1bb20ee48f5965d21ad376667b863b1aea116a67bcbc719ee4aea689c71f078e072267bc3411fba2c02675c36d14650a961528346978f01ac5d1d2bb006e4dba5c6c74516010b164b689ef2986270204bc5db058a025c753860489fb129c21d8462898313f402d8dc281cf4be4035c06b08122f1c0358ba3171a191c22d8d770f0e0ea4033935b1bba399435c8b3f079e152409780e71c0e34b43ce967311860d3442c883b25425304260899b0dde25825fccaab14192f1e0358ba30c8e116c02e8bc717f2399470392a1188e1efc4dc8c9d93063d144b24c47931625b47a289c097f31024035c6471eea01aa5e3c6470a222f1caab806a978f399c2044ba3978e33ac2044b8d8c8e2e8c3938b0117192e8e32387df1a260f045d1960905920d0403584089747191c3ef81a31a260f04b048097276a2e36b4384089097176c76d86a327ea180c6e1843b00b613f483f445b9412212c323845b116e4d6c5fc845b90962e8c05f8a63109628247398a391322311c4fa8b8d1e0e41942748505138e543c4b98a1b078a0a4c0448ff51da6381c1cc845a988f02fc5318e730f9e28e2425c84b149d2e36326958a9097212c5c680bf1ce63ef25c6c84b1ce64e5a425ca090e8a38c43a28991148a2e344d68193141239cc51c8973063613cc62380bf2942298c50d884b20921c8406e829310aa0f1c4e38b9914560cd487d8b4a988f26445c689ad12e60c6c504863b0e8a29140c98e73116e2fe471f84b7161e311a5fcce7325752e365048a4f0e8a18ec5808a09149e18ec8748a4f1ce6282429c8b8d1472376474d4b8d93ea28e470387cf171a22fc531440988123ef2468c0a111a1247e0b395c0917b142c5b4872b0682365480283a31f7243849da8c5b23e605bc9de9007000a15849ac466d829a00222c2c66d044e2aa4a2942378c7603942568bac81d70394035863b02724a0a035c0e50a1604e445e84a700d600dc3af87270e6a1d1c0758e171e022e5c5d287890f1601742fa8a49123e346c2bd8777046e08ec9688aa911861b1c3e0879d0b2a2792035c0e500d6142c01b875f0b0a247a5cbd19d01b508de09c81f7046d161695e8f7680d722f4253850b01ca04e4035958927ee4be229bc38107f20fdc002406b804622f428580e50ebe562422f872b006e00c4253813900d6161429b903f088e2e5ca84406b806e01ac6df968717ad01ae25084a717f24d7403580db0d8216225fcc7270d7654249e0846d11e108de180930318d2) (ReplayFast.packedGroup 6 0x3a0c2ef87c512921d1475d861c9dcb1cec4a686011db625143e288b912913b6e2ef8ed38d9e19fa39dce830e764d6c49c473b9da6251439d89250fa61f5c3e088a112911cee76989450e7625243e887b917fd1cee74187450ec238fc13a84b7161e2c0417f834d125a24d4498891d12322444149873a9dab11e43414ed39d06075c756c5df0d9e1a7433f867d0e2a1c4c544825b08ea0a245938d549d4f1efc22d4e9d8f622542741ce8312923a4e31d89289d2308ec68d4e839d06251431b89289d0f25443d8894c9d071f4c3dc87d1124a2ffe4a88bff126939b6262892c9c8313d42768e409ca31ee44a24e41925a02844884c4d88b6313271ad2e30b3e1502707c2992165379e19f941e9bbf087c1c34dd1867a2e4a6e0c28100852d6e27f872916b531ce3018605087e06740d38dc10085116e22d8c731411348e74d8d229b5f1af4358940c9a8b36d40188cf989fe3f6a675ce9309c132a607680f10a1a009a651c16f283e115e25288950e362b74018907a857b0ab418e96a9060e26e44d88d2b27e501e603c8457257e0af222bc7710efe01e49a6807908ae0adc5258c038e92112448386eb29b92ffe3a486e1120d2c5e3738004960b40dc002485ba2fa1d9a426d4130dba216c83d477186ba0a5403c82b70ee2213403686d10dae4b842ae44cf8dbe1d9c38386dd000a18142678608956712b44ff4a6b944e1f244f249339c76174a426c8b71099241e3d487a707e61d9a45bc74b14d52136944886c90873e9c72c47098bb61b4433f47078e4e1eaa267c167297201b4384870721aa174c2ea84cf298d20b632290b0902f366452546758922370c30442b780da01e415b83c5944e1f1c50e42b790d61dc415b854d0b1e148215bc77100f219d451a4079856e2cd41cc877100f21e142da8687105901e61e2813900f20adc5b282ad1086213440b88f10a9a28cc1ad8b3d145d213615b8079078a04e46d7874310322d9c45b921f109a57741698af715e22424499854d130122de45b83c5027201e44218dd10f0222243b88c02916f0f1409c80790f021d0c15b8b6716ca0d7454b87a902aa16ac02d848d11ba42bc8b3920b0a9a188c5168e9d1305210e2a483c50e8604e440c82b7108620b445b8817237a2e7436888970f520f3c0aa932b041e4d042d584910d0a1cb42f1964709bd22de41683c50a921d0c09c8819056e210c5b38399052a062442688b7237a1b44aee87a9292647641e78af70b564cac74982b30922083c0418f4f0d0922de1e2813900f2206442682b716ce41f4478854d253a1d0c09c835d167a07ec4c18af7121120b61e287430272210c45b882d0dc24a72478ca1d0f962892416c82d0f4d22de3a18139173a1b443d483cf02aa4cac1078681092243ca1e2c81911e20f1422d8ddf2b15206603c82b711e22cd43b88399103222dc522845b1456286c2a887850d2e2974327958a916f206403c82b710862d9c59a8b190ee20e643bf82ad02721d0c8a587850d0e16d445b8907173a1b443d483cf02aa4cac1078681092210ac236847515c1241e83e869719d522de09c94b52aa6283c36888cb292625fc4da83031211206603c82b711e22cd458c877107321dfc1ae881902721d0c8a587850d0e16d445b94b52aa62e7436891d90f5216ac24684911f3244fa45bc8f1163201e440c877f0272452c654482d8f520f3c0aa932b0b56083c2488680903313a451581f18fb6286a03cc2b711e201b422d81f10c7a2c5c03c958b105a286c22d92ad0a1e2064aba482d80da116c58b87450c7a3a4203cc8f100da116c0f8863d0e8a01e45b38399052a12d41e2882c83e323c40f843c591e22d9c3bf8501257614244b985011472241c22d42b791e22d9c5ff8ab300da116c15b80db0a02142451c8973078a22dc483d66d15e21f3c0c7890713e90f1603680db0a1225cc22d864907321a942ed8fd70c06383c0c789c7060a31da15bcab300da23c45ff82b708b62d9c1cc877f052a1d141e2850114721f3c59e89f4878b116c50d83c50a1e365cac142b791e22acc036845b00f22ffc5b38b350ee20e643bf829506ba1e1434382b701b6286c78d8b3d2b050ade324806d0a02141425a82b719f23ef426f8287087e43fa559cbff11e22cd43b883991566351409c8743160a287465187850f9e1a1c3e589e51b2e28949068a2099472c141cc877111e22ffc6a281390ea21dfc651914a9b4733a47414b0587321dc44788bff1a8a04e43bf8b05229615347204b0596ce2cd43b883990f0a1a1c6d18b05181a18bc30282ff1f552c163b88ab3052a2c126d1c77115660a542ec8b049a8b2cd458c877f08b628ac3248d451b461e149568fbd0d0e0a1c74395dc9a8b1404287915b14352ace4788ab31a8a1bec6f388169c1f13240fa4de78df604e419a8c0d253936463d4905d0dce02426a2cd451e0e0cd46068a489a8b04e43a38b67055a0d7499c86410ec238ac17f8d451cda3cba6a2cb6715e2063c59a877107321dfc3e78e350f0a1a1c7cf4bff97fe396c6a288f12b1535163208816991b10cc145906900b6015c8da4bff852a2c2c3b88b05a52e21b257cc34b1b212bde15693b112ee0c144aa4933831e064c4838982905b1d9426d82ff105923c614a87710e7a21b21b6c45712920db4492860f8f6e254409c87cf12690db61b6892d08ae))))) (q (q (q (ReplayFast.packedGroup 6 0x5c4069872f005600b40238029008a078c4a0849d1222189c364894503ee2ffc317806300be01840328b0b04e6399427486ff123a224c05988088c4f189c364c1e5017e2e344a646278c46075c24e802301a61cac39789450c4e24a449c875d178e399481a9102893b58f449442738d0e1a243458939129a18bc93141e5ac12034a0b8c0d303ca246414c891d02e20c3c488417181a605c44a482ff09390796069817112920bfc395802b005a011c014804503c625043b08c0d18ea57844a281f70d122b5a0b8c31d0622246414c891c81a700ac0168047005201140f1894103ae018c0328171031e09ccaf080d3129218a40f289450d122a6c4428b650fc6224476486ff06220c8c19386c90fa22474492891112a22ebc49a41e5805600b40228047005209ccaf080d3129218a40b8818f03ca246418e887f1ee107960f2894d005600b40228047005209ccaf080d3129218a40b8818f062a24941dc88211d92207c4118b65115617ac372868709e21e3c49a96a30aea467a410c315124a2f241dc82ff064e2edc48880a1013a5a8c86b41e5805600b40228047005209ccaf080d3129218a40b8818f03c62504031805f187a22143f18ec903ca0bfc1888323036e2474492874d05ea0fc474e4737922e2532069c1e3005600b40228047005209ccaf08171031e075c02f80610e6e20843138945125208dc49a8b51100e2db475791bb09d2244449680d3011221425a8cb19017e253475791bb122224b4824885190a22462410c02b005a011c01480451282018c0328ec9103e20845b28893187a253405f894503ee1a2437f47379d260bfc39b473b929a02fc4a2427384e624a236dcb9f128a1ef43dd87b1124a24d44a685750d5a4872139c1710bb2075c769827312921b6c3a4873b12a11b6e0eb81711da609cc2ec86310c3a376cac686db02f61b5c4a894fd12923b943de8e6d124a25340b383ef16a233fe67f81ac9dcb1eec49a4273846e02fc6bd893504e62532769c6310bb2075c4a28e4112921d146bd861d04d63bbca7e8bc71cca04e449287d7126939064a28b9f8f8a1f4c3e88b9f12991cee3d8912d129909ce36b87b512a105c6015802d008e00a402281e3128209cc48c8171129239044a68e830e7624e230cc02b005a011c014804503c62504741861912713a0e18e81930c523cc45b88ec88e7705c44a48e410e7539b63d8917512a13906139891902e225245e0cbc1128a37fe18e802b005a011c01480451e5a57840c986291d9221fe43f881e97830c74015802d008e00a402281e3128218ac5e08bff808e01140168029005657847b88b711efd2f063e987d1173f24945ef893482e300ac0168047005201140f18941173e253405f894502e21a1c34489390bb23d7a0b8c1e3173e253405f81f7128a09cc48c8ad702e224d401b892882e32e7c4a680bf128a078c05389310e8a1f5c492858f02e12b5e015802d008e00a402281e31282018c03286230c5e1bfc56b95e082e3017c03087610ebe2c3c17f834d09d224740b88910973f09cc5c6c919122f183c48b892495af3f3c7bf491783ae22e44a28917126a1ed44a8938b0dae483c1a98921123a31d403c834d10c649544884917846e24a2139c273129221444a288b9129a23f449288a18f821f5c45048fd87724462428c745017e18d40ff8b01129a24d43e78924893b23f4494427384e612744a6473b929a18662ec87b10f8a25444a2852b8e921b5c88e42738a56020c139805f00c2186418a892507720b2419f891101a6201c5af8b19115a1b9449c8e6d01460efc8cd46e58c5230d230cc2ff06460b241dc89248bd318a42f4452b862a249424e90631299127618a89250f621f143e38951128a24d41b6cfa70e92563448343158f920db44a642739c8209cc18a894d059e0ee4492836d8faa1f4c49a8be112890c563d887c50f921f1c4a88945124a24d436b890684e71d2416684f512220cfc6ff41e39d061cec0f1894d04e624945c487c90f9e25240ff893484e72e344a487c70f622ffa0f1c27303c61cec3a28749243509ce7418b9f03c6251439d894d0dc21ecc4a841e38c32078c750893883c71b9413989190e76253476986cf0e76253474185df03ae2f0424e81b70306073c0f1836d124a0e7418a436d8e7625347418bc1036e078c40f836d12420a842ef920f07ca48844a887b1129214ac19a8b4b082f36140a54315904621440318061062a105c3db83cf1b062542372c27304761cec4a68e831da62f0448b836f0dca36644a846e59d061cec4a686cf0f6a1edc49a89252bf64652139c6cf12321cec4a68e830bbe011c022802d005200ac76d95e10dca09cc56b81e3036e2f04769c7450e923a744a44ad78716018c030881f10460db4428892117162aa41e783a7124a0c5420b46e59d06580a139c02b005a011402380291d063b6caf086cf12321cec4a685df04e606dc0f1881f10d60db4490838715ae03e433f889728ae042c3a489310e3e25442ca852883c7064c031805f03c60c5418e831b124a2524372891084e73a0c139461992323a0c0eb8047008a00b4014802b1da657840d8817b0c3209cc4a246198e76253474185df00c6019434b86270f8a25243a286190d8e1bfc7ac88929db71a6c76d4ed383ae23bc2ef8ee5128a1a6c7694ee583ae23bc772873b129a) (ReplayFast.packedGroup 6 0x1cea025c0d3122a011c022802d005200ac02581d52bc2017c3118625125224f44a28061126a21fc3ea8951124a1b5c3a48ced1b320a1c7938add00d10186015802d008a011c01481d52bc2017c31289451252034c48a8061129a06c449289311d3906c603081b080c71d2425d4061805600b4022804700520754af0805f0c4a2514839802b005a0114023802903aa578402f8625128a034c48a8929001a249449e849d214a1ef44a8405f809614d44a287b90f8a1f4c3e88951129a249449a805f07d61cdc3d58f350f51017e36d8063125214d44a287d1126a1f4c49287c5129a1ee44a8804b01a624544908ad700be24441a4816f00c210c48d184a100d1017e24e891d12420a5c29a89450f72018c49689510f8a253403687d1126a1f4c49283150e7213ec02f8c351232229c98c855c80c301b4b50857b2c4d017e031892d062a017c03084fb01122d8461a4ad78a6a25143dc938b0efa127448e82970db6018c49689290fa224d43e989250f8a253481684a70af22464b508911128313ec04491848db7018c49689290a6a25143e889350fa624943e2894d093a247418a838b164e0ee4253857912325a8448884fb21da2a9c61a4063925214d44a287b912a21f144a687d1126a1f4c492802b005a0114023802903aa578402581eb164e2d6c483826b00c514d629a89250f7a1f544a889351252034c48a8047008a00b4014802b0ca212b4680876719da3a3229ac1d50096034c48a82870a6a25449c5806d0db624d43e38ad7129a24b42dc86c90a9624644948c270ca224446288c008db7034c48a8b0d0a6b21fc49441d59c82075406989150a6a2c3429a8941125a034c48a8645050e2dfc36d49418a6a034c48a8645097a07541438b7f12821ec443f894d0d5a2c9c889494181a624540ea82870a6a19140258951127a070c36b8fa712821c6a0eac53501a62454322804b093a24943de87c912a2253435690732d765a0c85281a103a92c364a88931125114d649a80d3122a19143ea87c7124a253429a82870d5a1c04582cb270f15012e025892895af1f543e38925166e253254dc6eb2465254e2f08e4c9283129400249398ae63e82449c72d0c3920261df84df087e3ba489146ffad824522032d6392489012e0698915127a18fc404887f0096254449a923500ca251425686d71a02420a032c7d3124a40d4582406392a2241c3639037093a247439c8063008e0114016802900ca00ac3b3800520321b9c490894111b60a5c34486ff0ffa224a498c651095a34043b3887b1b6a0a1c36e800502ce435401885d2809721fc9c5831501a624543ea87d10f8e24944a2894d0d922cdc426804b123112ee8c48d050dba12ea48bd6391dfd22ae37484de909b0a1c4264073835201ca404c047008a00b4014802b10123a32448c021069205bcadd90bd02a605445d0828119a921fe06989150f761ef43d887b9126a24944a68945001b36d400688518d662c9a404c49d123a202449082970e72034c48a874912a21ddc1ed87bb0f7a1ec43dc8935124a25344a28bc91262165449490e50d8e21ea426c34916191e7e3cf93111099208e1d4872b00ce2086988878a9013011c022802d005200ac40487bb0f621ee449a894d20e6251240fc107008520264a887491d191f8e394850323ce027c8f6475d86923e5a39bc72b0752385c988878c893b1cdc24e89250f7a1f4c4a8847112891cde49a849d0faa2492025c04b122114d63e887c7128a220c4a6449d820200ac0168045008e00a4069891506621274015802d008a011c0148e8d07e2254406989151ca20cc46d0449d9a623a320d2c49d03490c5629a8925062a1f5449a4535862a24d429a87d1128914d629a8919063e2444183891d01a6245414382ff008e01140168029005624a40108bd11d191b261dc8b63165914d60698915050e0bfc29a89110626247449e81c51b0218e45f4917900490c5618a891d060e0c4c1868919122214d44924627895645f41fa8767000a174c24392d88a6b034c48a80b912510c5618a8911063e0c9448c89250a6a251406989150c4e07140b887b912a1189e0238045005a00a40158e8c8a6b034c48a8047008a00b4014802b0a6a3a3436c8d808c3319145bf453581a6245443d8928862b0bfc18a8919063224940b780d3122a189c4a282871a56507c29a92cd12a212943d8894d164e1acc88596af0ba50c5618a892502de18644a286278f725a9c4a84619862a24940698915165a5acc1dc8e86893b329c0cd8116834b028465381a523cd09ce8858fda83cb0a848c341e385320ee497541718e960a644a940d3808a011c0158029005a034c746404b80be0184496854b09f2012a069c1e51232034c4a48171017e1cda0b8c0d3129205c449288a11289034e0b8892501a61f4c4a240d383ca24640b8892501a62f040d840d382e2249406981b18f922532069c1e503ae034c0bf81b10c5a1cbc74586012d8106c60f2891901a600ac0168047005201140f1894103ae06c20b8c1e51232034c015802d008e00a402281e31282075c139894902e2251424e81b1abc23a0c4a68dff02fe06c224ec171128a09cc4a480d30e561cbc0eb862d093a05fc0809134893b079448c8bc10c3225320b8c1e5123209cc4a48171005600b40238029008a078c4a0862b173e2ffa139c1e51232)) (q (ReplayFast.packedGroup 6 0x180484e41098e8a036c3938fd703462e5c2fd9261021258d25cbc7290e4e38943014b8d80e241ba127c7450e521c9c83f867f161a1b5471a81a1049d2e16226906501c92c362b080da90ff0e8c8f94181830205f443f490d921a27f243fced51c21188649784791c21100e38c8ae10511092e586824b080618845f091308c43100c0c0817b10fe1884201824b17c22c345b1cf83149521fe3a48b0d14961d24125840317c23e0a201c403161a092c0c0819f0346066c14e934d157a346c82b806d0f12219435f8481090a1ccc3a4865714962d8c22c850d10fd2d8e4f08b518fa6292243fd3cf0a31100e586824b033e05ec0d1819b053a38ec43f8b51157a07ac46683af1dd20f0416082c70902121427084030e52137a201c4ff0cbe4f4428184e91ff2100c2e98da72ce21634525907125c9100e17c840305e92d4643f8be10495233e17c91cd05e921fe125819f1c762c340c081a302fa44c49a6806d119e13fc6e484ad0bae1d9c2d185a10dbe21fcb3187a915c21b0c7f784392ac63f3406f84e0919f2c349a69131030205ec4678b508c431b5c3104b51961a3e0c50245c18e961b4464285c124612c360d1824b161a04e40cd819f16a24be45b0c0e513fd2d4609c845b017e37f49db8d292be622fc6fe88db00ba02fc09c845b0a1653ac6e79615052e58b42c690e4961b092c09c845b03fe00dcaf9494d8b2a3d12125c18102f62534204874304964c9c5a88b0d2a7d092e4a680bf2a76253420480bf04962d6e31d8d5e84971d0c1254b5188121d0c9938a4d161b18d45d54ad7829e59e2201c403018129964dc89b10fae1f3c4e080bf138925360c0817b114622cc4a288cf8dae233a4a2ca2f27d6292a36dc3af1fb2435a307d3f913b516e634284912cc5157603694a285d318fc2ef82e88a7b183c8a24273ac120b3210cd1d5008503c61dc967312a20052063c5b904e602e419f80c700da086407883b90a7a2d4486b878b02d225420e9c06d067e0e8c14d8b3107d6074c6c2816300120b3604982ca84b7096caaf40f1818e01b413985b9067e1ce44a280f102de2b5c0e986db14ca53a20e9c3a31d6103c658c821900da02e419f875122964a2c2ae894d2b5618a49d5960901e2020cada82cd120605ec5d840f18ea2299c07887c703a525363a88b0c8abb15744c7494584e616e4063821901720cfc3a888a7129a2514586d28b0c8624849d54945867e02e413980c70b720864453894d15ae2c3461a862329ca427c2ec8944929b253456b89cd161b52343e28f68939b1d4461a8dbb13161b9451f494d8ea2299cad58c350dca45ec2aec7c71305086603680b9067e1ce43a88507014249ecb0482cd16062edc0c791d108721374270872d022e15cc018847923ca05ec9fa8cd7251656aca488bb1052e45fc2ae8c37114e21f461a85eb26364c5a063c0c704322c345e4828e8433031c3a88219129a273496280b916a34bc48aa90d6961b1d4496249cd8ea24a9a4a6c33f0ea20284b04927684330a3c063c53d0ea2031c90d40f1980e2862063c53d0432129c286816f24d2116419f853d0432129cb50857302de14342ea854904e602e431186370c862d4404180f102a6031c78642198a1a4744581821902de02e419f8b0d095a3f6c4a68589214602744e64b0d8ea2486a10cc50d02de1d4410c8b0d2776474464b921a96a3301c50849cd85360b4407890e124e60e1a10cc33f0ea2166c2cf8005139a086498c93de939b14340b784ad031a3f6a2dcc33f0b722732581d60925a927364e28b0328f916e605c83b90a7a26e43e896b1138114f61dc80b9067e05bc4e642738a7a0c4413989b916a216e44db806d16b516e629e831104e626e42dc87d1138116e628f960925aa14f41888273067e51f45db85b9013a40b40214b5b8f76271a5a8c53d06220ee4139947c961b129c2b185ce84e714f418896090a1a09cc4e2833f16052b5e0b78ad6960705bc3d887c5138e270456bc85b277527365f0878b12a310dc1219672929b14340b78fdb222206342188767199205542d8453d81722ee2139c16f01720cfc139853c92930a5c62749458e9244d249ec16f262924d6256887b2b1a059c6a2892d9d521752100d60904010146b238051026d24a61d781ea924b1d344e649218bb25824ad495a520792476b598bae92330cf4039833d0c8a06a4143820d213e47441db86af15d2182c926843b0126009248ac0db0a022e5a488c0db0ac23e0428084ad2b0e04ac5d68fcc917358240d248a18bba393243fc72909fe38ec5ad84db0bae010c04f911e8fdf18dc5e9825f1b311cee1f9872924711b6e861860f9b4a1df451445359c36267a24ec22702190c5602b80590a6e2c0a0bbc0bf149605dc05f8a0482ef1b3c0bb41d5986e2e120d8c651216105de31b869d21623ab2069ca25017e289a03dc16321fa363a030c7b30549017e0108c22809701ec0bb404793ce5774519404582721dfc80c87ab0f4e2e24016c3ff0dba43ca00fc0291ea6007a015c7ef005300ac014802d008a011c746804b1292034c48a87450c7a3284030805f129a183c45c8925128a365c7c2405f80be012c4a480d3122a02fc59e89450f822492030c05f0f26034c48a804b129218f43a28b3b0811017e4a8804b129204e449a80d3122a017c59e892480bf012c4a488a10f9e) (q (ReplayFast.packedGroup 6 0x38c6cb8e5d1cce02fc4fc935d00d5399eb348a289cbb00dc4fc4e57827202fc1f88d8e9ca3289c0698a1d1d323a9a324cde30c9139061f5827091930a6c4644c0380b6015c2d547a58f161e345259035180628d43a38e511c822cfc35c857f025e285c72989c31cae1e9481c8c8d1a2a0d244d48eed12dd395e3a4806d249621949214e5387e240e41988c8c9c83292c7288c030e923904529878d0f16121c0368d250d7e435c1218ea92cf21ea41f589db0e92300c72896790f520fc4944806d144e1d1c3bc85491c463b144b78d2727cd388e3bc8e23135139463a48ad529ba1eaa720ca4b1c6f169c84683eb29ba38d62488e6a851f4c8414792b89c4b2514a9980bf1491386e09983c10595382e0b290fd01dd09e63a486ed04f137fe2ec93229ba332ac26f4dcf8a4621ac4314dbf86964efa6ddc9630b1e2592633c9fb0f9e2782467c14505ed07f605f832f03c6319c0fe8e5c85470a8c4674c31952e30c4246920a9b4b038c14d82271fd1363e071967c9b0327e42c789fa9a47038c7238d229aeb045c26f4d6f9e16045a6a2c0411f69348e633882504863472680c29d0bc21cca653c299202531ce04d84da91a3028446891e5022d314666d91e9022d308e4b2895d180b1f5c1a34bffa5f204e49934be996861cca5e9c0e30b5600149ce81c69793269c9fd8c2a9783138426e8d1d298a045a5dcc0a10686141c010945522de03ca5dbc57d0d6610e49e24bad96fa1e3c68e828501b12eae3a68c0494fb1ca453e811684a7090c1294b9f8dae35e25cbc401233118263048f4d0c152e36051935e96c31cb48d38116961b176c9fa8608858f0b1c3044adb8c860f7a541c7890f1615f459349118a0e1382480c5e30d051fce0fb87f291fb17740494035ac7200d2471c19b1ba1227e27a89688fe34284a28418b94a6269418389be810b394c088806d055202145f892ef0ad658fc7ea4085810a0aa425a815502a62b6c3f88f24810b0aa40888059096a38dc0aa838917ca062c44f80850e65227e25a82a900b238dc0aa8adb1ca601b4459806725891fce8928a528fe304441c18fd508d208bc73380428fdb0fc43d64747946a4adc2c7806d144d04ae095809f06ae59ca3a2ce0b131a53844e1474383463eea39bc3eb104517163e789e4869f4d745e340e381c61d14526834f0e86116c3a292dc81c73cfc071829700ba22fc2e240e38e86021422d874501c61dd451040e381c61d0c1a7840881c702fc1a787ed0e6e038c71f874308b61d1c3a287351026219c9638f771cc1192673d86491d9d1fb679f874308b60f3c1ed882300b91cde3a18085069e381c22d873521c917fe2be8d1d164e1ae43c5434f810a1d0c22d87450e6a17fc3f680bf04ea0c040fb834f0fe21fb42ff8f3f0e86116c1e783db0e6e01721a7c7ed017e0d3c2ff87f321261d0c45e85c48fe71d142ff87ed04ea0c0405f834f1e7e1cd439587f30a92346c1dd878b048e090c47e89a30526204c5928a1110ea30944af4875869a05bca1489508fe71d142ff87ed04ea02fc0fb8301010a3cfc3a1845b0e8e1cd4033882500ba3e541ed87f198d243923f6c7ed0e8602142ff834f1e7e1d144d18a2108b628443a78cb312d20d344ff824d26dd1fb63a1834f0bfe3cf43adc3412126093467b45ff9e7a0d3c3a28a1113d617fc4b48b850e86116c3a28a110bfe25a43e08f768bff02143a2874308b631a479f84ef201656142e2805d117e56421a7c7450e8e1d0c22d834f0eb61fb42ff89ea8fdb1d143a1845b069e1d6c4f58501069e232c01187452a5627fa3adc0bf2b210d3e3a1875b069e4be23ecc7291c763c24021434f869e140439495111b7e15d43c4878d225e21d23adc74323061d149b7434f8e8a407c4ff409993161ecc4c740858e8a036c1a780850132348c8fa438f931e1ed44c1434f8e8a1d0c22d92dd0e8a036c0428d23149902163a280a7149a1d0c3a28085161a042696e845a810b029c3a28743021202147de92f9069e2d82014c029071d0f7601483dc874300a41d040b7805202da017c029005d1d5e0148d6e8c9f00a472b464180522a0a024c0290091187e01487f28bf700a43f8434580521f62127c0290fd902163a280db0e52093c26b84db24c20d14042876906820d3479143458e8a036c394824f09ae136ca1e92610212029c3a1845b0e8e1aec47182471b2a3c8c52685ff25b9093e3a280db014e14043a181259aea116a084c0a70e8a036c3a187470e521c9c80f81252576102432091a5049e1d6c08484df24c210fc6a583450d7a2ba4021823f21fd0d16093810b020a361421b825f081d0426127875b014e1d0c09292bb0c821d1406d8409234a1c9c26986032bce181c35786bd0212377430f812b26f63ff4b478430849f029c3a18125257619043a280db0812469439484d709b61da493083411e450496053874501b61d0c7c095010a0242dc93094e7049e049435e92f8849f049439491ed034201c204cc74501b654043938345013242dc21f8e6f18e647e4477824e868b1d1406d85010bf61134327910f12220d1448045fb8bf62e1479e45fb8e8a036ca808b0d0e52140439380232a5624047ae9633283a1b546d9447b913e279a084c74501b645c439481090bf61514930847b213517ee3a280db22e21ca447187570eb6427c5c6872b087e) (ReplayFast.packedGroup 6 0x123c5b2868118b111461ba87511a4e29bc01084e90ca2157cabb85ae86eb1d446938a6f004213a4533819f06ea1354278845f047f18fc517419f813e04bc6a0418189e21d446938a6714de13a40c0898300420d0c05c823f177106063a88a671a4e02842748a6f2c1213c40eb84511f96404c3d0819f11a2240c1c5818f096a28b450e86291f8e1a9c2708549006235bc0c093170d1a28c454087848d4f1d445338a6f1a4e075c22884e91f96234405087a12c12404c481843923a2092a24dc75121b9114627887511a4e29bc06389e714ce1f2498b91a91145104e0108343047f3c3c738419f89d242e47e588d12c12028480787a11206137409a819f0872010a105c0bd0d4d06f601083370826010c10481bd26d23732104c209047e082a209c4390936118a1afc6370dae1fbc90541b3ac1648c2069c1ff027228740698a250366374a18bce490cb238aa0d9c1ff062e28a40698139143a06cc22880e306a626741af8e3f1be6062450585490b1a104c0188b2715be302c6c889b713f23fd47188962882707fc1af81890b1a0c5c5148df30a9238fc50584510366034c1a9899d027228743c590d70d5604bc7298951136e0d34b26435f836626042288a1f03fe034c18b8a2906a626740c981391676017451280e30602288c0fb8f7f10fa22144438a9d106a2b8c2098e4712c60c6c63b838b06be1e2c3c68141066a1bbc4db441383fe0c5c51480d3027211445058413071617163c58d2521ad104e2288a1f01a628940d981ff062e28a41a9899d1302288c7bf8885106a04e459d805d052a064c07182b12bc60bfc18189630ec226dc72b950d1da10d4e09c8af31a46312c2ae431781a607fc09c88f0849b04e40718b3120322b5c57d40d383fe04e450e80bf14521714126899d017e28a40ff86fb01c6104443a896301a6288c9d98bfb0da201743d48771079e55ca069c24d133a06cc4c0887512c60c6c2288a1f032602fc51481ff01a64e34442883515e201749078a20849b288405f8a2903fe04e450e8635062d034e0ff8139143a06cc22887510c4647140698a29049a267418bcdb70b89093622881b3238a28940ff8981143e27e451086d72a46258ca8b82ff237a04e43a880d32296282c5148a1d0326104c58f920f06a6339a0ffc1ff144a232c72e8a1c83ff232c50e845b01c61bec3e08c2113ca07fc18b8b6883ff232c50e824d207e288c3ad81ff00ba38240d9898108a2287c4ce8295197d1d6e39e845a849b1d6c51488cb143a09343f28a251f9227e243ad06513f11f963d9845a8eb709341c581ff00ba232c50e81b31302114450f80e30ea2034c1dc8275133a288c0c98f7f110a20d463b82ff06361d8c2878962849b093422d89e50ea21f04069424d93ca116c3db8a2883ff21d451481ff13ca232c50e87cd1cd907fe43a8c2103fe46544658a1d0eb61f94212824d13f11f9634f87e5144107fe6ca81ff0eb61b3c5104d958eb607fc0718efb1441247e38c84a50956247c0024d7380820a1410f8e1125f51f9631a86cf0e29105e071841683ff21d451480e3144a1f344f281ff082f0cd45a583e5082e48820ffc1b30eb628842ef80e303fe0f3c1b989f90c7644d20ffc875145207fc4ce81b31302114450f8a250d2e47144db88cb143a1f344f28a210fca258caab816f069a18ec218802707d2565a3f2c1930dde434c41c41ff88a206cc4658a1d1ae6279443a8a290fca232c50e81ff144135ce14d80e306820e8c6ca93951c9e35ca3adc875119628740718e51133a39bc4f28e4f0eb627e2737ce51133a232c50e845b144207fc3e08a249ca3288c4658a1d1ca239b65128e5d836627e411b8a209ca3114450f845b03662604621cf7f10fa221c62148759196287422d81b31302114450f80e30ea2034c05f88bf01c2385c447899d1416288c0c98f7f110a20d43e089e500ce0ea43c38d1b07ca090c4db88752bbe258a704c45b06021c7c4478e089197116c3a888cb0f7e034a625c0bf06820ee40789057025e435a59dc7511ca1232e51487c38f6a116a226c0e30ec106ce0d9845b1896287422687c313c906ce0d980e313f23a944b18c4b143a288431e844d13ca2cec50586151942232a173d4fb05cd312e72e8a209197267462589b6889b0d2c6798a20862f142c4fc41b396760c5c8a581391842288431e8b3b062e452c09c845b1452282c22894cf089a26744b188cb0a1600940d985cb136e2a7c4f248cb96760c5c8a5813908b628a44658e6e9677038c59d431781c60c5c5058b3ba11227e218bc31712c635c44fc4317862e26740718d5d13f10c5e2778316882727943db8e6d08b50c5e4fc80e30ca62cec4f28c2510aa217c54e880d106a0c5c69989b6862f0c5c0448c8f0dde104c8764e6791de3e6a228ca211cce116c22889e50f86397450e4e6f8f6e2792733c45113ca399c05f8a291cdb04e43e78a1c9ccf289409c8a1d08a2374a64cc3fb1afe1254a1d91d702a6053c64c4aef8bb6038c3178aee88a311444fc4d9181c6314c09c83f11b212d0e3178e651b6e2c2c2ec80e31b2e40d449d8e77039e2d0c75d84c9259511467338139143a038c6cb935d1d6e191c50589631b6e39944ce89b715ee39b4776858d14422b540e383f508a139b61498a0b027228740718a29229621747fa83990b1a406402e4e679442)))) (q (q (ReplayFast.packedGroup 6 0x38c07380e50a1646ca072ca4d01ce2b9c4d5935d143203944e2815d146e4b3c299844d09e241944b885a505863fd2278c15d29991136073815d01c65774a6640e782ba2e8a072d35d089a0ce40ae8a4d09e2039c0728fbc889b191c22644f1866a3c1c86688ff178d0d3e0718b5d15f20d3a007c0e3001d13669d190a689ab038c2888c148933098cae5415d81c63b8c0ae898f194226ac5039089143204e451b806d229635c44b88e8f10be203427c80890ec234cc17f834b28f105765268ee30932271487481d7140e04e403691bb22961feca528b1910ee399409c806d140e24ac8dd85332296057451b449983ae281c5268eaf140e04e4036892b237614cc50c914b1dc628dc069897124aa3fd45cd89ab10f236dc0aecbff02ba12641af44cd899a36440c444cd87e204e46c7449b82721b5c8f18c031861123e7c68430856f25b451989c1134e495415b886288a3015c1ff85be853b0a7442b439f8d5e4aca1cec0e31a050e3e413864086eb3ebc5194355824e052a15ac63d0c290a0e0c38112805b038c016425d945e08fe2c9858f08b601b4069402d8f5600b43d342399dbe381a10ec58d043a08e4a9f877f1f7a478c5c44239843a038c2088239251e116c3da80470efe087411c8e072576116c3da823f01c62c049798a2f0f320e3c12e91bb20ca0f1c974896500ba50fc18d84d910ba2ccc732904084bb087411c8cdf08b508fe10e823908b61ed43bf8ef3257508e610e806d01a6163c4fd821d00da034c2c7858d047208fc59e89832412038c022805d0efe46ec31d963d04524a846db8e651b76267c9d88b6e847f087403680d30b1e28ba11cc21d00da034c2c78a2f0b1a0fcc12e421d8efe16343a39147258a33b49d541fb87ea33520f3c9ef061a270206bc09f01ad06061dc80530f21037e2ba81310492010c8a084810b9a052424284d7022e037c90288251955037e098804301be558a047c4f512e501964f087bd14110076274875114de299c69384f100ca28b421e801d011e2f02079cbc1099a1e22047c09f167e3c4c517401d8ea20074945406589e2007403281d703021d445338d2716aa023c0c992410bdd023e2f38a3303ae490439c875110fa4a2c91b828f1c7e01b450e8fc7186e31ac148943f07ca5ab200ec0650ea206045aa84f11a4e29bc2768a6709d203cc047821d262e07ec7e1801d0d7a225c51681e7146100767e180310d0e152439c809f0252007428e89d0803b075c1548239003a28b211cc43d0c861374396860711de0e1a0fdc75114ce03cc047821d03022d542788293287e07ec4dc421d8afe2df2047c0f30ea206045aa84f114ce023c149943f137207ec2be8b37047d07ee3a882831a4d04662be8d1d0ad6464408c92aa83ab10f4936872d1141023e07980650ea206045aa84f114de299c2748239011e28c40ea93171f86079c516843d176a49b20f3c7391d8d075618e87390ea215ac50e8fc703aa1374396926d166e28b40c98c3710560ac41c5807a83ab1ce40ea408f81e601943a8818116aa13c46938a6714de13a439c808f0ad6087450e81171f8e39340eac43d145a0486314819303a9023e032875103022d542788d2709da299c53784e9262e07ec08b801d145a10f4450952e803b1bec064862903263dac0c98629063a0ad41588121073e0e74047880110521fac30f801d0d32079c5b885ea83f7178c0eb875103f508e6079875103022d54032831d03ae13c46938a6714de020c04f8095047228b40c982b5106220ac566837508a20d5210ec57d1a3a15ac10e8e1088a30194314875103022d542788a670e724e3498b856b143a3f1c61b437589e22a32079c75103022d542788d2701e60a4ca1f89b920b20a0e86e92c506660fc45de874b1696497c3d440f380ca1d440c08b5509e229bc5338d2701e6027c04a8239145a064c3a98083063a0ad44188acd05050d5651881fb83f628ba141c0650ea2060465e8b54847317745a041fb8c6e1b3c75690dd258a3eb4036920f0e922ec4b3181fb18a6572a079c0650ea206045aa84f114ce29bc27484e10872075c69380f305220a4ca1f89b90472437411fd19100f508e61998b37232a0f949628b731b3201b43a58cb71b0a052c6b490a681e701943a8818116aa0c742788a6714de13a4270843d145a064c31485ef110a20d443e873905620e2c03d8b37262e3f0c61b407b97de4372032c23909d21d4453384f113060194693807b14de03cc21c8043013e067c06b923709b6045cafb8a2e847313c42748a6f0ea2299c693898301e610e403d8043013e035c459419f8e5a136a079c4f114de1d4453389831a4e03cc7db4199890236aa06bc34901ad01ee278898300f64c5c2748a6f0ea2349c0798a2f25160084abb85af1f6503ce11f898280f71d44032807b07761e3203dc8a30d6a1e22032c751030213c46938a6714de1ce403282ff06920cdc4dc807b0082126c2b58a1d1f8e228c5f78283048a46441aa89d128e206dc678407b8ea213c469380650692279c5338d1d0f924c5a032c7511a4e29bc01084f114ce13a40cf8065008610e423f823f08c501961ba84e914de1d445338d2703022d542788451145e28cc14080210e7218fc0328bd1261e3004104845f145a26e411c8199048e06dc26a8293060e01ec0798005015e0b6c23088390916) (ReplayFast.packedGroup 6 0x36dc1bf829b005a171c6ac90a1075612a444e95d886ff133413485a5043a19346db84bd2a464a841bf81bb00ba17945ce86d101c6237460d90f28bcb1f3c4d8895d18be27b22e3c0e31a0a00b432690f32cf2128c90545a588de27fa181c30312f513360dd87cb0b4a13347bb846f13fe41944f545a58f9e06ea266c46f1346133425e92a106fe11bc10e826900da034c0dd95af247513364b4846f86fe06ec2ab84cd043a187c2e385a50c3e18542f784cd097a4a8410e837f04d201b4069876f0efe595423785e52a2e483c17f805d1f2a4ddc9cf868d12b2259c4ab87411df91a365b78c5f1325169630f84cd097a08741bf81bb0efe18d42d2461f899a09a425e861f1b6e44a431d85148c3f187c31a8b5a8c3f17bc26684bd254208741bf826900da034c3b7834f0dae345c28a8a652a0e0d7c90a8f9d00b91856134862f0c2a36dc3bf8ae7171118562ec821d099a0dfc13481bb097a038c3bf861515261f2c2f286d71bb518562f784cd097a08741bf826903761dfc1a895170b4917be134863d0efe17bca678dc68bdf133410e837f0376155c59e85c78f9e595a2d2c7cb0bc9164e1a6910c8a672f540054511869a10d4218824120d1133678d8eaf04d2133431a8c75069a126a266c4cd037511be3e581ba86ff09a41bf846f067606eca8b84cc89e30cecb3c8e2b0c2648aa266c7cb1eed11be1bf8269037612f423792a100da1dfc3e78bff0dae18d49928d172a2e145469982ff06be48545e7446f866a396c28a863b22190dfe1bf954304d20dfc0dd84bd0a2a54dc20bc335221a34cc32684cc86ff0dfc3bf8e5b17110dfe13482e700ba2dac03684bd13fe19343b482ff06764a849ed434f8efe2e22173cc991f5109a63e181ba80e701cc58d843b23a106ee25e80e313f609a40dd846f06fe116c5e3955b12ca2a8c17389b90f6e279c1a784e9043a2fb45cc8bcc86ff09a40dd877f06fe105c5ff437f80da12f43f381bb04d228cc4fd837f09e111be4fd81bb0c8e12f4071956105ce26e4237806d0fce14ca237c1bb13f6038c13484bd0efe569c67b42e793f606ec323826905cd06ee4fd8ac1145e09a45198a2d0d2e27ec7e184bd08de1f9c0dd851112ca14cc4dc8593133e309442c88bb0f9a1e144f38399251e113402e4593897a11bc3f389fb0376144429990e9137114ce10e826901c61dfc5558b01171106ee134877f257609a451981bb0f9a07644f341bb897a11bc3f3826914663f0c4dc9655037655bc635912909e31f344f341bb843a27ec0dd8d71155511be134877f11c909a651789fb0c9a1dfc13484e9253e419468b8fbc84d327ec7e1846f1472038c36b8eaf2a2e417c6ed87a90bc20f3c17282691ef635740e7446fa70a13c4069821d13f61934071906516022a8c1cd8855173211ba278c4bd043a27ec3bf806d078e36f402e899f1032218c7de9065254211be326906512ca32e473289b8889b2bec07183351f5207945a584951911105e07188f713f50dfe3238e651b6e08745fc89b885cf1dfc7328b88858711bc17342b98b2a4392075c2932075039609c804b01d6039422d80bf082257ca075c04b01ca0ae407589e103ff0dfc1d4841681d722fc4d995ff117e266445f936101c603844478301058604e422d837f03fe03ac4f0844d12bd0b0e50789e30586266a226c0670a9232ca15cc04b01ca278415c8bdf13f9102e0718d970c5e47c49c442b9827212dc0ff827500ba038c15c8b01089a5344205444d81c62c045b483410bce03ac05f81e31bf6196407891e90b8e5844b4d440b827234b431180bf03ee116c02e859508150ae62f3813904ea116c02e8777017e038c15c91f10a023e9431187630696002a205c5e70eee3f1487283db2b990ae602e82b913ed0b0e1618275142602fc50a8cbf155a25fa161c1391c590ae6075895f027202fc13a845b0eee280c4cc8a01052a0ae44be91df197d0ae659e89fe82bb1ddc33240eb827202fc071850f237252147bb90250ec634b417f834d057205741618e0901d626c44bd89970526064c65f89ed207e223c1c58e1500b90b0e071850f0ec60d348dc80bf0aca029c1bf8c970f123464545816b0ba2175c2cd84b081d702fc0758f768573038c2878763069a04e405f8f7708b62c2c95e415d81c6143c3b1834d027202fc7bb845b0f8227a2072c04b017e038c01b850b0ec603941a68f7713d603ae09c87c108b50396025850b009a396c071875f0ca603aa026c0e30a161d7c3298647027200dc48a8e09017e4c0c0268b6904ea26f451d89871492268c4638a46809b04e401b930301c6142c3b1875f0ca6245470481ff08b602fc1a888bf1bfa17d40fb85952d2a1e72025c15d14c6113450382c3149a36f402680e5170a142c11b840b1a5a14cc02540e589e201360ae82c3089a29346de89ab140e344c50c80e51486298c071906512e2022439e855f146e4b3c2c9898f1d3e0c6c2d289c5066a3b5c14a89dd078e2d2c15c80af10c601322d2c4ef1e8a0e822c9c2c301c657722afd093046d0ae60ae8a6316ce3c7c15c89dd0716105a299c44d078e0574531890f138a281c285805d1432038c8498b5713e63a944d5838d2bf9147644b821f02261a046ce846b000913e63ab824e889b0b0c07194a1140d0b0e0ae92bb149a00dc50340e781c6141480b40e5940e)) (q (ReplayFast.packedGroup 6 0x5f46cf473b8dae3c9c65a8cec8e171ab4796862d03565a12353c78524b201b4acd4699a6e634ba34bc16f065a0e8c1f284308d1b270c4b789db142e289c4d4830516dd187eb04915c89df10440dd8421817e55020ddc1bb01c904de9ae89fe818703cc229843310a201b40798453086600c427786df2826163439d843505fe1a1c09c8a4b0c3e10840618897026e33e44ff461f949a163421a82ff086600c440286870d7a237c1d383b713aa268c03c88a70c3e188c69e89fe8c3f04dc61a84e9169113be3b3907b2461114e13f8705246104de50884ed296e21ac59a8a21149a1dbc508874f180e148c3c2808301f20e2c09b40c381e63fbc21080c312d205bc4028043095646fa061c139149603cc2d980c301925acc4de889f20e23622210c139149645fc15ec93113fd03ce09c8a4b0e7201b451083eb07e60fd41f880f313aa1d9c00289bd02de108c3be86dd094a0a5c4b4871b0626188c15e85cd09d230ea15ec0f302da0fcc1fa8005094a108c96c8b7d149a04e435e8a3b0dba225c1f889bd149605bc4b48313099e108420e96b717b60b244d18453130e21ec4ff40f387d627541f889bd052e0fcc1fa8005094a01b4510877d0ece0f3c09c8a4b0ba6175415e80f30a0625a4189908a857b0fcc1fa8005083600c496c40f387e60fd400286dd094a1d9c2e9850b149a175427483eb13aa0fc409c8a4b00da03cc4c38b2d050e50a44d193f327b503ce03683f307ea001425287670ba61b7428585d5099e0fc44de83eb0272292c07984870579133e3958906857b0c4427489d5052e0f3c526858909de04cc4d182cb067e107c7f0871b107e188c4578c3481e704e452583f1137a0c4450883f307ea001425287670baa13a42e986dd07d627540368a210e321c4c96b841b0c46213c61a8a4d114e13bc58c89a30736020ca19890681871634a098a2f027201b491894070e0e1b74002816701e612ec7d4861f20c21cac2e985d52622030c27482c1057a2cc40e983a310fe4ef45628d1e857b261c51784bb0e564c444de841100da2884526876f0272292c4d182bd05263e8c51d84cf031e23bc8f9838b232a0ac41cf8b670c4652da160cdb51a561462079ca2f0b1a504c91886dd000a059c4ea80f30d1a415421a8ab300da2754a0992310dba00140b38a21149a1dbc09c8a4b0ba6175401894c709d249bc19e82c10652261c26789bd245e28ea346c9d524621c2c91886dd000a059c2c685d509d201b43a78a11144229343b7813914961ce4b598949137913be27482ad09de4f6a079ca2f24621b7400281670b1a03cc21982850e1624ca079ca2f24621b7400281670b1a1a347c485d10ba625a427484ab23a203cc4d1468d87161634a038a470d8e29342a48e3b0062091426785b51521187e1f592310dba00140b390610ba638ec2b985ef850a5702079ca2f0272292c18f85ef149a01e44538c3513fe03cc498917e8bdf38a44ff4473895a13fc2ba85d71c525664a24816d008611cc5db445383261a84124823d148e3cc4720888513aa20d457843df895a13fc9e587671b9217541428167101503ce07993ab01e6114c06485ef07be069ca7245ef81e6190ca7240f388a61e2422980f307be1d6468e40f38c862924079857529e103ce3218453087a17bc51784ff01e655622f7c7d11491069e321843d09fe12b42f28463034e008a229c43d08a61af435685ef0e5a36a427f93aa88a72924a78843d09fe53942298bc08c2b1ee452745ef8d7a1ac48bb85ef0a0e22649d545efa2ee4eac2f2c643087a13fc2568e3b122e51d22e5c1bd165600122e3c54f0a4116961a48d4c8a3b0ca425584a5259a4972287c4ad1fb6142ea6d8d1a89df14344ff44cd850e50a2237c645050e56cc85842c3810a12d40718f290daa246cb25851d22e10aee0dd89ea854b089c1b98bb31c2106ee09c87b708b500b65088011805a04e422d80110f6e27840dd84cd005a04e422d87b3002212f427782bb08de172c7bb89a7004a0a941618a4889df13bc016813908b61ecc00889990682171c50144ef805a13bc28781bb099a16d409c845b0f6600443bf84bd1a26280c39e85a50aa2034c06d83c70c6a31d402e8e6505fe2064285883912ce043c4dd45a5805a004409c845b0f66280c2d282930bca26ca2d2c4bd0efe00b409c8d1309de116c27485a48bcb0cd42e3cc7513fd169639e8c4e8a170a5461b887d1e0625f2277c01113fe00b409c845b00221ecc5b68a02899b00b409c845b0f6e00444f0802d0272116c00884bd01c613bc06d80d3099a46cc60c8f0709d2143c2ca92e510c62c64778839a89df0044030802c899b00b409c9370837700b409c845b00221ecc0dd8a0288df00b409c845b0f6600440718d071405102e2f080932b690dfe09985d684d319fc87c871883b3059405e80f48377380c4ff409981c6353a030c5d90c5e39942054011805a038c008802d0272116c93a877f097a00b409c850b04d2018402e845b212611bc3d98099068e12f440c8839005a142c09c845b0636043c2778b6f1382034c0ec863b01b50186016850b0272116c25e877f078e06ec134837f08de0184254c50b1cb511be01b89a28757064caef437f805a04e40dd927508b509a60718b5719ed06ee0718010805b00b42378cc1037500b626682692b621694a91864d0046) (q (ReplayFast.packedGroup 6 0x34c51386fb133a064c31487b11452142c3c785d70d0e13a461f86e4909f1ec451447ed850e2604211841f01a6289c37d899d0baa174c274884f145223b40698a270fda0fac4db89cf00f220e445389af0dca06dc5108827143d1bee51080d3144e1bec3d889bf915228aa4d7c0d3144e1ce41e783eb1c0a273a4a4c4a5095600148e8941307e609fca0a493f8c722882499c5d90e9a56a417583ef24b924ae143833d085d245e38989038c6e2882476c7b1145523969de922091531d2481a90371152241a267c749099e40d481b88a98dd60012039c33d00e51bee514931907722f7c50f88ed03c6240c37d882503d62bccb2e8d1b047a22a44e788db13f2282c47280d3144e26dc0639515067a48bc4c0491581a61ee4513490394522f8451248ed91da28a2478d31915e620941238bda91db209457982471a3523a625396a0919705bc281893923a22c0a313c8cb118e0bfc0698a270f8a1ec45358a2514565acc4db83130622258c4c0816f1a560a1c596862723a1239606984ed144d237e43d89f89197034c1e244138172141c2098bb8918f231c4ce420b8a0e035c10585cb004206f4aea45cb8a0e19442e5420b82c6082a463c0d3078a034c513831f12c60c1c4db831d13020c644f2816f01a6289c3d892672d3228aa457c287283d22865cc893e907b190c4fc481987020e241d9814a8ed30a84133826b1b3a0e041aa82fc8ddb1d2c8568ac300ee1eac37687668b5b1d9c4fc84ad0fde288227ec4ad13f113966768a2087931d2c3d59487172d0b761fd874b05421b74b3c8091029e1da2153d23121aa2c5a0f4c1bf033a228420f8206838f0a9ca2e40ef806a18c42ec806d0e9207bc45786d703d20fd41ff80ef14ee06a47e885ad087658243998075059e3ba412486c1079103be01a85d90e9218c445781e907fe0fd436b81ef079e03bc0e3813905ba06dc59442dd85ba25b44e089a713b252f45998a1485bb4a2464a8f9505ba20644e142dd91b63f9c16e41c7992a00d403688a32542071c0698741181206dc16e8839107a2c644338c1f24aa40544b0854b09c903be31885d9115e07a41fa814702a21b5c3a48da300da556c01088a3006a18c42ec93c90a1a13f4077813322021622457c5d90c6231f2402c011009500d631885d9170600d435188c72256141492892c5006a07be3a486e11ec500d609586310bb22e0c21e94d503de458401a88af2c8e18c42ec88c7225610f4a6a81ef0a0a494469a928a83df18c42ec88c7225614149288b830d5a465c0958631087a2f2c2ec8b831af22ca438181ee85d756347b1412b8c621764463912b0a0a494421e8bcb170604ac35682eb02f62ec496242eb919618c42ec8b8302561ab4463912b0a0a494440292c4825718c42ec88c7087a53545e58b8305d62cfc68e84df2c8e05fc6328d210c621764463912b0a0a2e0c1758b3f087a535468e84df0d6e2f2c55e80a31bba04aa175c6310bb2231c89585070046141421e94d517962e0c4729609034623a481580a309be00c409781290596020446f82eb248e4784219835891d318c421e8bcb0346231ca6a85d91706458481448e58c621764463912b0a0e008c21e94d517962e0c89b8e8b11be45843608dd091bf18c42ec88c724a210f45c1861b0dc6544c22e48c78e5258e421e94d50c622f2c463913715f9232e31885d9229a10f4a6a8631179607140e59137022e33ba463c43d022e068c5e5461f867a187a457c5dd222922860ce863321e1227608b84d709b610e4b23804290ff045c6394877812a382a43ac56b0552376242bc287085e2cb485881472b1920a64d984ff10511b2e365864090a34f543b348299372202c4e187d528fa1f444d88b3713811d6e3ad8bee904f1d2488d48198fa626c2406c7c51389202e4de81c791d2071c41389c0838f20344dc885110321bec41487bf138a271c1fa81c70292202c1a080f0901726e43df89c710a220a44e280e3101a476437089bf07ea071c0a486c71d3226bc25b89b70df620644bb880b12b2264c9d88f9510ae26ec31785d9168646ec4da93a9002621740c7838b0c0a1ae464648578efa3dfc43e88872151214640c89771016209c4e0880d1052271407284b713722f0c4db87bf138e2f4c74c86eb15aa12444d78e6b1af626fc4dd835313264ec4418c1931efe21f44428e2f106a15247758c7690531ecc3e589c7027226e2413c0bf138a00448b489b4903320644de8b3d14c9206607289bd002226d431e881781c647c2405c80b136520364d88a6501ca04e483c480b9d5e26f2402c7490dae446c92381cf180648220eac50703a920063a596ab17791fae35e8f988fcf068c13947cd842600aa3acd0dd114622cc36d807b0eb6205c5258ced02aa300c2d58405091a1d3c3ac47c38efa42023e0c0e9290d1dc63a58b9701d22b423add18d20b11b6e459806d11464374847875b14ce1dc41fd87a10f821b6c8d547c180da289c52987792512270c50b88ed13511e861ff83fd000a1b7434e87c115a212443d086808f831a74393867f0f430dbc3c547719146205c4594769a4322ce417e475b91661d6c3b4806d144e276c3be92890c1e1ff43a3908f149639f45888a528ed33874459475b9166228c5258ced1b321d3c5cb848d0eb30d7c502474f8dae3f9236dc3af0536435c36d8b210252) (ReplayFast.packedGroup 6 0x1dfc15d8317a3fe2ffa173c3fb05cd07fe0ff804b00220c5c09c844d2aa50b9e6cc82e6862f116c0ff804b00220bd43db89e3095227da17ac04b05cb004497441ff817e1dfc07281ff25220b9417a8981135d0bd6172877f01ca0a8417a89bf07f6360c7d484512cf10bd61e3966085cb0b9450e8d7f135d0b9617a89ff0672038c1e3831705ea0b941fb876885cb074450e82a101c60b9417e431790ca3caa172c3c701c60b9426a82a103be2064117867714da1cca17ac2e52caa26ba172c3c70efe039419c82a101c60c5c85d85df0c7621940138e7305ca0cec17a83f907ee00143718a6d0c92435c09784b885eb39cc2ef82a105ea1964309864885cb0c5c3bf80e50c76038c28a876305ca42344d746599afa435a324d191156a2b7c33e42e587f20fdc17280050dc623521bbc83700850c5e47085e30e5a02fc32483390efe039445f83c70542038c18b8e732b9e0ddca118a1d07060ecc739877f01ca0f1c2c1847f01c60ce4470872d0bc622fc32480bf062e573c1bb8bd700461964a9a89f886ef39cc150808102522a2c74b858306e20ddc56f82fd0d021da40e848e186720f1c15080e30e6621945058e7311c228761fd89ae91c30a8417e88e103a22a2c11282be94170f1c4328a6c93f30ce41e382a11032568411281d08c931dfc07283c70c91273e3388107070d0ce64e7877f01ca1fa419c89af13cb39cc4c04339867233ca016c02d0095273e02580110672593a4dfc011136f012c4d7c77f01ca07fc204499d852a03f43fe94de930302fc071807692c701744ed48fd88b62982455cd1d1139202626f8809087e18049e1484f8bc6436a3d0c72d077e10fc45544d98bba176439388fd26d20cb426c457f85361d2c19683fb1c7a2dcc0a582f68a571784afb44fd8bb214aa1e2c7a915be2aea12fc6d10d3a1e2c3d087a923220ecc3938adf1b65034e0698a2704be287427e825f01a60f14510825f143a034c51387bb0fa228ac512801d109e1d2439b87051b321b5c4db89cf07ea16ac49f8fad1af2260446d857e927f0a1c31c8adc8e6f40d43a48ad52d711c161d483eb0e6e1eac3d496791d521c146bb491787520fac39b90190f522b24b3c491587520fac033878b1a3a08f4138443b8d462c1c5938adf08762c322ffc5ff2479240e14d8ce0835f0e8c14d82cf05960cf40d748ed87723552272c25f01a613941e2457fa45e287a08cc57f023113960698a2704be28742728b3709f9237e1b9822f029e231e093800888a3053c228484f909e27941f88d9909cb1394512484f81a6289c12f87d5143913f63ea89e485e70fc4179815310010f161e28a2889cb097c50e80d30fa2289a12fc0d3144e097c4f287d301a6289c12f89e5144a13f43de84e5145516b6256835e89fb097c4f280d3144e13f42d6884e8a6f0cb45a693bd1edd0d56150853706aa0e22427c0d3144e097c4f287d314491fb625686430e3513f63de8a2a84bf28844df825f0fd911ce19982a11b95097e12f847309fa1bee38187050d662df4593857b02da10cc2e9862784da18660aa8495000911ce23984fd9452097c0698a2714421b5c476447381a6289c37d899d13f236d44c0831d095a13f43c796a107160ea44b18473139e282c14a84fb1e862d9c45386e517be287a27ec9f9095a346c14289030e3912860aa840e8893351c90e42d5850e186212fc25f1442112451286270c5a13f4389425f84be112451284a10c4e0b5451480d3144e1af40b6843308a623b2313ca1f13f2213c2248a250df62674256887b1302064c31388a7122e20f634390d28c4f128416a8a290c4e1124512825f01a6289c37287b1145648c413f84f5107a10ca427c449144a034c5138629118d12862248a2509fa0b5451486270892289412f80d3144e1bec4ce84a10d0e00c44278a1f0d7a05b41d385d7139e13a403c88a70f6230d4515862308a61c6a427c449144a213c463c8df1301213e16a8a290c4e034c51386fb133a18a40c990d3114e30d427484f50bae20f60b789628943112451282d51452097c0698a270e3209fc91888ec85ab112451282d5143e1ab441e910485ab097c2248a250e220b5442784a10b861c3c219484f85aa1124512825f01a6289c37d899d0a161e3c3438b7d02da10c421985d705fe0a1c2748981103f1b943148cc285ab112451280d3144e1bec4ce838b07522c9c4e7857909561acc38987190c460a1c21489810bae0c740c984e905aa30d2388c711164e15e425586b30ba610a438c4711893a12845be870f1a9112862559105243a1c44954449d8a161e3ca3b8b7c8893097c0698a270f7228ac2248a2088cf089410f849d000a119c40f4423964e472c217816d1b81097e0698a270df6267412f88c7060e0c7418f8a29136e26044b192cd109e1284211484f8aea15ec68d85790776589a211d6a113f1097e0698a27084628ac42784231456097c5328915144a1c6438d86ad0d662df450f8b2702da26bc49f8980922b108c48a8a2a94cb108c515891509fa2892511c3e71889108e4548a2084bf097c2118a2307ea0014250c4a113f1288e515842301a6289c3f687110e1e441442744238836034c5138423144a288c3e28a2894471e34b5a878a8fdb245451244238846106c12f80d3144e0a1c4c087ed0ece28ac4d78a1f109e142c356878e935f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10aa040c0450a02020405f8d7f1c7e4e5a040c0e3008a375c7f485df0132045c06280811b8a32b457d85010249031628080e3008a375c7f485df0232052c1fc80c502a607fa0a5c0450132038c6eb8fe90bbe045c023821f1a3a38ec0a581b5010202440ffc7af024906d60238225029610ac07180451bae01d410f8d1d01320e0c71d81171b8a46042688cad15f605342d48156829b038c21387628297038c0228dd7008e01d410f8d1d009602641c18135008638ec7f4867b022e046402c814b1b8a32b457d85a9093e4ab20a5c1170506020204cc04701c601146eb8fe90cf601d4112821f020e04340218005029638ec23f80988297038c0228dd71fd2045c0388047043e041c0218225021a001433d8075033e137c280847d0133125c6bf85a880eb089410f8085239e45c400284910bf9011e0228dd7008e0aa40898388808f01146eb8047055201c41c4404780ea011c24384790d01011e0228075057e011c8ca827080eb01146eb811701c6136c26f85052cd63c5a023c0451bae045c0718161008a010c6eb81170e5e177c2ed8861008e0b0c2c340459d360112023c19f09be141478b404580ea0464022837d008e045c0898071020e05341318bff112e1a0404c846d1b8611e426f40999c4e124454b407581c601141bd80471fd2177c089811719c2041c038837d06e20f3c08c880b1c7e0fac9da871f260601d404c94a12bba225c78b8d730d0214b426f409988b6012c4d182930e4a1ecc41f86ef068d01d671f871f08b60f3c3638c69134656e43ce404781c601141be8f290bc612d4336803f20fe01d471f8a23008e1dac37186a50d89011e0718f29023201d41f584b51c7e1c7c22d804b008a19b41bd904f1446104409483d909ca178c1be80f9079e202c57285b909160a34703852910de20ec3d987b525e6391c023896505262bdc7f94075808a0df40718f29096a178c336803f20fe053408c82632cc616e47138b9d1d3607fa022c3cf0232202c071814b01a601d40228f290bc6089ca29809501323844497884f260e599c23b84750d8e484c0028a23219e051c5d9845b1a5a0a3405f87751c0e1bdc3ce8c81118620ec46281b5036e454c4cc829318ba0c0c16b409982960114a298095044e178c55a804b0132288c1f583a7232a107422d8aa90902484c37185d325b902660229453156a089c2f180750296570c04c8fbd219e1b9c2dc8b9d03ff1b1457786a481330114a298ab500ea570c1ec8bb30296025411385e3023204e4713846d2cc619cc131876b051a4fb436284b1118a04aa04ac22700621882022c1ff022e01d40a580e30552058404a867b070e3a6c02582e7176611b42488044812b099474d83ff07fa001404c80e3022e058415481ff00ea04643d3848d05de0e1c10f86710672025404080c50a1240942018bfe812b038c04a84d105f50ce608b80e307f2031404096470086122426982fb9a9e2ffa177c2651d360ffc04c82a903fe045c03a811906de1a04ae180312c8e0fe4062808084cb0264071811702c20aa40ff81191c4e0b9c9d08d1d04ca00140a892e72c8e2a2c386836f0d0109961329451156a1a02173c1ff01c6045c0b085df1f7a0b0e15d804a8133038c08b81610bbe07fc03a811904c60ffc0a892e727da025405f8fbd0a0202620ffc11910160fac0a58e3f07d2045c03a80e3055205842ef81ff010203140718e468507045c06285091eb60fe20ffc71f079e02544d18b2312d101d6071829b03fe0e8c9da945300ea37120ffc14b01a622fc025876f01c60f3c08c81ff0e5a045c6d2945321420eb42c286c7242609b41318059028e0ffc22d8d2d2706230443582830c4224bc23b8475051a0874290854d13f614149be8458851b14042e74283912e2ffa0ffc0e3053604647948cd912063714040815103fe098c141821f06de0bba141cc5b0d02457c8504263999617ca0ffc67b18b6428423c847709bd052e07184b51e52052c25a8a232b6e11ac2b491710a8e465410f8627070e1cbca59414b81c612d47948875009601b408c8e2702962fc40b085df057602142d5414b80da038c25a8f2910ea0a3208cc1ff023201b425a814b12360bec2b5856105864ab4025414b823207fc15080a702960cbc19a833b04c62b641418fd522e2512a141c119054207fc07184b50e66052c19d826303be0a0c17e426382960cbc08c80a706760cd40ff806d010a0fdc00282e71e46098a173c0a700da3ff4146c5611f79098e7c08fbc829707fc0718df103fe046415080e3096a1ccc0a580e30a02540495a876482970464053804b00da07fc1698fbd243e4ab208cc33907f604640ff8d6b238627fa08cc33907f607fc15084d50232052c6bf8fa91a3a3a6c24a84510762513c1468980829707fc08c811709aa0ce41fd844d02720a840718d4505ce04d41e68fbf168e052c1c4826303a242ec2df42e787f60a844918b730252052c17e826303a242ec115411989aa07fc150811905cd0f3609a83cc854b570c15244d586721354173c33905ce11345ff44d587f604e40ff8d7f1f52279474d86eb2cf2024447a921886730ce44db43f9822e142480d41b5838e57140da803d0e19071e2f181c6828b05140b9433987f207fc169921f06724ab225cd38708b5127e24f8496895331d495643f988b64e1419cc1ff1f4a) (ReplayFast.packedGroup 6 0x38c5888408810b029c3a880850e7a1d0447e880b065e303405391e9022e0ad466d40a79c96105414f408580c20214279895d014e3012042c085015e02b48f49203022e33bc62840ad810a0184022880b0166257461180a7817e02563e7804a810b038cb0780e3010a0a6462891e90bb23fa2042c0d300c24054434883f10c62224022801b00ba1d444058da7052e398c63f82d911fa27b41e78d9913de07dc04289e9025634da042c77d21510186071806b008a029c04a832f0036017404280c900c22c4497a4095808a1024022801b01c602545188b11145d0256056804513ce02544c18a33003601744cf838d010a0324a1f832107ae28b405d935d1b6102ee0228095014e0214064835101c627fc49d8b0b0bb20b8c0e58fe90a2902b602280bf0096004450680ad237a02544ff8635093502b60228fbc814f029c02280ad00c1029e02280850192038c3b087631582145204ac045145e011404289e700360174071806b056a583c4059471133e0e345998a0d211227ea042c04515da2592035c045081101860228a2e808f03f41b4404581ca1dfc00881bb17fe278c8ff89ea8037011400d804b0022011c07192111421011600d804b00c2049405d92ac8037049400d80610232011c94b8045060202fc05380671d321e1c0fb80d30a92116c70383cf195e1e7200dc085008e27ac030806b0fd2006c033880480d7021402389eb0696039c4ff4061808e038c07282bb0022018400d834b1ee50186071804701ca018403591f10c46046494b80450602202c4c380950b6a3ae451d4095808e04dc035c06b01c901860308047024a268c0728011008e038c7278a1080c3021402389eb012a02fc025804700c209340844125810a011c4f540e182fa4d0a05dc047008a038204ac047008a025405d92bb01c30fac6c740bb812a22fc74c899f1d4e269a04ac085132e22fc5ff4085882206ec042809517fe22fca984095882206ec0238420810b011c2778411037610240368047008a04646c783cf18561f5c51740819c4a2ffa03ac38f042901ae0088047142101864d1804780c218bc02385d9010201d4071839d11263aec264875e80c301840408047008a0c0408c880b01c6038405f86350096025422d873f08124bcc3da8e7916da0214035829312ca13a47654085808e0214ac684b52bd218d403a811901c6528409280bb1a1904960238c75010a18d403a811904fe107c21290c11bc90256907809481c301d402391bb17aa011404083010232002a062c9a7227628fc75c898a80c3011c8ff80e301c2031401a806117fd0316022804723fe020403a830102320314311863b0015031640b80468103020402380e31c9e22fc18b4081917e012c040824d068212a2056c8ff13f5020645f8fbd117e020203ac0e30c7a328459e8074810302545ff4075808e01d431e80e30ebe140404080951f7902065ff8075808a029c02380e301c218f48dd875f09d201ac4cc8047082a04644058293008a0c043a08ecb12bd01ae2c68238808f046440580470022012c07288bf00d63a6476f858d01021fa478d878d071601d46a9899e80eb004402588bf017e03941e380d30232152cb2b95310fae01d2040c06b008e00440258edf01ca3a6402280bf117e0f1c1808119013217141d980811d5e14ca040cff701c60d446ea80ad0ec21d8c31d8cfc80d7011c008804b017e03941e3804501c6020406283a90b8a01ac54940c5808e004402580bf01ca4e5a040c0470022012c05f80e5167a4e5a023c0470102012c07280bf2521026673a83511819025631a86d71572485490595170e3607cc30d4081808e278c3a887b711fa04e4aa94047803601141e383010232202c3a089f7008e266c14980810abe419470c92a11ac63b32040c1191016006c4fb804713360a4c3a0897f008a284c1808a15197e283c5e380371d3208a2023c8bf049a36f467b4045808a011c07280111422380c50a81390fc9011e0228047009600440408a1125d21b8457d4081808e012c00880452aa5011e02280471aee02fc08c93971ce61fa475a8e2480eb0dd47bb9010808f011c45f80bf008a0f1c08c8ab515161aac0408e730a921fa40978129055219641c39451079e19bc649807515f63ad4a994075878e04641e78c9308b6025451180752579025622d8e07079e324c4058e272ce60d343df8bf881031cbc4e7407581c6310430b4047808a0f1c07188651e51011674d8081008a011c08b822f096a0dcc093800900b2025446f80e30096026403a8189024a24bc0628e471955049644b92ba818b116c6e184e10a0a337a04cc081008e12d4022811711be089c07188c90f5612e2040c045008e045c11784b506e6049c0048143012a237c28085d080eb08bc1b981270549011e023804501c63ca403a82a902c2041c089810d0bbe19dc66586d50702020404c80e11c760e941614099813215f495d4099a322161a040c0e31e5201d40388161033e14142ef89fe80eb038c0238045055232440b040478552038c0228dd7008e01d4112821f022e3fa4670867b01320e0c0a5808110fe135c26d889d088611f48c0812517662bec0a680c524d216a2092c0e3008a375c7f4814b07f2011c10f8081113a045c26d91812c8e338426b844308fa026433d8075044a03846bf8e3f0b5205e4062c49702ae)) (q (ReplayFast.packedGroup 6 0x924341872d0c32151a025c7750a51011636f8004806f0084328833700da12b4286876703b217542e68463025e120c2e58588805b1b5c45b401f852e3f9c63f401b877e1e32008c48f0869003e06c878e8017003c02289f7002203944fd804b017e280c753800f0016257c016804513ee004402580e513f6007c25b80e30a2a36047768b691331002e01682d3008a003c4fb80110096007c25b80bf01ca026400d80e30b26188c01b83f517a60134549863d0e6e0d4c71a800a809b003c4ff4037801e01144fb80110096007c0728593017e038c6bf87ab2cf2058c6fd8510805b011400789f70022007c072841101c6202c74283f1161e2ef46bf8495005a13c4400809118060bcc0b18d4317ed00b600f8045001e27dc008880b1cb6039428a400f801e00b4405801f066a443431d8416805b00dc00f800f02720114071802d0ca618ec326804d26ea44a48e3804b09d2004410e8060809b01140078037005a193431d801f0272026400d805d01c601ac71892a1009a013c09c92a1009a0184042808112c902167768a2e80d70214025402d80d600b2042c011045100b6026802c80d7007c1a68d3e805b01ac00f8db70036017414b82d3027201b404c80e3254200b402580bf0ec20d2c04285c50716404404a896118be284a04ac2d311ae1d043788967197e2552042c01f027236dc016804b254201acb2a8df300c2152455580819dda25a2035c01f1b6e04e404c801b00ba14d44cd899f0b2613ac027cf9d12ad00de00f800f027201b4022801b00ba038c47b86471cca36dc950880b005a012c056804d006e255c62f89a4809b04e400f858d0e6e097201bc139003e36dc732880b005a012c91e854917f200dc6df806d01c63bb44b485d928f618740c290ca806f007c09c8db71cca202c016804b247a1524950806d01a602644b08e192d2d00b6950801b00ba004410e89611336046465c400f808a00b4323800f006e2f1c05f82f4806f007c0718d96805b011401b8d33003e038c587804d1a52013c06d845b003e038c326802d0efe38c40728e07020201ac04083bb077a478404288d310ca061c0fa4085803e0cd407182f7028a250a040c77f01ca007c19a80e3010237cc3c789511a4a05cc1f788ce810303648f080412d1501ae95080db01a6007c19a80e305f202bc035894701b6218c58c8b4480d7026400d805d1dba266a027c01f1a6622f43268e64809b007c19a91b0806f011422d801f009a00dc0258011009e424c11b87b31429013e02282e4806f202c22d8045003e006c02e80e3017e12dc01b8e31167a39a47038c470f7e3272026c01f01c6013c0168e31009a116c00d805d10160a5c696809910da218c9638e6080c3026400d805d1f3a2582027c01f017e3f2417a4045803e006c02e80e3008a013c4fd813901ca3e947238e4f0a02116c405876312be3e544cc83db05fe01e441c8ff2809f46ec0278139145d013e07194a1145e4dc40724045803e011402785051cb5013e00f8045066a08fc2d980e3009e391c72f8b0f12be07f44ff801b00ba266400f84b701a602fc5018b3d181a25f44fe831b1061013e00f8045066a012c4ff8c750f96280a022c01f01c6391c40585b3003e006c02e80e30ea2013c2828061096e38fc3b191bb05fe01ac1e783db008901ae069880b0036017414b8a8f12d1018628280e3003e528400d805d0b66012c030806d01a644a43e582b680c316cc95d404f9016013c3a0801b00ba0a5c11f80990ea225f404a895f01660c3c03080d3202a3d14431886911fa21ac41f8ff3079e27fc846806b267a012a035c01f013202fc2ff8bd506a6002a030c01f00da12dc50487b50095013e00f834b01ce257c0308999003e038caee834b01ce280c753801f01c657741a580e714062cf488687cb009638fc0274061803e038caee85b300c24954069806d096e4aea030c305003e006c02e80e30ea2218c4348079107e012c377810f1c7e2cf41e780459e6e23f200fc01b00ba038c0228061010a0204405806b03ae029c4cb847b019232544ae89e1003e42244f1411980f2218a00fc0b30e821bc47fa80890aaa0e541cb801f2041032603580a71ae22782053c0610232021400d805d010201143a880a711fa01b43eb8bc8814f018408c939a8133006c02e87510efa1ddc053406b80d6020404280c90132032400d805d00da034c3be8119010a02040228bc91f2a202c092899712f627a43a08cbf1d6a27b2092c119010a006c02e8081008a01b40938bc881930464042801b00ba0204022806d2a662f22053c0d300da23f2040c0a70232011404040a78192011409280a701a50496092811900c20114095854b252104ae092804502324a443fd8125008a006c02e863b0256046404280611a66184411f840918461f5cb2a8e8f13da38bc42a412b823202140229530824b04944f5812502322924093c7d700c104968dd80c98192046605f804b00220114aa980bf0096011403591bd18cd042603680d2812b13cc4af4085810a27ac0308095010a011471240ad8036191c425408580c20214056804b00225532056c045017e357c05f8045003602b404280d300c2042461192a100ba1df411f863b21d23e744054109817e14e4064c0451abd02ee397840a815b01140534085808a0214053c06d0811021604280450036) (ReplayFast.packedGroup 6 0x16c2c544d787e220020dec507037902c62cb80b089ab18dc49244d38ef648ba268c3330ca90f763bb83dc899304046d044c18492545225ccc5702e512de5cb9162895319149d7449f877e2022036c06d0afd126e3968952862b47cc18a4497ad662e52247c63f0b5d0fb61f690f48917582426c40ef884203ba23ed0730e0911ce966847288f741cc37640d78a0e035a23bc6372aed11d631f8f4a88cf18fc53d445b8e7e317222cc73f21d511463948892889f0ca4964444d877240b2221c031207110ae2838898884f1b646ed44218c7e509a20bc33d242d105628194ee84ef010413b434d977a0d32206c6d7104d079e0f3817880cb019405f440b913e0252204cc6111f90b9602782e485c317641704403a62e05ca08ac11503690ff6ad5812687f34bb404a43f79c8605ca1ebd4f712c50f36a468172879351f40be43c7a922258a1e2d3ab01290ecea748962875b539404a439da66202fa1cad3a7024d0e3e9968144870f4cfc47e437da81223f21bdd24103750dd68bd817286e737bc47e4371828e59021acd6a9039107b60f6804c86ab1d2c893434b804214340ec834a86a356347f2434b838a00841ac43199c1a0cd417f835506320c7c4ae89eb06a22784010863f06950d4619a8e0d06aa0c644f58fe506a256321b7c2830e9e0aea1abc54301a50d56706833505fe265c192895706ae0d544cc802125da0d66080863f23a60d2caed8ed886af383419a81c525d90d56976833506320c944ab80bd1c1a0bfc08091d286a7151c06943519c1a0cd417f8319063e257405e89eb0c722a121a6cfa907910d2e0e2810117a208246438d30806f19445958036868f26ac0b9831913e50d064de831312d1002e00586a68677002c36d433980161d62160c00b058101ee005807a8317002c0c54335801646ba197c00b0e890c860058f92862f002c3a3430b80161e92181c00b0c110c060058e3685f7002c71142f98016183a17ac00b12890bc60058abc85df002c77042e780161662172c00b14e50b8e00593d08587002ca1542bf80163c4215dc00b11450ade0058b8e856b002c9ee42a58016537214fc00b05e10a3e0058754851b002c9a64283801622ca138c00b1aad09b60058a7484cb002c90d426380164afa12fc00b25890976005828e849b002c980423f8016467a11cc00b251108de00592e0845f002c940422980164a2a10fc00b228d08560059130840f002c89941ff80163d920fec00b1a4d07de0058e5483eb002c28941cd80160d620e4c00b131906ee0058a34836b002c4f841b38016145a0c4c00b14a5061e005835682fb002c4e14179801629620b9c00b14bd0586005851a829b002c533414b801614620a2c00b142d04e600589a8826f002c4b7412b80161972093c00b14810496005865e8233002c32b40e7801629a2071c20706920092064c00b258a013e00580e3009e032420890dc81cb22d442980ac8193002c07180c913e2036c52540e38da2097c34e8c130f1603941dd80e3164d039660980e50d3a097c368806d026a0f0c120823b0f822f748b940e58d3a097c36888e70f16415c77480e3878a11e489f40c98192036c02793aa81b7013c368874919da3eb48ec85aa8193002c86e804f809e113c0648d9901b3002c5b140c98016013c064806316c50326005804f0b824c2c5b1807d8b4e055403e40c389ea25c2053c0fb049d029600591c113860c2c4f840858016270c4ed8f9d12dd013e45480f30da2241c39388a9280e48c487b804f018619f2027c6d12462501c87b917d0b42013c0428275120e1ca445485c100da370c061800b05fe09fc2d1804d251201b49e58715268a12b44a485bb0c46196c7ca84d7069250ac61d800b0d1a297a042c6d100da176c34d80850cfa0294064882d014e501c91884910b464f2c6e189491215029e36880a50192029c07940c9814a1b4434d808524b612942ed867d00da12ac23640a58016032412f90dd010a1b4434d884f0bb619f4233806d07d620b45989407014a19d2064c5db0da21a6c33e806d010a508434d85db0c0a130479940bf80162812056c00b00da034c3a3804d14be380429040a78e9235e2042c69b0e110186030805d1f5202b4053406187f60a843a582fd00c2073400583fb1f5236643b3928a80c31d2c15083fb05fa01b4030800b015a1d2c15083fb05fa07448ee8085269902b602b805b07f60a84036805d22c6099c1aa40a782a61d9cb3c40958016292a030c18300c202541c44099894e117204ac14f1f510216005874b0976477486e40618702231c1c4404d809a335c036876c809b0134069871f0ede01843708a4c810319fc233867c80d7002c86e4061809a034c3b7806100d61c7c8468a4c80d7002c026853d0e3e0fac9a64061809a034c3b7853d0e3e01843a48a4c80c3002c8c48bfb21b901763a59046809f06cc25d404d80da072402681110552044c11385e3009e1a145c5884f156211ac51192c30819013e005806d0392013408886d524350136005806d03920aa40268387043e514cb0b804f15490136005806d03920134898800b00da465423492c515ca158c2fe404d801601b40e482a9009a11ac33c8389144644c2026c06d039201342a385432c2e089c480803128a50136005806d03920aa402686730bfa013e54c92c4809b087c7ea838704da))) (q (q (ReplayFast.packedGroup 6 0x2521dfcea301290cee2908518865b3a541d782cb05924ef42c441d583aa0ce216ec29312c601840be4273869a0b7402e41d58e4204ec09381bb03120cb40ea814504e6258c17c829502720cec0b985570a76053418b858510c640540578b7b04bd0cee17c8963052a04e419983b90fce078a139c32d0276049c19d817d052604e41d1833f0e8609ca19dc6871aee16ba0eac32d0276049c343833b077e1e440ea43bf8276049c196833b0a360ea48ca83bf02e5146e148896305f20a541998139201e02848e891e5087e35d219dc32d052214a428d852d0a7e49ec09c833b052605f229fc96305f22bac14a81388a530cb409d81270a52258c17c8295066604e44688507017d14a6196813b024e1a1c93d8139052605f429488f303ab05cc2b581d5017d14a609d81271d2a04a409d812702e615141dfc5c10ad50cb614887230276049c0dd8687026e0cb40be82f9052604e41d1853f0b8a15241df81730ad614a42e585c70b11172e343813b024e0cb417c817d052604e429f85c5077e05cc2b5852905222c842a286870276049c19682f902fa0a4c09c853f0b8a0efc0b9856b0a5215241d181370e4606ec02084832122171c26545298a5a14a402181ab255e086c04d8d8a8b8b14fc09d8127065a0be40be829302720e8c148868721be05cc2b585c5096a172c1c180d30a66124451145cb8216044c2ee81a31bd6086c95745c5865a05f4149813905f21a1c86f8173026e1c8c0dd854d0b8a2cc42e3c31701f2373c92a45c5865a05f417c829302721a1c86f825e8a7f05140dd832d02fa0a4c09c82f90d0e14fc86f81730aae0e8c09b82910e46171414981390d0e437c29d45c58b8a0b3c18b8589179a03e46e745c582724ef4598825e8a7f0cb40be829302721a1c29f8af302e516fe3df81788a7f1dfc29f853b8212097a196c53b0b7e0ab404a832d04bd17064a780948b7f14ec2df433b87ca14b429491952626010c19d83808b7f04e414a89630b5f018412f45a78c5a02522cfd181169514ee3438d7712c60a542d781388677086c089413b8d0e179c15b813b12c635dc19d41e587ca0e040f29001085e35a429d433b8b3e12f419d45198a32010a2cdc0090125162662d945101c10cae1d790ab169a4ef416582cf065643821cbc14d04c6313a1b5c3a91c72476c3c786d9095d04ee18b868703121a3c34885e7056e16042c4859f0b4e02541cb874d027604e425e88fd0ee60534131881310ce139c057836b079e0f5459781b486d71dcc3fe886f03761a1c87283390b72152c2c9413b897a23f43b986910d1e06ec2cd85bf0d9a053413187fd158e211459288671dee139c1a2864f0c8204ec1b545bf8b3623f43b982630ffa222c334459b897a23f43b986910d1e06ec2cd8263029a2b1c5928ef70c9d16e63c587890a322c9a2cdc6630b3623f21cbc8fd0ee61a4434786871a5a05f41ed85b9072e198c8724397827205f41ed84bd0ee60cec709879d0d8e1b3471c81c9065e064c2df839710823be22dfc3450c821ff43928845107e3acc1b545b98d0e16ba2d8c31b026d16be57983388b4f12f42d3833a8b53161446045a7852a2bcc09c459f8bce160415b8145166e0ce22cdc2630ee643922ccc53927b2034a2cbc50716b109b609c826d03fe3f940e4458b86ca0dac014858a8b271dcc366852501fa03ec015458b81fa1902023c7730cc6011c3ab45898bce1604343809519da36646018155000a161e4c280be8b0b1de4671458393da1f54518457fa906280a200c74b173d0cb6343874b0a6a0cb42bf83f1172e10041fd86eb24660aec00ac74f0f820054144457f8ade15fa2c0c18902f21a24093457f865a3664343853515e60aea003c007142915c600b82fc865b0cb46cc856f04510cb61f88b970dd622dc03540bb8bc20a64196936923a602ea2b5c1890d1605e229ac56b133e268c3a485350ae2269c25d815b0b5a26622b8c535132e1f4c09c456f8e9221443d5456d8c62176437f407d8dc21d24919807d211915ae29a89970faa04e22b3c4990cfe1a14354849108d910ae39c90e2834f069c21586bd03a9069e0d385e50d622b6a29ac1390ace267c2b68567133e042409c87c713562cdc4cd854b0a6a15ac23e8f95132a013c4d287390f8515b63e889a68ad7159c1f8856b134e36644d1456b82721f444cf443b97be245c21d456985223e541d488208acf22a44d1430994e205f418481c88acb0a54aa840bb8bb202ea2b1c32b2651158637a895c85db140c25a82ec8abf536476044ef8c7213ba06fc0df119901de3a5807682b711c485241418aea0502058c15b016115563188920898300f42604081909e020224fcde9093d151e3bc85c6882722e4209447b87f611ea28fc51f0b61151628f85868a87147c2c445418a3e160a004c51f001114fe28f85808a7b147c432446d8a3e11b2069c54501a514e629f80d28a67150406941138226034a296c56901a514a62b680d28a4315c40694105820a034a085c10b01a5044608880d28a3715ac06945198ade034a28bc59f01a514562cd80d28a27159c06945118aca034a284c56301a514162b080d288d711ac069446588ca034a234c46901a51406b0b80d2896b12d406944f391e60182278c7790cc913be19e885681bf037c0f544e58a0e224226dc05726c9006631f801889b3) (ReplayFast.packedGroup 6 0xa447e80fb172e0b02023c041007a150a014c029008e029e0b9800307b902363db8172808f152407d813b031211c4288936111fa098c4b1859517c20bea014c11d028a152400181b501f604ec0c482b7024e11c42888d1b0d1e1a4447e82630ef216540ab821712c60f542c2829511821e7433186cd0b2621bc4398859108e00a41b48047014d00a61c880290bf619043ff84c70162023210bc29101f60ad41d883810436085c5f2800482af1de4710411d82ae04ea001c11d028a04ec00181578aea0adc0d380be800704ec08e81450006412c05f411d800604ec07d84bd02ae0dc408e85d3094a4b34218833305cd04760ab868702760dc43c782b702ce04721b8c157000604ec1b8839f0b9212740b3958d01290e7e09d83711a360a1407d8157086614b496643718a92055c25e813b01f61a1c02682b702e602541cf862d0a42396496688fd02ce10cc218828505fe0ccc194835d026e04e411f8595184a2dbc42a896310a60a84424852286bb1424289804282af12f4001813b0d0e055c252857306ba09c42e982b727760dc42148b2717021c449e98493091115ce0ab852d812a0e7e09d84a50d0e1b6428587130c5a0ada1c2c1350c5a3a8c1cf941682af055c09d8145070a0ee446583b5056e179405f4385828a1a1c09d83850aea38ec15b8095048a3a8a1c2c145070a1a1c09d80fb0a5a487415b80950c5a1d347518dff048a43340d6452d919a49ba1d2c1672b190e16001813b232a0e942b98ba107090b06904809482af03ec09d96b3097a000c07d813b0d0e055c09c83b90a3a474415b82c106bb174c138842918210b062418c830b4e2dfc389827f0df1055e131838b01f604ec343815712c646541d482b705aa07241608137070a022418d85490906309442f85a7106a45b430542c188e602520abc2ad01f64b34001813b03121a1c1ae82951ea2215441582c11eda04dc0b7833322a249941428005079602f46c28156858312f41c58b27095615e42e985cd02de0b0409b8f430391000e09d80fb0d0e000c15b860d0f1e346c2de85bb0a160a1424a92cd0865000e2d3813b01f61a1c04a85d91cb21d346d1816702a62cbc47a800319fe1812001c1c500051096252849328ee4d9a1f6c4ad017d0e1609d80fb0d0e0a841f293b9056e0e141f6852d24420e04085842500860a1410b821b123e00142808495092614e2212c3e505420fb41c09221008212ac13385c4870b1a1c9dc80fb056e04ec1c283ed8b824ee403082a1084a4334322828707da4b7a212d195095610949eb8094884b465425593b900c210942e98167085216ba212d19507ca0a842e38425169623e40a985cb8c5a39622e3c4ab16fe1c64074862d0df1099e13f82670e310e1609d80fb0d0e4ee415b83e5054248841c08385050a09fc2e2c22b1ad21704a34438587ca10cc0b6816700120e142e0c74d01290e161f2843302ce16bc1c285a70e290e1602d82a115fe099c17e9423070916be48f80050db2025208ec5a7023915c628b854582ce0b9a29fc4a50a2a174a296c1110a2e0e0c39885328a53061c2184519826e24f405f43dd8f6e06d2081c62d1bc903ee07d813b020605cc1ee93610b010f7607d810302e641cc09d43899ab6001208ece590129040e05f811d027615ac07d85b50b4e1a1c04a84ad0e3a0a1472c82a907120fa48ca810300850efe2568c10871318b472c83e902ce015c7518c8301c252e4154814f0711047608e877f04290d5e322828702ce2dfcae04235879e34aa08ec56b01f604ec031809481f704ec34380fb046a0efc15b811d0a42025208ecd2d11fa0efc0b9823501f60be44b188db0a3205f409d818907b61c9442383570cc60474872435787b61e0c1b2411d8ffa230c3928847186e215434986950cc6084c3c18781126e16340a283dd068a0474261823f277602fa082c10506ad11061828136877f03ec379813a86cf22a404a423581f604ec2c0856b17be05ca07dc51902761a1c07d85810ad605cc04a81abad0615b4b3f8041048a14a4220830281f706ac09c8963036a03ec15b8173042a08e403c883902fa0f447f581b7081a025207dc13b0d0e03ec2888788832f15944b140fb812a0d9c0eb8963036a06ac09c838d066a05f41e882f911b604ec0c4815b1a5a3d443fe8cf1105621146688365046a065c34780fa86cf258c0da81ab02720e340be81890d0e0d9c04a8f2d241a063c696949b19a10d9e0e48963036a0e3446d817d024e08e476141ab827606ac15b8be10b0103ee1b3836501fa03ec3e641ab8d0e06ac1df813b0ad65a1c0b941ab82761a1c0d5852d0ad65a0c0b9452d812a06a409d870b017e16b410a45198a3202fa290c62d1085146609d86870a32233415b4397ab52569492b41d58e961cbc2ee84d7116207442b8413b812a04ec09381d511fa1d245cf856b02e604ec09385d90d0e02fc31886fe82ff00cc0bf853d15a50756290814503121dcc3c981d503761a1c19c852d0a960e5a29dc021017d0816280853881c70a1c07182048a5b16e412f410d929e18b408691951d4614b41f483e729fa3792296c62d05523a8c3fb82a90bb2399c1c181072c6904368ca8ea30c5a17641f2874d270237fc0708385021a0946ac68d7880eb094403a45298bb218ccae3449f8142127a290c13b024e146e05f8519806a)) (q (ReplayFast.packedGroup 6 0xbc43a588cd116e12047e68ff90ba616842d1876715fe0d52182cbe1060346a415d407b83d601ec15d42df8aea3ffc281824b10fd0b0616089e084df0294137841313c202fc160c30d136509be184826f036904fe0b78503127104f609f813c8547072c15141818ef206020cbc7790cc200a43fa888d09e102c60be87931a5a258c17c90ee814f025405883ed032e258c68d86b50a22152438e8713050a1b1c0da879304c6029a0cbcd1b0d6a385a0c0c661005219920b4c18102d207da0c0c57d0082127c1dc833f014206046dc4169966e010415b857d027202fc2cb84390a0e1cc416084e10106097418590b507160ea40b481968583010415b823904c6040485a42b78afa140c0b782c109021e2215ac4a505523784572822707b20e9c2488fd90ba50abe6f08ae5007e11b2156c6452b59094e05182e10c662c6c21f8043013606fc12942a58bb6178c868414b808640f4165814b06fd0a06b0491ad0135062e39891ad022d056623486828103020454340f582163784089401982b20cbc19a80f50032062c1ce822f012909ee14381fb008a18e404a426b856e34aa0bdc41d1992103c3c784af15c103d60b482ff066a0cbc0c5839d02b205ec47e826b04520424010816f0a1a350407a90bd0266150c2d184a7222109ae1ce818b065e0cd4272815902d20a920bdc15902d205cc3d9817882d3006419a826b164e1e3c19a8019150609ac19a832f031600641ce820d02f6056409c829305fe0974593820d021215040b48133086235046b683eb09d202bc4b18239062e1df4766426b865e062c1ce802104f611fc241826b0c7e117213dc0190f1109ae0ac8094841b083441996a1094e2c9a0e3c5d9156d06760ce81bf038d08be247805905590836a14878f0502346a0f4c53503d226b20d8c26b036105660bd83070a6a26b41d8817b060e14d44d6815903d31eec4cf4159856a0e7200cc18b065e0cd417f801902b20a1c0cc839c83af0a1c1c88b7c833300843288c6d048e08320c5c17b181e110409c415983ae02fc117810904f6062c3bc81d700321aec17f8335065e07a40dd817b02720a4c0bc83950d0e08e418b87fd0fea30dc4368879159a215443182df02b206641c7814d0a96130c2db82af0dfa17aa0ccc02103310b7e084802105be05140ccc5070616066459342df8a9613ac27384c3015e57b213dc1d7066a09ec11742a5837605e43e5817284f70c0404a422f865e006419a82ff04ba07a628681b904ea07a20dcc16f03721aea0f4c02102de1434add90bd2962054c2e88031295254220dcc4290d7e1204160401982f600641838535135a06e41d841d782f60c1c29a83b1135906e629a89ad0d5a448200cc68702f604e414982a5070e34b400c86ad0d3601340c581b90f2a3b9a0dcc68700321ab40b982a5070e0bfc19a832f06d204e40bd8293060a34b435e86af0d360134143813702d20dc40c5822f099a0e2c0f48785169e288c4b18079118220e408d81d70f3a025413d838f03723e2c99541b98d9a08440dc952884f7191453e8dae837315442ad824f101e206c07f81b883d30064356813902f60a4c1528d2d009a3bd200cc2a5003209920dcc1b905bd00660bd8139060a04dc1b4832f066a0bfc59f86b7077a108c00c857b285209ec002910702a256ec258401986d2108ca8980bf02f604e41828137065e0cd4010864b012a07a400c4423866a05ec09c8305026e2cfc0b483bd05fe10c2152c335054a1ab41cf42a5866a0da4152832f05fe108c14386af2669108e19a8369054a05ec09c8305026e0cbc17f822902de10d4221827b000a1d9c9e485d3090212c21b4c42306d110a614082492851108e0bd8535060e02fc0bd8535060e02543a486eb1ec50e7e59f83bd06150da61b4839f0b6609721cfc39f070e0da41d8c7b92b7d0e7e0dd833502f604e4182813702de016419782ff0a7642f428680be87230ef42d2436982f60cbc19a82ff050e1914356836907220e7c09c81bb060a328c09b439f865e0cd4143817b05fe303c1838ca3133d0e461c385b3045d0dc61e783db085a46544b143698a6a0c1c5df80be82f705ec1ce4045850e42c444a804485f711ac28a8538856f2c9c1de83a916fa20cc2558cc915c2594422440f581ea50142e8417b82fa303c15b89b902f61eec1c3426b909a1944143826b23fa1b6424742ad8ca20a1c02d84a30e2e47f20bdc17d181e0cbc010833505fe0ab41438651109a07ec5df820d15fe0f8c034817b21624cd43569604855b05f4607817d056e0ab44dc42b782fa0ad4adf832f066a0bfc15b82fb094e108c40642fb981e0cbc2868021137a18fc23042c19a36175a15bc50d05fe0cbc010833502de2eec0a890bc856b303c37a832e855b16cc12e85350fa2518a120c2ad063a0d6210bc9c500c22772102ca230705029e2ca80a6805302fc01485810ad605cc343856d0129055e288820481f712b438c8713048219441444029812a00a415b80fb0e9a35e401480030dae085209dc74d04a104760da88fb1056098c7a840298d0e1e2434380290b0e0252053c77307aa16a43ce408d8c5a559c751402981f604ec23881890276000c0da80290b1a02343bc80950b76152434388fd04c6029c68d8157042e258c1ea858511821e743638713016318dc05f408d8212144404688fc8053) (q (ReplayFast.packedGroup 6 0xde44d8404180962f846fe965d04223a2446d8f010e7229444e081e706d252b42698cf11072229c4c581b7186a188c07382e30ade010435f8243048e53d416240418082321c9c782c484d322dc2b786eb172d08467808109075e0a6c3c68d1b047a45948558c5b07fe081e00480708097012c14141918d22064208ec0bb16e903fe8d588e7067502363518789160e04d42ed867f0cfa08ec56f804280cb0ebc3c5404b85e2023407f808d012a02341c3896303120194103808d052a23f4178804b04c6165408e812719a61b1c0cb411d852a23f40da83d50ee6047487283090391081e04682f117c204e20d6cddb017d01960468963011a0bc447e8189014e220c0938be10272012c032811d0391023600d8207143613b4046820705e206b4522840917c226b41be89f5009630d44538b670422277c47d899104fa293a108c2f104d20232103d44705e2012c04695a31d5a18dc3de89e0835b1a74103408d811a293c178835f011a293c178804b011a006c50d84ed04fa26441378373148a2f847f889ac811b1ef41788211009627ac3568f2d17c21ef431690cd1a4206b404684ad13c10a7e61a8ba7114e15245b38f7d0f1d084e3ba88a7114a22244368b1306c61e72108c2f120e6236c00d82110f7a278c4f4899713920c6408a82951f4646144bd80890ac22782108cbe105e101960e286390a221e2418387030c35012e178806501fe012a103c7890722144207fc0950d3a1b3c2ef82070cfd012e03288fd1a5a0bc40c4804b071e025435680a70f1e0e2c83989631e5a2f840c78139293631da025c065024e23f40c4829f003605140da8d2d05e20e1c17c89630ee605f44368c370e4a204c41c882b108e21c40258be1027200641c68c5508b63aac47d935506ca03fc109881d1021012e17c89630ee6165405885470d9a162c1088d9b0096154c07e84f887232f8434e90730bb62c1c1038d190721081e6098e91207d019617882070d3a2f8403290730bb62c1c3c48d191a36144411d8391acca0c36236868280cb0bc41038be10032006c186806513ea286c52289df135a10242768c35114e2d9c47d8c4d13210196178820717c20c347ca80191a5a006c3de807b022a511c178869d0d9e30e461a86230e2612b4032430d85e2081c134c30d0bbe1b3c34e902f1d02346c3c79191095657ec31c8268840f081c5278207288d0e3e5f08018840f0bc4103835f8d5a0cd631685d92d82320a186d447149d081e1038a4f288e081e17880651a5a006c1c385f511b6081c4fa8a1b148a271c52b89df09da0c3414b84d321160d7a103c637095a006c3de8207213227a408a89b117c2134c00c899712f60cd41834387a0e60bc21afc9910dea25ca19ac7bd0eea27a44d885950526204c7d1886712f61bd464543078a221e343c48b7d025a14fc2e985170a610b1e08885170a650ac66908500849b177c2334223914e2d94126421b875e0a6c68d851122ca086c049806881f7145c002407b8eee430a034d443277a3f4a00dc01b00d23a6c78a8d1900f6042402782bb0aea55b41e18131025a03ec27f85d11156067c2d085a3044611b4665868481f701a478a8e9b003601ec02782bb2ada0f0c09890ad00fa378c163809505860b8c00c8335186901ee03482f12b320a0a034c06900f603ec15d875b057608b417a4279867227a43ea8a2c845b36640928421172e128c1af40fb80d2006c2ba81eb2ada13fc06f84e1087a4d3c44083c3095a04b42eb407b85e20a0c07d807a80d308b403482bb060e0bd2034c22d1d2a006c03281eb2ada34641e1812d13fe15d4441856f0e922a6c25885d30b461d9c0348278845b02fc11682b105e90dfe39c801d18750ac600d80650a6a08b415d875b07ae0a5408485830ef20c6439c82b10e9e0074180c90d18750ac615d875b024908b600d80650e7208b4158847120e60c047ca88db058e21b41aac8392b010ac64f087d3140508b603281eb071615d400d8535063215bc1928e89045a0a54238830102b60b1c48682c3186a229c4528b67153a0ac4a328444864b1d24b2986eb15850c263638fe4860f1764356894f0c5a2e92176d03b114d05ae4ec8f5114a104963a4873a8197032c37081bf024a185a0b2c779148d03d607a81110da903ee17685030aea38a425685d702d605945be851f2d3e016c24a80fa80f715d427f807a860315d43c68c9b11990b7e2ec93a4858f15d41848788849701f404a40c18efa430a03dc4ad1f9a175c096878c80370c0403d801b05be092c06081ea8497019403dc3010aea07ac9fb824b06a9006e00d83010aea463c03d8065235224a41928f0127ee597474484811f9a20a418389e10fa60f441b8401b860215d4163801a864b0c9478040c18e960a64774857d07823c0445b848509023f347fc85d30b42168c5cb84b715fe3fec060918109bd0dc646d89d912da2c244e04369a7f627621aacee90afa0f0427f9612862b49544ad421b84364aac18a8008866b229454e9580865f295c52289c713be134c4c8432581420c262818cea858b0b144ec424b8142092a163cee9075e37a435b843f0f420b1c26f43079f9a13fc05f430592be0c944f0426f93ea0c8c4c8424b8872244203dc26f05fe01ec774857d060a4d4412581171fc6137a182c30100f63ba42be83c104de0a6417f80a1060a) (ReplayFast.packedGroup 6 0x6c47881e2803704d4000931900561ce4063815b00ca006c46d914f02ca271c5229619052e189461d41658f72006a032c57b00024c6410d806482b7000498c80672d36014c19787b9147e29444e089d909a6262a015c00117be00aa09ac135140500ae0158615149200ae020802b000238fc2ba806711b61ce4208815b02ca13fc0c087b91322391406e8a45197e26b20c0c10108ce488c83b819e82cb28243dc815b808200ac00a80011c7e15d403388db0e7229744ec89a7052a16547668c37015e2294080922304822732015c04b0056000471f857500ce236c39c80e7008200647ca8c3a80372704943801a8057012c01541358f722822025cbdf000100ae00a80010aea019c71f8041009600ac8a780190e721ee452289ad0c4a3d443d1404b9f2a006446d873914ba29444e089d9134e0f6c2ca8f5119e2439445281b70d8e14ba020c0010aea2092015c7b914ad006e52e89c113b20f6c1b84015800215d40338e3f096a16e45ef81eb049249e459385992c19000600080150082339444186ad026a006c839804b19ea0efc05f401b8056006c0a6404b802a01046728883026a1ab40158001003641cc67a83bf25190106015801b029a056c020804b0129056e015801b029a0594025815b0055012e0008015009659fc68c802b09d2006c3a485d90ade06ac59f8031025a174448286311b450596015801b029a01069b080148057005402580410056017627e80948057017401582ba824b532c333402b80960104015405d80ba00540258041017e07bc04a405d8082012c00085350212006c0a2817d00ba08e40c4811b8ef202d61498e3280bb010400a8001009604240dd93612cfe346402e804103120254020817d036a012c0dd801526c2258cb3f838b00020424060853502f2006c0a281ab167e046c11c80b50526153c62740b5a9360f440758839016a0a4c66887f50ffa2234422818106ca1b2c1188344808301044f58125032a1f540b24195802a012c6728883026a013c0008109003611c42a082731a3105960258109002a04946728883026a1ab40278041000214d418c87390036291c4de8a2f0ef20a4c9b08d1b19ea091443688a7186a188c38e8bd90c15049602089eb00822d4202ec6a30bb60234b4186e704760c32020c0150bb2010402e8ce48083010415d408ba076284a020c0150bb259fc020805d91061ab41c24041809615bc00a9361000259fc3a4826911ba04240608f950bb20c6400d81ab0d722cfc018812d297e229c61a86231b4617442e993e5089603bc30e91370c0d005600a8339002a006c0a6801505ea012c0208001002a0c6429a82bb009e1b5c3a7805d045a243461a88a50e72160c7a883d68083005402582790082005417a4041802a012c08480410ef2160a020c0150096000418c87390a6a0aec6cc86d7079e0104149886d06fe20e43118ba8808326c43ea89b8802b012c0208015005709a404a4015809601041258041031200ac04a80010032006c0a281b5009614d4084801512c60e343bc817d052608e400f856509c612fc3e1402b8082025402080010032012c084801b028a06d429a856f002a0f3c4b1838d12c606243bc817d0526049c11c886d186e1fd44ce856510722154415888d01163d9c63b8181032a095c01540418096000400d8319008211c413480e7024a4c1461a41258096000429a8041215a11ec744829511b6493a020c041024a056e00d9304824b0104000804b06320424092804f111e3e5406080e7249e30d2092c0410002012c29a83190e72042409290731f2a236c43688a706aa30d48bf86f513fd049618c873901ce017e61a88a52b2a059461b404180be13b400d89e300960054946804102b616b202fc04b00fa005446d8e8900023e542b783cf06321ce400d805f02b616b4180405f8a6a0c6439c805f13d227bc312855f0f45017e18c81e71f2a1f4c46d83711f46280c4c5850d0c7e017a036cbe12cba084200ac3250add0006000833900960054134800101290056000823906720004025810917c23c04b438dfd2cba1a1c093818904221de417c801506423f1200ac001009637f40c48be12d0e04243bc965d04220be405f817d036a258c4368839298604dc04a850d00965a1c6fe8be12cba084400a856e8003000400d814d022a2f8427680418fa6285200ac63f06860084a588c1c800301042ce8041024a01b400a829900961d2cb4382bb11ce0d3445886ad00020ab4848828903a21f043b88f8e80db0a64025874b2d0e006c1d783fb00da248c196853701c2300c89c4015824a0104b43826f05761ab400a426f80960a64b43801b075e0fec03684b312460cb40708536824b04944f587d5024a0104b438a2e824b0104025968705761f8409240418082012c1378279809e0aea137c04104de09e200ac04b1162366400a8b9684df010413782f105760b1417a804b045a2782162c26f00820aec8d58549058a1f54565830713060dbc17a430786461b92162c01b05890bc614c804b00360ebc1fd806d065509be13782830082012c09282f4858b28343ea89e2850746ac1d7829b00ca2df459081290b1109be15d804180962f840f3804104d209bc3e989ea84df012c5f081e7008209a452441e793d21f4c51f404180962f846fe965d04223a2446d8f010d0e1ce402087d30c4a))))) (q (q (q (ReplayFast.packedGroup 6 0x20942a4808b00ee2f7c4788dfd00da15d406081e31d12079c39c823f1bee27344538b1910da0a5c4da926b12b101dea798007003600044128af3089a042403b854101561574046813307720a74999803d011640d439b874905163aa4b1540ab800e022c000801b104a113408480770a8204bc07881b32542008c1dc803d2ce60bfc099933315e61a1c39c86a3038207b419089cd0232229c5b2886d05222c840c7844708be17b2046c72f0bf22c8203bc08b0036001ca79800100ee0ca457988251a3a091c1218d6f077240d439b87491a023aa4b15872f15ea0b3a045c0010036001c2268af3104a042419e80770116150402184290981022e000801b000e2094579833d08860fcc1fa800507d60ee422a8e1b02661cbc7bc94af1a4a252c66587a680ef000457988251d8a050202fc00117be0fc43a584d70f5252ec9ad843b0255001e02f8a49000e00045ef94f100bf006c0008007247a15245ef85ff0a6a40d439b805f07e2059426b8059029200441998023036601dc3e8896d142a309c31195d50afd01de1bd81b880bf006c003805f00021cdc2ff8bdf003a17643a49035247a042400c8077011a0fd42b4808b14a207444538c350c4644d430e853d17d1022e000801b000e17fc5ef90350e6e176403b808d07ea006400e808b186a1f441bd408d8e920424b3c962b0a7a490a045c01b021214d400080070bfe2f7c91e805f01d600744538b190e7215a4624808a80ef000400d8737000e17643a49035247a18cc6d18ce9000a05249318443006210cc0f98c0880bf1b8404640078036000429a873901560904003805f03de01dc46d8203175e3a2414a81eb047e21b445389cc83d7006c29a81ef0002017c003807704063a2414a80ab175e008c46d811904821ce454181eb164e120443688a7139a13a423082c2840707bc000801b00be001c3a583f10f5252ecb3c8bbc83df02ac02f80010036001c5de874b07e21ea424a85350642042453f8e3f190a05ae2688a2f142225a42a58c2680bf000400d8007177a1d2c1f887a9092a14d405582410e7222a481a908d000a00740a789cd09e622940b5801b0a6a02ac1208001115200744e688a716ca001c1f8908d0fa20d6a003c01b0002001c4548a490002006c00388a903de4c1402f41ef8002006c00388a90156046454181eb2ada2c9c15b84850902008c4ff84ff08c5001e003820d1491031627b8ff0800f006c29a80ab04820004084801d139a229c58c81c1018a1a1c63d8a831892001a062c32103de27045288779018907be12081ee83831d240008737206a042437085df1e4e159c82d80048157000400d80ab07e21d2c0b2969904c240dc0e0892722a255aa0b2c001177a1d2c1f887a901be59ec000833107e22ef43a587a9092a32146658df30122052422182f7185a10c4489868308f22c9a06fc00106622ef40e282f28157037c524801b0a6a037c4e0829300320004084873911521cdc0658a33003a3ebc528877910da3b3445380b3186a25b431182e3004202ac44d40df81be080ca78819502ca017e00d94f1032a039c00c853502121ce402f40cb8e92000439b903511521b846d685df122e3c9c31f80050196252a06fc0190036000439c8a831c7e080c48a80e71f2a236c10681eb0aea55b459382b7090a21b44538c3509d20b0c06f84e0841b1f4451782038032006c29a8001115204240f7c7d1003a1ce451689b91f8e18941498c3a8037006c12e41d18e7240ea0dcc965133e309c50640eb914e1ce44dc80eb146106ae9668dca830300041f2906a811f258418f899a809726e46c489648037012c0c0801b011e4bfa0cfc001041a09d40dc408f8302291452e80010e7210442ba80151c8a019c3bc808f132201044d680dd197d023e00081811c7e006c27481ef011d0606025818081e303c40004181800207440d5819f003613a40008575002a0604101816f06663e242eb848d259a147c02b801084134c7c1ac41818036067c27481ef0302102a101c7b92c6d06062ba84e90002060416141ef8aea00040dc878881e30cfc07841d19c7e06ae0e8801a833f067c0d541e7867e05bc07841ab803606ac0e8c7b91ed106ae2ba80150eea1ee4190801b09d200044e0963702de175c50184a7018e487434380c4833f06540cf416589d200049468165047d067e00d87b91ed215d427480010f1206e4b1b401b80022f7c00d413581123d445f6406580020194033401b803604d452741658372083209ac01b28dd00ae00085111049006e000801b026a00ac13a8a5d148a18944d680010e72295c3448165186a0bfc82980dd11b63f120b2c8a7114a2d947a88f7f13be00e44c8402b826a006c015819f0f72269c0b28240833f04d4015801b0f7200044d381ab04820c7c4198d1b040625b2015c195005505961268a028057587c015813500361ee40008a15134e29440cf8a030a9205941778333066225b41908c2683570bfc4d38241063e07144b68a03000218fc4748021041a082435f419f8002280c0b282ef052a0cc44ec8321139a262c1d488a7032620f43c74135800209d409a419584ea000209ac135003600643dc8a450c4a088c61a4135826a006c00c802b0002297450a8a3f1382269c149816504ea29420b2c7731f46262c8c28083011225b40b7910882b72a5461a401b8002) (ReplayFast.packedGroup 6 0xc006805f0116070404a408b821200cc0938139001a05f414980030392000401481890ef232fc75c81790c46025481a86d70e9205d202fc0330002017c036c17704b9017e01988fd027200340be800300be23f40c487730392049c1498cbf02f1017e019800d031206ec078817d028a04e43b980b4806700cc00085ff029a001c019808b00021ab402f88db001a3e5400c8003247a339459383bb090601b4048c6032d12182a019c001000e2cdc019408d82562912019c00701e2001c00680190006000400e803308fa013c7ca88db00a61d2481a86d702ea01b63118c3a80a745fc61d403380a6003400c800300da0dcc019406d8f76014e00e800d0032000c516898313723f1c4cf8d0f0dc900ce52289ad1322031450d400d8002003401982990652014c00080ff104a2bcc70d84870a81014e00083b925aa37e45d64033801a014c3568335012a014c00085ff001a014c3568335011a0004078800300da0fc491e8ce503aa2c9c24180330a7a3e1a046c6ad066a28ba045c00100062c1c6098d65164d01b63dd8a4e80bf35dc000405380020034036805307520f9447982a10302208c0a4833303be352c17e8d5b0866060c142822a80a7014c036805f00020034001808b07e21d2c91c8b37292614d46cc86dd22fe05aa045c0030116236c00e87bb148a26b475f899101ba3e8a045c8db003a28b44c1899f287e0c747d1406d80be00040068b37009e1a74821801d0006022c52289ad1d7e286c4c8837300da277a045c7bb13a2267c0018241003a1eec5168983141a18a4036c193053d017e000800d0272017c47e83f11b32025202fc053001a00040bb81890ee606ec02f896307ca23cc1508b37104603e40a281490a960ccc5c8813726a621ba02fc05303760034000817703121dcc16982951e3e2b1c4318871166e05140cb854b00da34ec3668b9101fa02da029c0f10019003e7a88c32801b0034092825c801b003c0068015800248f400d830b164e120c5de874b07e21ea424a800300be02442ec88f50065003e00d8003039200041908127001a2ef409281390326003c01481890bd621f426b8f51029e13cc4b1400f80022ef43a583f10f52125408481bb000607246428e3f211a13440a28917026e152c4b1831b052a2c7a006c01b011623f2001c001000608e413182371152037a001c00100062f7c000801500061ab43229031050e06e45c08b0480070054000800f001a000c50488a913fd003e00a800f0d920002007c0150002014c007807793fe1cdc6cc893f2d1d003e00a8003001e01dc000805308fa236c29a8b3702360074143865117022efc593808d025e40d439b8ea9000904be0978a10811b00040eb81b080a7046c00e800f002a000c0468077000228e44e38a57135a163c14987791026219c029956882370054001800f011a01dc00088fd062e062423e8b370ef2053404281d704f501de0278c4c80a7293c50481d7045d003e001801500020a1c198800f02ca293a007c001069a0fc41f084d6800700540019073002a000c5f0808d0b2a01dc46d80150002000c00687930236014c16182871f2a0aac31c800f036e186c6f286c70df6059c87291db079e12ac5938432801f3e5400c82c3019621b400792a480a7014c000400f907211644d94003802a000c046877500022cdc3dd800f141902360788014801f046c4dc80150f2602344cf82930006007400091851546075c1a4800f13f50236000828707720cf4596892b11d6361c0a38b7d001e05ea03bc003000200540468157002a023403b400f80020a1c3288b8103622c9c007411b800200540b28157002a046c0b2c00106620a1c31c800102ca2c9c35987010f110596401800081e303c40004157801a27fa08dc00300ef1eec51740038f26000400a8177024e06243b98157028a05940be8095000601dc09c829310262c947b6813700a705bc13584cc800702540be8145002a00040bb818903760c5c0a680030d8e38e40eb8053026e04e462f83a080070c5c04a8015000205dc0c48773000602c4141811b03ae08bc1b54165802a000419884c90129055e00a813d966e000200ac0010036005409e88fd247a0e7c1858b270906071c04a413d802a00045ef801b0115005600d80150129049600d800107720c2a08dc17d0272006403a40cb8eea074203dc01b0129005600a807b02ca097203dc01b002a0c5c000807b0312032c08d88fd02120c2c3bc8b27075205a40fe80848237006c00a808a8197006c0be81bb000205140a6808b11fa042468a811b0a69022e2df81ba80f70054065825c802b006c0008077115204e447e801506621d3482981c512c601ec14a808b0c7e119c12681010bc21fcc5f183cf259a186c24984950572055a00ac015011614340cf4015803605f403b8019000222a447e8139032a00a40c487f30ee601d400a85750b2a019c05840758ee604dc1498145047e02244368725211604944318835027a0f6c159823300e907462ca8ecc83731ab487f847f110504be4de812f12d1052600083a903c905060b383ef086904be04482931e3104ae3dd8a2c82330a4c778918481e316e435a8b7d06762f12075ca23086502ae31c87f519e22b340db85f1031e038a046c0010d9e1a7471c408b803602fa03bcd15000101b62a58e7e8037000400d8109000e)) (q (ReplayFast.packedGroup 6 0x1ec44d64007800e010202fc7b711f901060008214800f1d340038139009a01042ef86cf03590136143833102820d42020c0010312051409b812702e6008c05f8637095a010438d8713050a1b0c2428098808308fc363958d07de059c020851705ce33141ae404181120e6c5578854805704442b88fd506b9001e003900d1412006e00080158f62281a003c001000e4d8c5034011850e18e45f54007847e003c10480070022004e0008a63148a264452b8193159d004600782090002003c00880130f62290a009c001047e207c3d8898e8023000411f85b514860dd47f8898e800f000411f89ab134216d4003400f8c6e0a1c0e2833102823792003c209001e25d2001c04d0003001c00d8001024a098a000c00704c6000c00d800700022f7c00a8238800700ac0038739002604dc00d800300020104454903504720ccc1f884d702c60042020c263000d004e00387390026051409c81270006072418d82630006001c39c81c90326006c0bc872100020c2c0fb838b19763dfa009c0070e7204e400181c9024e064c00d832117ea00a40ca80070e7204e400181c906361c840dd80130212098a00dc0070056006c131402b846e001a00dc007000208e4006c3f11b31001e006800117be003400380410036017c00680071bfa04940018321005606243bc8029024e019403382f91f89019e00680070036017c092806512c600046fe88fd0fe6000c19081890052049c0f1818f0bd621f4443815c80bf00345f080068037001c0068be10035003e37288a716ca17a2003c05f000e04e40938001001a15d40338963000607240c98e3f0052003c0fb400780be000459b800680bf0004006827500bd01b658e8c7880bf017c00d812702720004006806d11fa22a403d406d803605e400181c91886062202fc001001a09d402f81270312051409c800303920034000808b11fa029c036831b0a31022e0068367000101b60c480030392000400680a700da41cc4b1406d83260a547a8882b18f2146202fc0f1001a000c000805f00da090405b808b132226244bf847d11521de420c808c816f000c02f806d048200340008a3d141e29143bc847d08e222a47ca808d89da014a045c00300be01b4120800d0002022c149808d14ae11f44548cfb0182014a046c2930ef20482045c00300da0904006808b0002286cb5989b4811718a403684ed1fe101b629a89ac80bf000400680030f261dd402f806d12ea25fc149897d095a25044aa816f127a143404688330af6346c2858b7d050a44f437c8ae1086501b602f82d30032022c4d08a3d141e01b44e99073001902d6511800502ce10c2036c00d07b628ec03689fd011b143405a406d801a000c4b3806d121a12b401d408b801a41cc006800100be022c0b782d300321dd47ca808d134a275c1ed80b709d228049dd94e30a1d02de79086e4811b0b4c7ca87750242023205ac00102de24f425686370a1e346c37d8f04811b266c4ca84ed09a5022e006808d20e6022a046c2d30032284c4d2896b075613ec5b388a70dc9022e1698f950eea04844cd8957132a13ec269405f801a000c000805f02de022c4bb8333221624f44be408b801a000402f816f011626ec199910b127a27f2045c00d0002017c0b78003011a0bfc120808a811b0034000816f011a13b44da8333221624f4946408d8c521b944538b65197a00040b789930666022e885893d1331017e3ba800d0006017c4ba897f12aa13ec044918520e6106202fc00304120034839805f147a284c4d289d712d618a427d8193052a30d45538c7880bf0034839877500be255c4b3895b052a048202fc00d20e6017c4d08a0f13a613ec09a406d852a13ec1768c3480bf000c104823f0c521b944538b6516320644819899b132a31c493580338aa6093c4528b990b2a0f4c3ab8212801b00cc006805f00022cdc092405f84ba04f4006c05f006601b405a88fd00060724006817d000202344b18095017e176431887df2c1234d401f8317029a40f404540b580020ee46728124811b01b43f0803280db00cc02f806d000205dc1dc830b04b9022e7a2813680db017c019800d000600040c4806d02120494579808b0ef22df418b814d22aa0212036c05f031223f412e877300be05140dd800d006603c4036854b0b220be4710405f800200cc1dc800d0006006c07888ed00da236c4128af319ca15245be801d22aa37dc046805f130625e44aa80918b1e3e7202fc003001a00cc00d80f1000223b4036805f07723394412854915e62df48aa8df7011a007446d8091016a0a5c0298d99079e3d1c269908b12cd02d64e9831519621b92048c0b51459023600e8977137626d456586e480bf000400d803325e2000400680330122006c03688ed0006017c4c187bb1321017e02f8a45138e295c26989de80bf017c04687bb016b28c426989d081234a84063929280db0004476828280bf1eec4dc4033801a000c00080190066072409c805f00da17fc59b808b03ee049c0bc830b12c6064c7bf838b18c501b601988fd00be06ec09e85be80bf0534019806d0212017c000923d000602d4185839f164e0eec04a8483012217643a4863102fe0c0a05ac033001a000c356920d0129022e00083a908fa0c2a036c033000201b401988fd028a04e4006817d052606ec0c4877304ba38cc078405f8066) (q (ReplayFast.packedGroup 6 0x2ac4f689c9018625ea055c063019602aa061c909162a3cc2055c73912fa280405589ca8043000400985350e7204f406b828d07ee05ac61a8a07000218fc01080c281af000c0008739000e018c295802d1f2a059443696051072035c4f98d091e3a06dc94d8f570a0601ec2fb849a81af018c7ca86391262035c0db80e2827b00040098007027a22a4146413d800204f42d68a06827b0004097ca07019713fc09740138002001c12f8265042a032c3d889ad00260a1c50484ff1269004e00984e9025e2822065c001042a099412f8739000e26ac531814900ce2714149814f0ea6281c09e80770a0a25c405980ca829f0004132821500ce1ce40a781571869053e00080031356343c4e24149800226ac10a826504be001c4c7814f103e13a4503812f8c6e12b409781491c760924121871b2b1a059c496414f8002053a0bcc74905d20ffc846416b800600040b58a5482ef22ec0bac0030ff905ae45388a510da3d44149821682d31b5c71c416580021b5c0088a0682bb32c40adc5951b11035e00089c5097208d416b4021800e0d2406b95bb0042139498780bd037a00120abca0700ee030a0a7c687140e052631b812f095a3c1471d413d99f20e9443d4135894a02de0b680b6825f18dc27f893d261a008cac684771a7a04ae13f8004802312b431b8712800f004404a8001000e08a4000801102e6001c13280f191520d3a075c00104510046000800704520004003801105190396000828c8023001c008901d00c90046454801080a70004132401180020994003c001000603ac00c801102e6051400381bb0aae04e4029804f00c200a44b1839901ca1e12075c001000e01ac00880bf00220514003814d012a000400181730376155c09c8127014e0424027920f0052258c1cc8b6f0f0a04dc45d8077105e24240e4407780ce03ac117406786621322008c077063200640338999048227fc0088025038a0d441f7922880ef019c4fe800700ce4a4c029804f011603c403b8125800201aa090c6390e921b5c1438d0d0e3612343d34067800e019c18c801905fe0484120831f0ca20a1c264805307e21d2c88b90d922d630044b44121800214d412f40678002019c50c80070f8e2832033c001000e0ff4000800700d6001c033811b80020f12053c00104bd019e003814d0c6e001c0f4873900a61b5c907811b00ce026405388a70dca1f1c4c1812112c9019e001800100ce3e8c4c7812181d642c208dc001052a0f1a029c00104be001e003805301290456000829505b904460018b5281d70a1c1a4819880a7001c508800713fe0004001811114861ce4075800702361f244f485351262090408a80528237000429a961d052a01844e94111800e27fc00380eb0222046c8bf89311851046e0758111000e046c08ac00109d2013c2568109047e1f2408a96a1210a011c5ed411b8a6a04242a88c270f9214d44b489eb023624c47f8898682371bd412041198f62293a088c001000e2932075c00701bf293c03ac7b100cb00045264007800e019403a80c580f602fa03ac06511fa04e4093800704c602fc03a817d018a1bd405f82630392064c367817d052612b431b87130d0e000c07540c58002000c149812702e600a43db8c37036a21f445a893d0a921e141c584cd1e06072203ac065017e098c80680010006019409c8127000e03140e4819302e600a40c480750156258c06f828f0fba002a07fc293127a152407ec003189d01d6000800305fe05cc03a81c903fe24f406f854912c60e647a8950a81d732943fa40df927a0ccc23983e508862612055cf5110562422032c00700ca01ec055808a818322a44f440ab8f9201ec45489e08133000c436407b8dae013c31b850d095a1fbc38d87130ece090c5ed85cc80cb000403d84ed01be026406f8065018202ac3d882e50812264461a8ba70326229c3c090d281bf000450380010156019406080df138a001c37a800100060a4c39c83751875037e000900d140d02ae27680650156030606f83188157030404c8001000603042da80650e72001c07580f10c7203f410a87b1050e0d2469589c719460f3c51182930156277a07ec7b104f903c62da890d02b503ae00386f50f62004a060c065000e0004060834701bf006402682408183000406086f5140d031619b80748183000452183751d3e3582047c001224101d6007834a800f00040018007021214d40278063047e01d40b98145026e00a44b1855101120e645bb878480eb0004003823f0dae013c29a8075141e286404785b5103e1f244bf89e310f627da03ac00302121b5c031804f0a6a019c3e48075005a3e54053895912ba21ec08c40a78006250203ac00300ce16d4104807512ce256c4aa8295208901d62a88b6f184e274c314897880cf0004001897113ba022414a9184800f000413180070032019c0b981270272051409b88fd02fa2a7c0da80750d9e029c0e482870c7238e438d8897094a05b405b955512c502de1d380ea814f00041498173032601b405f8551011901d60018293026e08fc014818900ea21b4845879b218d02663d88a44811b1b3c2ef8637095a34f4afd8a8904fe010c1ae816d28ee14fc07d408b8002281a033c00700020194033807b94361ec450c4067800601ec3d8897300ce271a03dc001000627144b8806785262502032c0011356) (ReplayFast.packedGroup 6 0x16540b5855102ea079203cc7b102ae07140a4817301fe022a03bc4ed0aa203f203ac0410026029c03a813b07de0134316807900ee34845f24079814e004c03a808f004208fc01d80bd025601e44d640bd847e035c3d880bd12c5035e11f8157002a066414a817f10a902f609c813716de0512047c04d02de0ccc09d805907de02f40a0843119520a14098847301ad008602080750026253c053802102ce023c08180e306ae0fa48ca852881c7004c053803b00ea00840818035011e0b0c07181f70026029c01d80750042023c081803503e5038e00980a700ea0084081808f006a043c09c80e311f9043e7ca82c303de00ea047c167129e18b42ec85030206023c53e84cd1eaa12a2047c50300ae00d43168027011e53f422884071b5e1f8c0d08876811f140c31685d915d2023c0a98414820718b40e14021814e004c03a8035129e18b42ec803b0042061c16181bb03fe465408686bd0aee05b46ad810f000a1c3ca3b858d19d2040c395874d09320e041e78205031204e409b820302f908164d689c712e6080e1499002831306243d88157052605ca0ffc1bb002601d401a80a70076061c161862d038607cc0fbc8fd039204dc4b1894d02f907ce7ca82c303df4d8c095819f0311070e2ec874d175647220ddc01300ea029cac6862d050e1c6c252800503863792071c96301c605f20c4c7b1029e421c0b94187ab1a18b412887290fc636bc6c9408f8c5a176404785d0821f10dc21983e5030d023e2bb8ae880f3277c4b98b6f143500ee053801300ea00ec0b588fd00f2023c1ee4079807604e40098075014e01e405f816b12c60e6414a8035028a043c2a4885d0375043e01a851711fa05ac0c487b70a8a06d203cc03b0272004c03a80a700f200ec05f4079ab1a05ac4b18079107223f431685d9198e05f408781bb826e06260f780408077004c03a80a700760104047c08f031204d606e83e9055200aa06ec62d2b1a03740b68134831318b42ec816f031203740dd85090bde0d720ddc517058e09c439490610c2d0376316958d01ba04d635e87130e2a12ac92940dd8a260e9c29f8388811f253c25a8505037604d416f9195058e288cac6800508de09fc0c3842e8077010401d89ad13be03740098075011e25cc504812b073200d47ef8a1a811f00ec00980a700ea07bc504403b811e01d4053803b0081049e04c88a68077004c3d881270292022c31685d9095a07bc0a7803b0e9a109c9b6800502ce145c2e9851306ba1af4782403b82e6067c01d41ef895a4eec49e85170a260d74ac687ea8377141425a862d1f1236bc28b8e5883134eec0b7893d0a2a145c1ae8277000901d652780750129060e0098181834e27fa09ac505096a129428a94770a721af4232842480431a6c0104127802602c601a808a80ef3b6c4778ea080d703d41a9846b05520812009c0b1002601ac11b802d047101ae1318013802604e40b580b100d601dc0c0806312c601e441c81270b5a02fa093c06312c61b5c0da8639005a05f485f8d0a80ef004c0358367016101ae00988fd016204e4093816b000e060402081bb00ce01dc0be8963052604d40358189026e078c0c187970cd501de009806700ee05f20f6ce8106ed01de009816b027201e441c810f026e02c4003807701c506de02d86d3123d038e1498639050e05ac03c83db10720b5c16c8ff3036e02bc09b80e30a0604fca148ddd0ab107ae1f28ccc8377032c05f41358d9e0a1c31c8e390e3604d444b418180260252058c0130272049c0b581bb014e04242a680eb024a013c01480b1046e08e4907806712c607241cc890916f20302058c115015b060443880ac8007000ca564047800602c2000c001008d00de000803683d300041a3408580060212056c001015901860008060803f000c00f41e780063b32005c003001507960018e1e83c7000c84541df800230ba0ebc0012669036600080d883ab00041fb41d180021b020e3c0031f39071600083cc838300041e441bd80020f1a0dcc001076506c600083ac835b0004967419f8002243a0ccc00127dd065e000926e832b00041ba419380023fba0c1c0030fe90606001881282ff000c61b417b800229520b9c001138905ae000817282cb00044f94157800226aa0a7c00112e105260008a18827b000452d412f800228da095c00114c503c6001852481af00041e540c98002290a061c0030ccd03060018784815700044c7401580022772009c0131476000400983c50026005429a8001075a000406c82bd0002000c0278a47149a16d439c917f130e3cc44428835291e27540308eb91379005600a8013023101ae266813f2329008636a87130e2a1294095401580022934009c0010026290c1fe87b10f92030452240138002004c00a80c904510056000801300fa099410a86cf004221ec00a82e480430004009807d04ca085400380cb26c6004c03e80070002099409782148027000400981090a6a0084114806b241e0f1c055812100ce01dc1e4801d01221f1c03c821d10c6012a048c001000628dc0488970815700040108229002601ac90783c70a6a02ac3e38a310186260a055c001002614d4010822900d6483c1e38295131e000400184031f4500860098021015603c43a486d700c618e401688a91b321e9c46e85a326f102ae01087c9002614d400380f100c6)))) (q (q (ReplayFast.packedGroup 6 0x559402b936280a3001c02480030c5a03a42ec894f23a2010c051829d022e03fc71d816d2c120144399904d0b9503fe003804900be000c4a791d10c5a03a402180a3053a015c05340db8c5a17643018f3901b5015e00380c10c5a17643a4840d001a015a071c0070652038c1f7843081c7001c3a6862d0bb247445f387130db2005cac6403b8182009c31681f50075036e31685d90c0603a42e5851702ce038ca5c80428183001c31685d90c3d015e0e7805709b225249b640038006017c03ec7c913c1000e02f800300ef1f145014003800e000c07f810900fa16d402f80490112243403b84cf2d6604149468c35114e2d9458c8b350242154426280c101060e2c06d82ce8243284c507897f09a626d2044c8a90241000e00380ff00be012439c812705c604b409c8089058630d445381b90f8a000c09dc32907e205c426d82588273049c075412d80be049c17180ff00921ce407584cf011200841618c35114e06e43e28002824f03fc03e805f009203b44868127186a229c5b285b5025904c61e7858d241104b648681f881db001c02a8168800b001c19f8de702de09fc142853f086200140a8851701da09c404e937e824f001c00e88cb0585036e0c78a01187a27f203ec04900fa036c027804081b7036c024807d80a601f410f41158f6207c206dc04901b603fa087c41b165d041602f89ca8207582400340ff80be4d8a07bc6cf1c71017e02f834f0092017c07b88a9043d03de02f805281e7001c1588cee81df001c280819b182d02a63a682a280bf001c0248637015212b402f80ef009e1b5c2d680450fde004438d847500f61d9c91882431b9210140a38bdb05cd03be02f804081d3001c2ec95a481c70d7428b8104817b158c003405f815201244548007015201240658739017a031c11f87b113be25cc50d89c7052e017c52280e301ae15443ed885510b203a445d80c081d30a5c54e88531fe60d8429340d7800e18dc2ec95a52b52010c28980d681c71e0407e405f800e0a5c02f8a5709a626440f1833d10f60a1c1e7906d2b19017e0658a1b011a102402f40d7800e18dc2ec95a52b52010c0b680cb0ae214fcac6800504fe1fb2068c6372b1a396469e819304fe0a140218005090a34e2067c00710f60e9459640cb800e032c02a8db4817b02a4024800f013e032c11f80bb0f62264450d8a4506e61b9481188a68177001c194893280df001c31b82990652348404f874d00de0b242279611130902a60928007003a02a406387c7037a07044b2821d038d02a602480a7001a049200bc017089d027e003829901761352047c007018e02e448e4049809206c2044c0070a06028419f816f2c1203dc0d280268063001c21e80a10a0e3d04270811716c200c414e4079a6d22dea036c17116f6001c0508bf31b1901361f892db16f501260248064803f02cc00f40499852001c02680df02121ce4208891900da27544ff8079023616ccb5981a7047e25a44c389bd14220a5c0598099100e20e4431825505b62a8402481dd102a033c068808702bd01e60038019018d01b602680df023627fc08481a71422017e2a88ba6809b036406f805f000e037c39c89d502365acc4de82970132229c4ff804d1869017e8bf89ff1262046a02ecc35052e049a026c0c7081500f6003803f007a05b41db814a8077001c194909f204d006600383290c860a642458396800f006400380e480430fc453c40198076008445480188077001c0294021800e03aa00cc0070361004e16382fb0009001e0098021000e07a400c81b504da1b5c02f401980260c64003c03b0042004c00c804d06b2001c98f85b10271001e0098019004200ec02682ff011e05bc00392650196140c09f802701ee076404f958d000a010c25282851f32175c018941e80770494009801900420034053402180260fe4010803b00265acc00c402180260fe40108013007614d402e824101290176009801905fe0fc40308287222e10d40cb812d03ae12a402e8ded0e0d00860928095004227fa02ec287177a07ec07485aa8043004c00c803b0a6a0904003831f004100ee04a89a3014e004c18f8241063225a41438013003234ac266816f259a115c2528645000e140c89e85d700621c62010c9690ca2082a009c013004200ec39a8b9f046e00ee010801309fa00ea022c6d70b5a12b407787ef246100ee06c8021002601740108013017a008400984fd015200ec01085350212035c0228079047e28444de8969130e154414980890166309c03681db03c2425203cc0f313fe05bc256850d127a421401884530865011606b80a9004214d4084801312620114946807901e634aa06bc1830151011616a864507d612ec1ab91950e5601143cf846e817b13f403240a98042004c27e811a80ef1f1c4fd40758166079a01dc0210a6a013c084806100ea00ec0b581150052258c0a283990aa205dc060403b80421d2c0098b9f004201d429a80650212018401d8077047e01e69e689d480ef2ef4199816f10b501d603b809500ee01d403240778026100401040758026060401dc7c7145d0086131804100f226b401d802100ea271c50d812b052601dc47e407980ea008401d8079017a05ac09c8137028a02a40be40bd847e06243d887990292053c0b98bcd10c62c640cc407980ea00ec01080a700f204e40a2817d0526) (ReplayFast.packedGroup 6 0x424154805f02a20fac0bf90e100e601f400e80eb04b64354103401d80fa000c1f5817f041e054400c818100c237dc00e8c35114a2e6402580c30d8e48c411080708187229c44480c3148d012e3e38019043a012a00ec00307d605fc00c84e9058600741ef84bb047a1f620c0c04f0361007e00f811901b2000c00c82a900be00cc0a893bd00d9023e0478287016a05b444b81b6824f0f9c112817e803f0364001805f006606040cf8127032d006600c801f01c9001e152800680d301a4003418b8316001a0d0c589000d02060408006833f0a04003419b84a6001a0ccc92b000d065e0d78006831f13bc0034189957e001a0c3c51d000d06164a480068307232c003418191c6001a0bfc8c9000d05de707800682eb0a74003417182e2001a0b4c219000d058e100800682bf155400341598dd2001a0abcca7000d054e92e8006812f025c00341519662001a0a5cfff000d051e5c380068283125c003413fac6a001a09dd565000d015602a800682730b84003412d857e001a093d3c7000d048620b8006823b48fc003411b9e1a001a08ac4cb000d04469588006821f2c840034105a4f6001a06acd8d000d034e6c58006819b40f400340c7a192001a05cd0a1000d02be7e980068147354400340a19636001a04ecb93000d02465bd8006811f2cb400340898652001a041c3b7000d01f6051800680f302840034077950e001a039c2cf000d01be168800680db0b2c003405f8746001a026c3b5000d00ee0d18006806f06a40034033867a001a018c33f000d007e00f80030062018c00c80d880630064092401b800e428466e401386ba001c14d80f50036004a00fc0190081004e28080d3002611a43f8401b800e03d411394530bc6428434f81588033001c001829b07460cfc00c8743059900660018019003e006c003833f0746042459883eb1192438412d82d1085a02740b1859a803f001c00180190746006c1f5875d01d5006e0298019800e000c00f801903a600c400d80cc8063001c001801903a6007c05386970f623af200fc01f0116001c063809f00c9007e00380030032074c93d83a3003e009c4868031186a229c58c80a71bce045402f4031800e000c93d928c803f001c00181d3018e006e34b80a68033001c001833f074622bc0538015800e0a1c1d18b3107d65002001c003002a006418280070006006400a801b014a1a6423a806e803300540728003002a0064039807d0006005400c801f003616b40484019803200c40018015058100c600a80e5002a1bd409240198032005407240198032005400d801f006e039200fc0150249006600d89ff000e1b5c08e40158036007c00180191bee026400a96b300610056001801f003202643e3801480631f140824019800e007c001810f003e006c48e801901d500868fb8a488033007c00d891d004200c400c803b13fd00c60038021003e006c00182ff014200c48f2931d00f2001a010c007003e006c0848003006603345bd891d004202bc0978149038a152c667842a8067007c00d800300662474047931c8067007c001804d0f8e00ca026c0eb000e006c5bd801d02e20fc4026801f0212000c17f804f03be046c0e58d8d010603543e38431141a0e2c088404d800e007c00d8021018e4c74001402180da001a00fc01b003e000c026802111520d0200fc003009a008404987c7003d013600380b90116001c05c8077000e02e400d808913fd0086003801b05320084026849703610136003801b0e96000c17f804c8037006c029410f818e4c72082c96d064e262a00dc041020a006c0018ebd0f620332082c01b01be000c17f80a701fe58643d8809281ff001c14386390172232c69588af23a212ac1f187012b1a055413840fb98de001a066c0ab062205ca049c1730626053a02cc007037e37d200dc041000e037c00182ff014e019c14c801b008a06ac36c8c9f00060bfc9b4800702de019c0498ca88037037c001806700361ec404c4017800e1d3480680d100b2005a00dc0df013e006a04cc0ab064e053a048d431130d01ce0b28323015501be8fd89ea80bf001c465827f050a01241ae800529da09c202ec0070a3a05bc93280490ba614241ae91d1050a379a024c51501f501164c8832712e500ce4c183111371007e4dc831312c900564c1832712c9000e0248003002a00cc00f80e501d601140454051800e0cf455f4045800e04f439c808f029e13d40228073015603fc315805d02e5011639c81d5186a229c452809917320a5c0288172803f00cc0018049002a022c39c805f02ca049402285ad00f602f40a7801f02e5017e003800d02e6031c0a784f51152024408440338006022c0038003014e04ac0208053002a012406581c5006603042aa80bb0156053c06b894d02e500ce003800300a60104053804902561eec00a803302e6067c063829703c6053a019c0c9019607140a48739001e027c80680ab032a053c0bd86e5114e22b45b28b1916be0644638926b0066001c2a4809f029e003c3a680cb038a052431b802f0ae2021c08f958d019a34f4057810f00dd015e003862d081a030402b920d2aca068c0c286bd0d5e2e32028c00705320084003810916f603fc057842b025d000e024800300a2010427e834e80a3017c028807681ff04ec003409b8136001a028c0070006017c024862d00a2)) (q (ReplayFast.packedGroup 6 0x243118013004203a42ec80150006022cad48043006a0064907812b005e007c3dd812f02da017c00e82e7026604a40ba80ae803b00840048623002603a42ec80150006028c04595a90086017c00e8035241e04ac01787bb025e058c0b68d5b0552356428f917915ba107c860401b80420024311801301d2176400a8003011656a4021805f241e04ac3dd812f02c63a8c1df803b083e041c00d4021802a000c009920f00be00240ca8045011500760018013241e0024311801d01e6023c04380a6803b000c009920f00be00540048195003a011401c40158042039400a80250032004c00182a900be00cca078151277a05d403f403380a60086012801309fa010401080130006483c9b140218026000c010920f006d00860048623004a004c07485d92b52010c00180b90066008400c81cd02c500de0048623004a004c07485d92b52010c00180b90066005400c812d055200dc05384ad02da356c3d88973138e286c2a880b3009600ec0ba810f0ff251dc4508854809700243118025002603a42ec95a90086000c05c803300420aa408381cf070645e451140378012188c012801301d21764ad48043002a006401080230006021c08581b300aa01da019c02500260054001802f00c2010200ac0030552004c0128009004200d42bf894f0172188c00a8175022e503c9b140258042004c00480030642030c01080090f620dca010c0130032000c0258021006e04e40508025090a02e4069805903a201a2010c05100960024171805b00ca0394019802080cb004c0bc800280b7012c0288013000604640724059800600dc00981390142121406982a903120024311819d012d00960018037002604e4050848501a6006401a802503350146029804b8026000c061804100964d8a01cc0090c4600cc00c8025023a004c02c800300be01c400c803301de000c00980590072017c15480f501ee01ac44b8dd501f5012e001801300be011606780a68043000c02f80190552027403693bd03410076025801380ca007461480df0012008402789ff0006004c31180190552017c0a883eb02fe01149de807302ea04440708d1f04fe504c69e8c02808b006400181a71a9601ba00ec0130006028c06c401580fa056435e813e8027036400489ff22fe039c00180df12620052004c01d01ca011400484fd002500760048003008a483c0a3400980ca30a400180450026006402f815107d605fc0048051003a4ef40ba811100b6347c11f87ad186a1634a35405b8026000c051804507d605fc02d825b00be049c15380928013004c00180a3008a0fac0bf805b04b6054402f81090126435421981230012045c04d81111c762364021409381d6016e001804507d605fc0a8805f00260064154804f01264ef40ba80730222347c07087ad00b609fc6ad8c030b8602dc35e93ca81270114027800307d605fc0a881090026006403781230286352c35e8009030a099c115809b022101be02f82a90866356c1428d6701c201cc03e8dea808b014c0098045013201bc0588019029e052427d8093186a22945cc8041003205cc0a7812b02b6052400c814f010e06b45e640b180de0264009802f008102660228013016201ba047c0030146017c01a8019055218b44a7801f01d2010c03e810d02ea01cc300811709ba137c2bb816080df0194022c0130032000c3d8804100a6029c051804500de286c97f8c35114e2c6452787db010f006409a800280df069c50440518032000c051801d1bed00be001805f00321d340448177018e167a00fc2a900a23b6c31686cf0932186a00ec00300be0064472817680270074009801f01ca03ac4548064803f006400e814f022a052427d8003002601840498c35114a2e640b9810924aa0194031812e80270104029801d0026007c0958019029e04540a484fb0192029c017806f0156026437288a51732021c0908172810f007400c815b029d01be00e800300be033c045402f8b6600740bd8019029e04540a484fb019201bc0898173012602ac61a88a7115a2d945af8c7103222c6400c814f029213ec935802f023e021c64740138026014a037c00300be00e403740138006017c00e812b0032053c08a814909f603240538013011e0484055809902e60574372408f824e017c019808e8243000c02f806f07ca0662009c2a901ea377c0094115803a045409e81210fa60592090c115003e04840a3c8a901d5048602981158006007c08a812100c60492090c041022b007c00e8003241e048400e811502550486065808a822b00743dd812e803f019400ec003003e007408a834f01d60fac2b7411980be0aa4019818b028e319208ac01f003a000c061c063241e049200fc01f0f62291405380530082007400c80c3047e044c4c8804525821b92015c3e90055044e001805f00320aa431c818f00660a1c0c98069200202d409086d907c5030e3d88041014e014c00e80cb1411007e0018041014e014c3d8801d0032177c36782e51d0201140098081003e08fc50d96011869007e740801f032e01f444b4081856a0aba037c019000648840f58089277a438403740718226045202ac4771445012e001805f00aa063a00fce810102213c511819700fa07b200ec01d003e046406c800300320aa402f815107d64ef40bf90e100e500763e489eb003e04640c085b50006) (q (ReplayFast.packedGroup 5 0xe00180bf0012000c47e80050b2a004c0a28551001a002c0be8001002a057c008400580060034005817d0026001c00a80010182072431680e906ba003c01380db0d7a020c0b6800505ce04dc2b8858d1e8a03744b1400f800e000400a815f01ad003600180010026005411f815f017d002e0038015000218b40098101017602240c3813b007a1af42e5816701c5001e00a800109fa029a000c0090006004c0a280150032154400081b5000e003c006804f00c600a44b1839317fa002a007c003000e004c00a823f018a00360008040800f0494000c003002a003c000836d11f9000600180bf0006002400c8595000e00340be8013028a15440008011826e333c5e640018012000c008800f095a005400c8007001a08e400981450aa200c449e8001031a03f45ed82f9130a017c05a40118012000c00a863700321654003800f001a05f400981450aa21b3c43d8d3d039209fc0088137179a2534431896310d6020407881cf01f245e451180768023005436780110d4218dc08195fb0199001e001800f001a004c00c801509d208fc018816f017e3f6c31b93bb00f600042c688fd000e2f6c72c801102aa1b1c218805f008d001e0018013002a08fc018800f017e12b4274816f1fb6063403d93bb0c6e03fc00680190d9e001cafd84a102a5003e0048003001a08e400981450032154400a814d014e483c17c80fc801b000c05f800d002a02f402085ad0249003600180bf002a18dc04f800d1a42029c00b800f004500660848041000602fc001801d026e004c00c801b02fa042447e8015011a007c0e4802302060c3c068802b12c60be41ed81e2803f006400a808d003a004c067887b1b6a0134ac68bdb0ae100760018019017e00c425693bb127a0634024401b80060054044801900ba019c0548023002e02fa00cc109014d004e001851b0006006c0be8019002a004c09b801d036a029400f806312c60be41e881e2803f049400ec003003605f400c8013026e005490780ed05f20724187801d01960b0c0f181310109007600180130036005400c920f05f2000c0be813704720c5c0fe807480370064009801b002a00b4092401b802a050404881710112072c08d40198082000c0538015019602fa009c0030032005406280130249006602080138306041400c801b0472004a00dc183014d006603c801502021d340ab814b00ce0354688804d218a489200ac0030129004e00182f90159001e09384ad00be0aa401896a1277602d400084950922001c6d9803f02d100260b580038006002400a8013027a075431580ab01460392009c0030036004c03180190249006e02080198036) (ReplayFast.packedGroup 1 0x8015000a22a40014001800203aa002c00101c9000e0298001802a000427e8041002a0004003800b0006015c3a48fa705d5))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477972 : (runProg 6 (evenMask 217) (s2477972,get4 s2477972 0) p2477972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477972 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,(R Z4108 u36 36),Z994,Z994⟩,Z1578,Z2586⟩,⟨⟨Z417,Z3778,Z417,Z417⟩,Z1200,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨Z607,Z3964,Z607,Z607⟩,Z1376,Z2261,Z2886⟩,⟨⟨(R u65 Z828 65),Z4039,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1476 u125 125),Z2376,(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z187,Z3510,Z187,Z187⟩,⟨Z1041,(R Z4134 u51 51),Z1041,Z1041⟩,Z1619,(R Z2646 u99 99)⟩,⟨⟨Z463,Z3841,Z463,Z463⟩,(R u121 Z1255 121),Z2042,Z2783⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,(R (R Z2297 u37 37) u41 41),(R u57 Z2922 57)⟩,⟨⟨Z878,Z4056,Z878,Z878⟩,Z1505,Z2416,Z3255⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z4150,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1741 u97 97),Z2684⟩,⟨⟨(R Z522 u107 107),Z3882,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1306,(R (R (R Z2138 u34 34) u41 41) u58 58),Z2803⟩,⟨⟨Z709,Z4005,Z709,Z709⟩,Z1414,(R Z2325 u125 125),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z929,Z4073,Z929,Z929⟩,Z1526,Z2468,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1850 u99 99),Z2700⟩,⟨⟨Z565,(R Z3928 u51 51),Z565,Z565⟩,Z1349,(R Z2169 u122 122),Z2843⟩,⟨⟨Z769,Z4021,Z769,Z769⟩,Z1431,Z2356,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z967,(R Z4090 u36 36),Z967,Z967⟩,Z1552,(R u121 Z2529 121),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,(R Z4112 u36 36),Z1001,Z1001⟩,Z1583,(R Z2592 u122 122)⟩,⟨⟨Z437,Z3803,Z437,Z437⟩,Z1210,Z1952,Z2754⟩,⟨⟨Z613,Z3972,Z613,Z613⟩,Z1380,Z2265,Z2892⟩,⟨⟨(R u65 Z835 65),Z4043,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1480 u125 125),Z2380,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3548,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),Z4138,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2662⟩,⟨⟨Z471,Z3861,Z471,Z471⟩,(R u121 Z1261 121),Z2049,Z2787⟩,⟨⟨(R u70 Z668 70),(R Z3991 u36 36),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,(R (R Z2302 u37 37) u41 41),(R u121 Z2937 121)⟩,⟨⟨Z886,Z4060,Z886,Z886⟩,Z1511,(R Z2429 u107 107),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3602,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,⟨(R u70 Z1103 70),(R Z4154 u51 51),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1745,Z2688⟩,⟨⟨Z527,Z3902,Z527,Z527⟩,(R Z1317 u122 122),Z2145,Z2808⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,Z2329,(R u121 Z3036 121)⟩,⟨⟨Z937,Z4077,Z937,Z937⟩,Z1531,Z2476,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),Z1886,(R (R Z2726 u37 37) u49 49)⟩,⟨⟨Z569,Z3936,Z569,Z569⟩,Z1355,Z2223,Z2847⟩,⟨⟨Z777,(R Z4026 u51 51),Z777,Z777⟩,Z1452,Z2360,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z976,Z4095,Z976,Z976⟩,Z1563,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3445,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,(R Z4117 u51 51),Z1013,Z1013⟩,Z1587,Z2625⟩,⟨⟨Z448,Z3827,Z448,Z448⟩,Z1216,(R u71 Z1999 71),Z2760⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,Z1384,Z2269,Z2904⟩,⟨⟨Z858,Z4047,Z858,Z858⟩,Z1484,Z2385,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3568,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z4142,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1636 u128 128),Z2676⟩,⟨⟨(R u43 Z481 43),Z3866,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1291 u58 58),Z2060,Z2792⟩,⟨⟨(R u70 Z676 70),Z3997,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2307,(R u121 Z2944 121)⟩,⟨⟨Z895,Z4064,Z895,Z895⟩,Z1516,(R Z2434 u107 107),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4158,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1839,Z2692⟩,⟨⟨Z552,Z3910,Z552,Z552⟩,(R Z1321 u122 122),Z2156,Z2834⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1422,Z2335,Z3052⟩,⟨⟨Z947,Z4082,Z947,Z947⟩,Z1535,(R Z2484 u128 128),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3739,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R (R Z1903 u69 69) u97 97),Z2733⟩,⟨⟨Z576,Z3946,Z576,Z576⟩,Z1366,(R u43 Z2229 43),Z2854⟩,⟨⟨Z786,Z4030,Z786,Z786⟩,Z1457,Z2365,(R u57 Z3112 57)⟩,⟨⟨Z981,Z4099,Z981,Z981⟩,Z1567,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3491,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,Z1614,Z2642⟩,⟨⟨Z454,Z3835,Z454,Z454⟩,(R u121 Z1246 121),Z2011,Z2770⟩,⟨⟨(R Z631 u69 69),Z3983,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,(R Z2273 u107 107),(R Z2909 u128 128)⟩,⟨⟨Z872,(R Z4051 u36 36),Z872,Z872⟩,Z1488,(R u43 Z2401 43),(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3574,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1089 70),Z4146,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2680⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,(R Z1295 u58 58),(R u121 Z2109 121),Z2797⟩,⟨⟨(R u7 Z695 7),Z4001,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1410,Z2315,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z4069,(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1520,Z2462,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3710,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4162,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1846 u99 99),Z2696⟩,⟨⟨Z560,Z3918,Z560,Z560⟩,Z1345,Z2165,Z2838⟩,⟨⟨Z739,Z4017,Z739,Z739⟩,Z1426,Z2342,Z3087⟩,⟨⟨Z954,Z4086,Z954,Z954⟩,Z1541,(R u121 Z2516 121),Z3320⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3760,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1193,(R u70 Z1940 70),Z2742⟩,⟨⟨Z580,Z3954,Z580,Z580⟩,Z1372,Z2236,Z2858⟩,⟨⟨Z791,Z4034,Z791,Z791⟩,Z1465,Z2369,(R u57 Z3122 57)⟩,⟨⟨Z986,(R Z4104 u36 36),Z986,Z986⟩,Z1572,Z2574,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z4109 u36 36),Z998,Z998⟩,Z1579,(R Z2588 u122 122)⟩,⟨⟨Z421,Z3780,Z421,Z421⟩,Z1202,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨⟨Z609,Z3966,Z609,Z609⟩,Z1377,Z2262,Z2888⟩,⟨⟨(R u65 Z830 65),Z4040,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1477 u125 125),Z2377,(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z188,Z3512,Z188,Z188⟩,⟨Z1043,Z4135,Z1043,Z1043⟩,Z1621,Z2647⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,(R u121 Z1257 121),Z2043,Z2784⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1393,(R Z2299 u41 41),(R u57 Z2925 57)⟩,⟨⟨Z880,(R Z4057 u51 51),Z880,Z880⟩,Z1508,Z2418,Z3256⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4151,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1742 u97 97),Z2685⟩,⟨⟨(R Z524 u107 107),Z3883,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1307,(R (R Z2140 u41 41) u58 58),Z2804⟩,⟨⟨(R u71 Z714 71),Z4006,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R Z2326 u125 125),(R u121 Z3026 121)⟩,⟨⟨Z931,Z4074,Z931,Z931⟩,Z1528,Z2470,(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1851,Z2704⟩,⟨⟨Z566,Z3930,Z566,Z566⟩,Z1350,(R u43 Z2177 43),Z2844⟩,⟨⟨Z771,Z4023,Z771,Z771⟩,Z1439,Z2357,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z972,Z4091,Z972,Z972⟩,Z1553,(R u121 Z2532 121),Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3437,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,Z1584,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3805,Z440,Z440⟩,Z1212,(R u71 Z1988 71),Z2755⟩,⟨⟨Z616,Z3974,Z616,Z616⟩,Z1381,Z2266,Z2895⟩,⟨⟨(R u65 Z837 65),Z4044,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1481,Z2381,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3563,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1053 u69 69),Z4139,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1630,Z2665⟩,⟨⟨Z472,Z3862,Z472,Z472⟩,Z1263,Z2051,Z2788⟩,⟨⟨(R u70 Z670 70),(R Z3992 u36 36),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2303,(R u121 Z2938 121)⟩,⟨⟨Z889,Z4061,Z889,Z889⟩,Z1512,(R Z2430 u107 107),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3613,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,(R Z4155 u51 51),Z1105,Z1105⟩,Z1836,Z2689⟩,⟨⟨Z532,Z3904,Z532,Z532⟩,(R Z1318 u122 122),Z2147,Z2810⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,Z2330,(R u121 Z3038 121)⟩,⟨⟨Z939,(R Z4078 u36 36),Z939,Z939⟩,Z1532,Z2479,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3733,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),Z1892,Z2727⟩,⟨⟨Z570,Z3938,Z570,Z570⟩,Z1356,(R u43 Z2224 43),Z2849⟩,⟨⟨Z778,Z4027,Z778,Z778⟩,Z1454,Z2361,(R u57 Z3106 57)⟩,⟨⟨Z977,(R Z4096 u51 51),Z977,Z977⟩,Z1564,(R (R Z2563 u49 49) u58 58),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3467,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,Z4118,Z1019,Z1019⟩,Z1590,Z2627⟩,⟨⟨Z450,Z3828,Z450,Z450⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2761⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1385,(R Z2270 u107 107),(R Z2906 u128 128)⟩,⟨⟨Z860,Z4048,Z860,Z860⟩,Z1485,(R u43 Z2388 43),Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3569,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1065 6),Z4143,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1637 u128 128),Z2677⟩,⟨⟨(R u43 Z484 43),Z3868,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1292 u58 58),Z2061,Z2793⟩,⟨⟨(R u70 Z677 70),Z3998,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,Z2309,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z896,(R Z4065 u36 36),Z896,Z896⟩,Z1517,Z2435,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4159,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1841,Z2693⟩,⟨⟨Z553,Z3912,Z553,Z553⟩,Z1322,Z2158,Z2835⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1423,Z2336,(R u64 Z3069 64)⟩,⟨⟨Z949,Z4083,Z949,Z949⟩,Z1537,(R Z2485 u128 128),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3741,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1181,(R (R Z1904 u69 69) u97 97),Z2736⟩,⟨⟨Z577,Z3948,Z577,Z577⟩,Z1369,(R u43 Z2230 43),Z2855⟩,⟨⟨Z787,Z4031,Z787,Z787⟩,Z1459,Z2366,(R u57 Z3116 57)⟩,⟨⟨Z982,Z4100,Z982,Z982⟩,Z1569,Z2568,Z3376⟩⟩⟩,⟨⟨⟨⟨Z141,Z3498,Z141,Z141⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,Z1615,(R Z2643 u99 99)⟩,⟨⟨Z457,Z3837,Z457,Z457⟩,(R u121 Z1249 121),Z2038,Z2780⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1389,(R Z2274 u107 107),(R Z2910 u128 128)⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,Z1492,Z2410,Z3231⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3575,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1091 70),(R Z4147 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,Z2681⟩,⟨⟨Z503,Z3876,Z503,Z503⟩,Z1296,(R (R Z2112 u97 97) u107 107),Z2800⟩,⟨⟨(R u7 Z697 7),Z4002,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1411,Z2317,(R u57 Z3003 57)⟩,⟨⟨Z925,Z4070,Z925,Z925⟩,Z1522,Z2463,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3712,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1847 u99 99),Z2697⟩,⟨⟨Z561,Z3922,Z561,Z561⟩,Z1346,(R Z2166 u122 122),Z2839⟩,⟨⟨Z745,Z4018,Z745,Z745⟩,Z1427,Z2346,Z3088⟩,⟨⟨Z955,Z4087,Z955,Z955⟩,Z1547,(R u121 Z2519 121),Z3331⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3763,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1194,(R u70 Z1941 70),Z2745⟩,⟨⟨Z590,(R Z3956 u36 36),Z590,Z590⟩,Z1373,Z2239,Z2859⟩,⟨⟨(R u65 Z821 65),Z4035,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1466,Z2371,(R u57 Z3123 57)⟩,⟨⟨Z988,(R Z4105 u36 36),Z988,Z988⟩,Z1573,Z2579,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z4110 u36 36),Z999,Z999⟩,Z1581,(R Z2589 u122 122)⟩,⟨⟨Z433,Z3783,Z433,Z433⟩,Z1204,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨Z610,(R Z3968 u51 51),Z610,Z610⟩,Z1378,Z2263,Z2889⟩,⟨⟨(R u65 Z832 65),Z4041,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1478 u125 125),Z2378,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨Z1045,Z4136,Z1045,Z1045⟩,Z1624,Z2658⟩,⟨⟨Z468,Z3858,Z468,Z468⟩,(R u121 Z1258 121),Z2045,Z2785⟩,⟨⟨(R u70 Z664 70),Z3989,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1394,(R Z2300 u37 37),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨Z882,Z4058,Z882,Z882⟩,Z1509,Z2422,Z3257⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4152,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1743 u97 97),Z2686⟩,⟨⟨(R Z525 u107 107),Z3898,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1309,(R (R (R Z2141 u34 34) u41 41) u58 58),Z2805⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R Z2327 u125 125),(R u121 Z3027 121)⟩,⟨⟨Z933,Z4075,Z933,Z933⟩,Z1529,Z2472,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z1880,(R (R Z2721 u37 37) u49 49)⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,Z1353,(R u43 (R u35 Z2179 35) 43),Z2845⟩,⟨⟨Z772,Z4024,Z772,Z772⟩,Z1450,Z2358,(R Z3102 u122 122)⟩,⟨⟨Z974,Z4093,Z974,Z974⟩,Z1561,(R Z2537 u97 97),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3439,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,Z1585,Z2621⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3806,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1213,(R u71 Z1993 71),Z2758⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,Z1382,Z2267,Z2897⟩,⟨⟨Z840,Z4045,Z840,Z840⟩,Z1482,Z2382,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3564,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1054 u69 69),Z4140,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1634,Z2674⟩,⟨⟨Z473,Z3863,Z473,Z473⟩,Z1269,Z2054,Z2790⟩,⟨⟨(R u70 Z673 70),Z3993,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2304,(R u121 Z2942 121)⟩,⟨⟨Z892,Z4062,Z892,Z892⟩,Z1513,(R Z2431 u107 107),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),(R Z4156 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2690⟩,⟨⟨Z550,Z3906,Z550,Z550⟩,(R Z1319 u122 122),Z2150,Z2821⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,Z2332,(R u121 Z3040 121)⟩,⟨⟨Z942,Z4079,Z942,Z942⟩,Z1533,(R Z2482 u128 128),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R (R Z1900 u69 69) u97 97),Z2729⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,Z1359,(R u43 Z2226 43),Z2850⟩,⟨⟨Z781,Z4028,Z781,Z781⟩,Z1455,Z2362,(R u57 Z3110 57)⟩,⟨⟨Z979,Z4097,Z979,Z979⟩,Z1565,(R (R Z2564 u34 34) u49 49),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3472,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1025 u5 5) u17 17),Z4119,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,(R u64 Z1591 64),Z2629⟩,⟨⟨Z451,Z3830,Z451,Z451⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2762⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1386,(R Z2271 u107 107),(R Z2907 u128 128)⟩,⟨⟨Z863,Z4049,Z863,Z863⟩,Z1486,(R u43 Z2394 43),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3570,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4144,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1638 u128 128),Z2678⟩,⟨⟨(R u43 Z493 43),Z3873,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1293 u58 58),(R u121 Z2096 121),Z2794⟩,⟨⟨(R u70 Z679 70),Z3999,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,Z2311,Z2999⟩,⟨⟨Z897,Z4066,Z897,Z897⟩,Z1518,(R u64 Z2445 64),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3707,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4160,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1842,Z2694⟩,⟨⟨Z554,Z3914,Z554,Z554⟩,Z1334,Z2161,Z2836⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1424,Z2340,(R Z3076 u58 58)⟩,⟨⟨Z950,(R Z4084 u51 51),Z950,Z950⟩,Z1538,(R Z2486 u128 128),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3749,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1187,(R u70 Z1935 70),Z2738⟩,⟨⟨Z578,Z3950,Z578,Z578⟩,Z1370,(R u43 Z2233 43),Z2856⟩,⟨⟨Z789,Z4032,Z789,Z789⟩,Z1460,Z2367,(R u57 Z3117 57)⟩,⟨⟨Z984,Z4101,Z984,Z984⟩,Z1570,Z2570,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3501,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,Z1616,(R Z2644 u99 99)⟩,⟨⟨Z459,Z3839,Z459,Z459⟩,(R u121 Z1251 121),Z2039,Z2781⟩,⟨⟨(R u6 Z638 6),Z3985,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,Z2275,(R Z2911 u128 128)⟩,⟨⟨Z875,Z4054,Z875,Z875⟩,Z1494,Z2411,Z3237⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3578,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),Z4148,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1733,Z2682⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,Z1297,Z2117,Z2801⟩,⟨⟨(R u7 Z703 7),(R Z4003 u51 51),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,Z2320,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z926,(R Z4071 u51 51),Z926,Z926⟩,Z1523,Z2465,(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3713,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1848 u99 99),Z2698⟩,⟨⟨Z563,Z3924,Z563,Z563⟩,Z1347,(R Z2167 u122 122),Z2840⟩,⟨⟨Z758,Z4019,Z758,Z758⟩,Z1428,Z2348,Z3098⟩,⟨⟨Z961,Z4088,Z961,Z961⟩,Z1549,(R u121 Z2523 121),Z3333⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3775,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1196,(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨Z596,Z3958,Z596,Z596⟩,Z1374,Z2242,(R u64 Z2876 64)⟩,⟨⟨(R u65 Z824 65),(R Z4036 u36 36),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1468,Z2372,(R u57 Z3124 57)⟩,⟨⟨Z990,(R Z4106 u36 36),Z990,Z990⟩,Z1575,Z2580,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3433,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z4111 u36 36),Z1000,Z1000⟩,Z1582,(R Z2591 u122 122)⟩,⟨⟨Z434,Z3801,Z434,Z434⟩,Z1207,(R u70 Z1951 70),Z2753⟩,⟨⟨Z612,Z3970,Z612,Z612⟩,Z1379,Z2264,Z2891⟩,⟨⟨(R u65 Z834 65),(R Z4042 u51 51),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1479 u125 125),Z2379,Z3204⟩⟩,⟨⟨⟨Z190,Z3519,Z190,Z190⟩,⟨Z1048,Z4137,Z1048,Z1048⟩,Z1625,Z2660⟩,⟨⟨Z469,Z3859,Z469,Z469⟩,(R u121 Z1260 121),Z2048,Z2786⟩,⟨⟨(R u70 Z667 70),Z3990,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,(R (R Z2301 u37 37) u41 41),(R u121 Z2936 121)⟩,⟨⟨Z884,Z4059,Z884,Z884⟩,Z1510,Z2424,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R Z4153 u51 51),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1744 u97 97),Z2687⟩,⟨⟨(R Z526 u107 107),Z3901,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1312,(R (R (R Z2142 u34 34) u41 41) u58 58),Z2806⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R Z2328 u125 125),(R u121 Z3029 121)⟩,⟨⟨Z935,Z4076,Z935,Z935⟩,Z1530,Z2474,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z1881,(R Z2722 u49 49)⟩,⟨⟨Z568,Z3934,Z568,Z568⟩,Z1354,(R u43 (R Z2193 u41 41) 43),Z2846⟩,⟨⟨Z775,Z4025,Z775,Z775⟩,Z1451,Z2359,(R Z3103 u128 128)⟩,⟨⟨Z975,Z4094,Z975,Z975⟩,Z1562,Z2541,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,Z1586,Z2624⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3823,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1214,(R u71 Z1994 71),Z2759⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1383,Z2268,Z2901⟩,⟨⟨Z845,Z4046,Z845,Z845⟩,Z1483,(R u43 Z2383 43),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3566,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R Z1056 u69 69),(R Z4141 u51 51),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1635 u128 128),Z2675⟩,⟨⟨Z474,Z3864,Z474,Z474⟩,Z1283,Z2059,Z2791⟩,⟨⟨(R u70 Z674 70),Z3994,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,Z2306,(R u121 Z2943 121)⟩,⟨⟨Z894,Z4063,Z894,Z894⟩,Z1514,(R Z2433 u107 107),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),(R Z4157 u51 51),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1838,Z2691⟩,⟨⟨Z551,Z3908,Z551,Z551⟩,(R Z1320 u122 122),Z2154,Z2833⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,Z2334,(R Z3050 u107 107)⟩,⟨⟨Z945,Z4081,Z945,Z945⟩,Z1534,Z2483,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3737,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R (R Z1901 u69 69) u97 97),Z2730⟩,⟨⟨Z575,Z3944,Z575,Z575⟩,Z1365,(R u43 Z2227 43),Z2853⟩,⟨⟨Z784,Z4029,Z784,Z784⟩,Z1456,Z2363,(R u57 Z3111 57)⟩,⟨⟨Z980,Z4098,Z980,Z980⟩,Z1566,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,Z1608,(R Z2641 u99 99)⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,(R u57 Z1229 57),(R Z2005 u99 99),Z2764⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1387,(R Z2272 u107 107),Z2908⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4050,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1487,(R u43 Z2395 43),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3572,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1639 u128 128),Z2679⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3874,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R Z1294 u58 58),(R u121 Z2100 121),Z2796⟩,⟨⟨Z682,Z4000,Z682,Z682⟩,Z1409,Z2313,(R u57 Z3000 57)⟩,⟨⟨Z898,Z4068,Z898,Z898⟩,Z1519,Z2457,(R u64 Z3268 64)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3708,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4161,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1843,Z2695⟩,⟨⟨Z557,(R Z3916 u36 36),Z557,Z557⟩,Z1344,(R Z2164 u122 122),Z2837⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,Z1425,Z2341,Z3086⟩,⟨⟨Z951,Z4085,Z951,Z951⟩,Z1540,(R Z2487 u128 128),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3759,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1191,(R u70 Z1938 70),Z2739⟩,⟨⟨Z579,Z3952,Z579,Z579⟩,Z1371,Z2235,Z2857⟩,⟨⟨Z790,Z4033,Z790,Z790⟩,Z1462,Z2368,(R u57 Z3118 57)⟩,⟨⟨Z985,(R Z4102 u36 36),Z985,Z985⟩,Z1571,Z2573,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3509,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨Z1039,Z4133,Z1039,Z1039⟩,Z1618,(R Z2645 u99 99)⟩,⟨⟨Z460,Z3840,Z460,Z460⟩,(R u121 Z1252 121),Z2040,Z2782⟩,⟨⟨(R u6 Z648 6),Z3986,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2276,(R u57 Z2919 57)⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,Z1499,Z2412,Z3254⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3579,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z4149,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2683⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,Z1301,Z2130,Z2802⟩,⟨⟨(R u7 Z706 7),(R Z4004 u51 51),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R Z2323 u125 125),(R u57 Z3012 57)⟩,⟨⟨Z928,Z4072,Z928,Z928⟩,Z1525,Z2466,(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1849 u99 99),Z2699⟩,⟨⟨Z564,Z3926,Z564,Z564⟩,Z1348,(R Z2168 u122 122),Z2841⟩,⟨⟨Z763,(R Z4020 u36 36),Z763,Z763⟩,Z1430,Z2353,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z963,Z4089,Z963,Z963⟩,Z1550,(R u121 Z2525 121),Z3335⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3776,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1198,(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3962,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1375,Z2260,Z2882⟩,⟨⟨(R u65 Z826 65),Z4037,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1471,Z2374,Z3158⟩,⟨⟨Z992,(R (R Z4107 u36 36) u51 51),Z992,Z992⟩,Z1576,Z2583,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477972 ok2477972)
