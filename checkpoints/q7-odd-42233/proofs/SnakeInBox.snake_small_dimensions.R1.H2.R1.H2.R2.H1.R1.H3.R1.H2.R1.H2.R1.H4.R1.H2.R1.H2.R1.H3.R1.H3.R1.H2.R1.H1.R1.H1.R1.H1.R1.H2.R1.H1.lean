import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2156351 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 1035923583082487942) (lf 117661166649416) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 46734412161093) (lf 106390194929471084095471648)) (node (node (lf 663569) (lf 3506533) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 13758980293) (lf 66528037642341)) (node (node (lf 1253401) (lf 1523847) (lf 1253401) (lf 1253401)) (lf 31339772813337) (lf 990910679573102740) (lf 1859763)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 122610379350171) (lf 3350935))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 14631485526) (lf 128105521160359) (lf 128105521160359)) (lf 47833655337027) (lf 9445746397716005191840)) (node (node (lf 7748434236364146507923) (lf 3506553) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855234388183685070992) (lf 778319) (lf 132506789404841)) (node (node (lf 119309428007061) (lf 16107044871) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023577) (lf 53332287348821) (lf 136904768684216)) (node (node (lf 53330676293657) (lf 17047027752) (lf 53330676293657) (lf 53330676293657)) (lf 1432179870104141854) (lf 15101305051) (lf 3326221))) (node (node (node (lf 7379382255801213173892) (lf 3457353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12483657899) (lf 136354475212896) (lf 12483657899) (lf 12483657899)) (lf 1035945575865442438) (lf 130307497681093)) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (lf 1387139475112755220) (lf 114912858317001) (lf 8855486620552901755048)) (node (node (lf 120409073868947) (lf 13422362641) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 66526963769417) (lf 140754602934462)) (node (node (lf 55528088969251) (lf 109963377180726) (lf 55528088969251) (lf 55528088969251)) (lf 140200551833759) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 385055) (lf 3195229) (lf 385055) (lf 385055)) (lf 1433647) (lf 128107132035269) (lf 128108608643239)) (node (node (lf 47832446984211) (lf 16107044869) (lf 47832446984211) (lf 47832446984211)) (lf 11437260579666835849238) (lf 1744981) (lf 843823)) (node (node (lf 12684894365) (lf 16643981329) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 123709622493337) (lf 17249018097)) (node (node (lf 1026919682631049348) (lf 15302344804) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 141300197728441) (lf 140202699612319) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 126457259802696) (lf 22542605918217) (lf 22542605918217)) (lf 97926090784102505085681668) (lf 141302345490653)) (node (node (lf 1712273) (lf 3457383) (lf 1712273) (lf 1712273)) (lf 62126769446957) (lf 14832771277) (lf 66527500738601)) (node (node (lf 48930482233367) (lf 14227767303) (lf 48930482233367) (lf 48930482233367)) (lf 66524816023607) (lf 1540282755513507862) (lf 1693423836756508760)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (lf 12685107357) (lf 122610245001371) (lf 3514795))) (node (node (node (lf 581639) (lf 3391811) (lf 581639) (lf 581639)) (node (lf 128104447385737) (lf 131955757547606) (lf 128104447385737) (lf 128104447385737)) (lf 47834057990211) (lf 15504023779)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 12282405043) (lf 13893198023) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 2080775) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 53332287348809) (lf 17248919741)) (node (node (lf 123705863954585) (lf 109963242962996) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117051) (lf 14832853197) (lf 3260687))) (node (node (node (lf 630829) (lf 3375445) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 136354743648356) (lf 4094009381) (lf 4094009381)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 132505178579145) (lf 16175177957)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 123709622509781) (lf 70926621089857)) (node (node (lf 29140078370853) (lf 123157516910646) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 123710025195727) (lf 3490073))) (node (node (node (lf 1695889) (lf 3318163) (lf 1695889) (lf 1695889)) (lf 4228243495) (lf 7969930299079227113608) (lf 1044962122311188646)) (node (node (lf 84023517546408279781031942) (lf 2080773) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091751) (lf 1531274456747122708) (lf 141303419347177)) (node (node (lf 14832607389) (lf 92369177608216) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 136904298930377) (lf 17248952513)) (node (node (lf 30239724216359) (lf 2080954) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595545760) (lf 9371954918371161129118) (lf 3211559)))) (node (node (node (node (lf 73733) (lf 3506487) (lf 73733) (lf 73733)) (node (lf 57727649128457) (lf 117661971955796) (lf 57727649128457) (lf 57727649128457)) (lf 125908377215173) (lf 141302345490641)) (node (node (lf 10134659219) (lf 3457393) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 15906611405) (lf 62129453998121)) (node (node (lf 84628054252200188107194376) (lf 1785863) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953542185) (lf 122610110881991) (lf 13872528070709319761976)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 12953559213) (lf 990912328639266970) (lf 3211529))) (node (node (node (lf 1630343) (lf 3227973) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 15302606948) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217785703672605851654) (lf 195720049893444)) (node (node (lf 46732801187861) (lf 1106053) (lf 46732801187861) (lf 46732801187861)) (lf 12282388627) (lf 1712209) (lf 136904835899561)) (node (node (lf 17044376608787) (lf 11275477032) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184567) (lf 48934106505241) (lf 17181802684)) (node (node (lf 7084274890716363292816) (lf 123157382692916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 123709890928797) (lf 3522835))) (node (node (node (lf 1679505) (lf 3490133) (lf 1679505) (lf 1679505)) (node (lf 15906218155) (lf 17047535718) (lf 15906218155) (lf 15906218155)) (lf 99135754527527676485877768) (lf 1062975421309026468)) (node (node (lf 7822230220957885309060) (lf 14362386518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 828761849185206420) (lf 8855446076609906933904) (lf 15906676941)) (node (node (lf 6241361941) (lf 15033171985) (lf 6241361941) (lf 6241361941)) (lf 9150449853405433594008) (lf 123709622509769) (lf 17249067249)) (node (node (lf 88253503491431971867082756) (lf 136351656640566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221944865) (lf 140202833862871) (lf 3359007))) (node (node (node (lf 1433759) (lf 3440993) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 118208171548823) (lf 1187975) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552530086) (lf 121510599237829) (lf 141303419314353)) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 9150593986187843240136) (lf 3162371)) (node (node (lf 56628540137507) (lf 14631305280) (lf 56628540137507) (lf 56628540137507)) (lf 4765294659) (lf 53332690051153) (lf 3408169)))) (node (node (node (node (lf 1122437) (lf 3277117) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 126458065109076) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1026937276696404100) (lf 141302345474209)) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 6376005711) (lf 128108608659657)) (node (node (lf 119309428007063) (lf 15301640199) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 972895731106496662) (lf 136904835801273)) (node (node (lf 53330676293663) (lf 125355600674856) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 53332555767837) (lf 3195149))) (node (node (node (lf 79791760533807327459983364) (lf 3227975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 2080986) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 195719848296484)) (node (node (lf 86321931657363) (lf 10201636888) (lf 86321931657363) (lf 86321931657363)) (lf 33538661720085) (lf 62127843418185) (lf 132506789159081)) (node (node (lf 120407060603027) (lf 1523729) (lf 120407060603027) (lf 120407060603027)) (lf 106115288703145) (lf 53332287332377) (lf 141304358756543)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 14832803997) (lf 3326229))) (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 110514274869385) (lf 7047274535)) (node (node (lf 30238650343447) (lf 15301640197) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 14698602707) (lf 925775)) (node (node (lf 10537361557) (lf 15435874321) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 119311441666201) (lf 141304358969569)) (node (node (lf 125906229469349) (lf 14228602964) (lf 125906229469349) (lf 125906229469349)) (lf 96718788228420168508112928) (lf 122610245099727) (lf 3277089))) (node (node (node (lf 1187857) (lf 3375461) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 5436448837) (lf 66528037642343)) (node (node (lf 6715326495144419672198) (lf 12080701492) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 990910679573217476) (lf 1153054011597390000)) (node (node (lf 6375858207) (lf 14630977560) (lf 6375858207) (lf 6375858207)) (lf 106115557187765) (lf 9150593986187843141784) (lf 3227907)) (node (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 53332555735073) (lf 3211569))))) (node (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 14631370824) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 55530505183301) (lf 106390194929471083827036192)) (node (node (lf 1187977) (lf 3539301) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 14832738507) (lf 62129454227529)) (node (node (lf 18143619768341) (lf 12886007872) (lf 18143619768341) (lf 18143619768341)) (lf 66524279136309) (lf 1761367) (lf 1728691)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 121510733439179) (lf 3416479))) (node (node (node (lf 73735) (lf 3506497) (lf 73735) (lf 73735)) (node (lf 101716705222821) (lf 123159664394326) (lf 101716705222821) (lf 101716705222821)) (lf 56629748359235) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (lf 8855301943827497320592) (lf 14027448523) (lf 136904835915977)) (node (node (lf 6789122479188201341064) (lf 16107233392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 48934106603593) (lf 1153058409375531192)) (node (node (lf 87045020344130017658339344) (lf 100067638165556) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405495) (lf 121510733455565) (lf 3162383))) (node (node (node (lf 7379454313395251101828) (lf 3490121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 17047486560) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 1523717) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 123709085573321) (lf 9150634525732254580904)) (node (node (lf 837756402579759250) (lf 13422960712) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 53332287234073) (lf 17114579134)) (node (node (lf 29140078338083) (lf 116560447045686) (lf 29140078338083) (lf 29140078338083)) (lf 7084410014100092207262) (lf 1576312652513787934) (lf 3375385))) (node (node (node (lf 9961593105864873607174) (lf 3277149) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 128107668906181) (lf 128108608413863)) (node (node (lf 47832447049751) (lf 16107217008) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036613654) (lf 51132995510293) (lf 1974385)) (node (node (lf 14832378013) (lf 16644186232) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 136903762026697) (lf 17249018081)) (node (node (lf 1368103) (lf 15436562534) (lf 1368103) (lf 1368103)) (lf 141300197695665) (lf 140202699579599) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (lf 97926681079912863791333380) (lf 123710025212065)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 15906513101) (lf 57731139051561)) (node (node (lf 84628054252200188107210772) (lf 14228185172) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772715033) (lf 1540279456911376406) (lf 1693423836756508728)) (node (node (lf 12819095703) (lf 12483625000) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 999920078253867210) (lf 3547567))) (node (node (node (lf 1122439) (lf 3490115) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 136353804124246) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 15436906723)) (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 14966972619) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 2080903) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 66526963769431) (lf 17248788669)) (node (node (lf 106113677893785) (lf 116560312827956) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 14832853149) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3391829) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686315) (lf 17047519332) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485877828) (lf 1062977070778040516)) (node (node (lf 6641530511650192507012) (lf 13422862408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103915996881045) (lf 132506252353737) (lf 132507057823917)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 119311441764553) (lf 70926620958785)) (node (node (lf 55528357437477) (lf 125356540198966) (lf 55528357437477) (lf 55528357437477)) (lf 35738356260913) (lf 140202833862875) (lf 3522841))) (node (node (node (lf 1302663) (lf 3342687) (lf 1302663) (lf 1302663)) (lf 385063) (lf 8560226109437932765320) (lf 127558852591782)) (node (node (lf 87421443301523) (lf 2080901) (lf 87421443301523) (lf 87421443301523)) (lf 105015777091735) (lf 1531272257522401300) (lf 141303419347153)) (node (node (lf 8117414157133615939732) (lf 98966247473176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 123709622395033) (lf 17248821441)) (node (node (lf 56628003282983) (lf 109964048269376) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933595480224) (lf 9371954918370892693662) (lf 3227943)))) (node (node (node (node (lf 172037) (lf 3522871) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 14631469140) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125908377247941) (lf 123710025113761)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (lf 106114751783085) (lf 8707854109071898132676) (lf 66527500509225)) (node (node (lf 84122774184073) (lf 1785991) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 122609976533143) (lf 141303956185305)) (node (node (lf 53328528793629) (lf 117659019165736) (lf 53328528793629) (lf 53328528793629)) (lf 12953559197) (lf 999919527894007962) (lf 3227913))) (node (node (node (lf 1122313) (lf 3342661) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 15436824678) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 98531217821735768159698950) (lf 195720049893412)) (node (node (lf 83417800140907063963435012) (lf 1187845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 53331750412361) (lf 128108474212521)) (node (node (lf 155033153011739) (lf 12080021521) (lf 155033153011739) (lf 155033153011739)) (lf 101717107875993) (lf 66526426882073) (lf 17181671612)) (node (node (lf 8264866511433774596240) (lf 125356405981236) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 15101305037) (lf 3178773))) (node (node (node (lf 1286277) (lf 3539285) (lf 1286277) (lf 1286277)) (node (lf 11879686309) (lf 136355548954736) (lf 11879686309) (lf 11879686309)) (lf 99135754527527676485861384) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 1785861) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14430150867) (lf 15906676909)) (node (node (lf 6241624093) (lf 15033573472) (lf 6241624093) (lf 6241624093)) (lf 9150418326558640242840) (lf 136904298930391) (lf 17249067233)) (node (node (lf 88255274378863047984037892) (lf 17047142454) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96718788228421268288241712) (lf 123710025162911) (lf 3178785))) (node (node (node (lf 1695903) (lf 3473761) (lf 1695903) (lf 1695903)) (lf 12819243183) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 118209782161559) (lf 10201653272) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530070) (lf 121510599237781) (lf 1153054011597586640)) (node (node (lf 6375612447) (lf 109961363914776) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 8265118743802991411352) (lf 3187075)) (node (node (lf 56628540203047) (lf 123158187999296) (lf 56628540203047) (lf 56628540203047)) (lf 177026070249539) (lf 53332690051105) (lf 3457321)))) (node (node (node (node (lf 1220741) (lf 3277119) (lf 1220741) (lf 1220741)) (node (lf 92919941079177) (lf 131955623329876) (lf 92919941079177) (lf 92919941079177)) (lf 1026937276964839556) (lf 141302345441441)) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 132503030833321) (lf 663631) (lf 128108608659625)) (node (node (lf 101715631349909) (lf 15301927012) (lf 101715631349909) (lf 101715631349909)) (lf 66524279119897) (lf 999917878962077846) (lf 140754200363224)) (node (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 1567305453124812828) (lf 3244301))) (node (node (node (lf 79791760605864921497911300) (lf 3260743) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 125359358771296) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 130307766132963)) (node (node (lf 99516071190675) (lf 11274616837) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608667668) (lf 62128917192781) (lf 136904835670185)) (node (node (lf 120409073885339) (lf 1523857) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703129) (lf 66526426865737) (lf 17181958366)) (node (node (lf 159431736459299) (lf 17047126068) (lf 159431736459299) (lf 159431736459299)) (lf 140200551866543) (lf 8265136760400524181660) (lf 3162391))) (node (node (node (lf 1679517) (lf 3473751) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 119311039013063) (lf 6912794663)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861798) (lf 14430134419) (lf 925743)) (node (node (lf 12684861595) (lf 15436226662) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 136903762043033) (lf 141304358969537)) (node (node (lf 125906229502117) (lf 14362820694) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 140202699612375) (lf 3359011))) (node (node (node (lf 139273) (lf 3391845) (lf 139273) (lf 139273)) (lf 855780697969082534) (lf 6241787981) (lf 66527500755017)) (node (node (lf 7895918115861830975622) (lf 12214255623) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 990910679573217428) (lf 1153054011328954544)) (node (node (lf 86441664369572614550798358) (lf 123155503644696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557187757) (lf 9150593986187708924056) (lf 3252619)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (lf 46734412128323) (lf 106390194929471084095537232) (lf 3309873))))) (node (node (node (node (node (lf 548899) (lf 3506485) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 123158724870216) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 106390194929469984315408416)) (node (node (lf 1319057) (lf 3359079) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 15906480331) (lf 62129454227497)) (node (node (lf 31337759301653) (lf 13422362631) (lf 31337759301653) (lf 31337759301653)) (lf 35737953558569) (lf 52232641372183) (lf 15168323762)) (node (node (lf 10671579287) (lf 17046896664) (lf 10671579287) (lf 10671579287)) (lf 12685107381) (lf 121510733439131) (lf 3449251))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 125358687682646) (lf 128104984289445) (lf 128104984289445)) (lf 47834058006599) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 3187075) (lf 29138736029715) (lf 29138736029715)) (lf 8855301943827497287824) (lf 14027448519) (lf 136904835915945)) (node (node (lf 7969714099905612644488) (lf 16643981319) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 66526426882133) (lf 1153058409375531192)) (node (node (lf 87046200935750735069642768) (lf 12483723316) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405487) (lf 14832853205) (lf 3211535))) (node (node (node (lf 368669) (lf 3211601) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 44535120453701) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 1523845) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447603) (lf 132505178595529) (lf 9150666052579047833768)) (node (node (lf 981871590655615122) (lf 14227767313) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288604825) (lf 66526963769369) (lf 2105473)) (node (node (lf 55528357404707) (lf 117659958689846) (lf 55528357404707) (lf 55528357404707)) (lf 9371810785588751483038) (lf 1576312102153994270) (lf 3408153))) (node (node (node (lf 1302673) (lf 3342685) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 128106595131529) (lf 127558852821190)) (node (node (lf 84022336846697872777953286) (lf 16643981317) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091763) (lf 1531274456747122756) (lf 7583965233)) (node (node (lf 12684861589) (lf 2080785) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 119311307448473) (lf 17249018049)) (node (node (lf 30239321546787) (lf 16107651184) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 140202699579551) (lf 3227941)))) (node (node (node (node (lf 9798992004) (lf 3424567) (lf 9798992004) (lf 9798992004)) (node (lf 57727649128487) (lf 136352864600136) (lf 57727649128487) (lf 57727649128487)) (lf 117111747322053) (lf 141302345490649)) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 91880723694654925561987088) (lf 14832738501) (lf 66528037642313)) (node (node (lf 84628054252196339615170568) (lf 14362001415) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524279136297) (lf 12617996333166656798742) (lf 1693423836756377656)) (node (node (lf 14966579351) (lf 105564391079976) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 999920078253867162) (lf 3383707))) (node (node (node (lf 1237127) (lf 3178821) (lf 1237127) (lf 1237127)) (node (lf 128104984289417) (lf 17047404630) (lf 128104984289417) (lf 128104984289417)) (lf 56630687948871) (lf 1876069)) (node (node (lf 46731190542357) (lf 1105925) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 14966972615) (lf 132506789388457)) (node (node (lf 7969822190145161560200) (lf 10201735192) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 53332287348761) (lf 15906611389)) (node (node (lf 123705863938201) (lf 117659824472116) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 123709890928845) (lf 3326223))) (node (node (node (lf 1286289) (lf 3424597) (lf 1286289) (lf 1286289)) (node (lf 11611234469) (lf 131956831289446) (lf 11611234469) (lf 11611234469)) (lf 99135164195684672269221896) (lf 1062977070778040484)) (node (node (lf 7822122132367603810436) (lf 14227767301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163571364) (lf 8265082710607389065360) (lf 16175177933)) (node (node (lf 6241394717) (lf 1785873) (lf 6241394717) (lf 6241394717)) (lf 7084382990303170461848) (lf 136903762043093) (lf 70926084087873)) (node (node (lf 55528894308389) (lf 126456051843126) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 123710025195679) (lf 3195163))) (node (node (node (lf 1433735) (lf 3375457) (lf 1433735) (lf 1433735)) (lf 516143) (lf 8560262138234951729288) (lf 127008761233574)) (node (node (lf 100615582834835) (lf 1187847) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841255) (lf 119311307530389) (lf 141303419347121)) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 136904298930329) (lf 141303956119745)) (node (node (lf 56628540153895) (lf 116561118134336) (lf 56628540153895) (lf 56628540153895)) (lf 9445602264933327044768) (lf 9371950412022486253726) (lf 3309863)))) (node (node (node (node (lf 303109) (lf 3178813) (lf 303109) (lf 303109)) (node (lf 89464347826474012186542088) (lf 123159530176596) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 954875284611965060) (lf 141302345490593)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 106114751783081) (lf 1695823) (lf 132506789404901)) (node (node (lf 101715094462613) (lf 15033171975) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 999917878962176198) (lf 141303956185273)) (node (node (lf 35736342749209) (lf 14631108648) (lf 35736342749209) (lf 35736342749209)) (lf 12685058221) (lf 1810525) (lf 3260681))) (node (node (node (lf 40134926082057) (lf 3162439) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 16107913328) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 1603338648727093284)) (node (node (lf 83418980732527781374738436) (lf 1089553) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 837769598330101906) (lf 62128917192783) (lf 136905372803273)) (node (node (lf 87421711769747) (lf 12080783412) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297257) (lf 53332287332425) (lf 140753327849660)) (node (node (lf 8265006124671624773776) (lf 126455917625396) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309487) (lf 15101304989) (lf 3195157))) (node (node (node (lf 1417349) (lf 3359063) (lf 1417349) (lf 1417349)) (node (lf 12685025453) (lf 17047617648) (lf 12685025453) (lf 12685025453)) (lf 119310502125765) (lf 1892455)) (node (node (lf 30238247673875) (lf 1785989) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163456660) (lf 14698586323) (lf 1080994217999302828)) (node (node (lf 85837127663781805736280084) (lf 15301640209) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9150449853405433495704) (lf 123709622509721) (lf 17249067201)) (node (node (lf 99517413531813) (lf 12886425664) (lf 99517413531813) (lf 99517413531813)) (lf 96718788228421268288241696) (lf 140202833862863) (lf 3211553))) (node (node (node (lf 1695919) (lf 3490145) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 13826097355) (lf 57731273498697)) (node (node (lf 118209782145171) (lf 11275395112) (lf 118209782145171) (lf 118209782145171)) (lf 828762948696850582) (lf 119311307415701) (lf 1153054011597586608)) (node (node (lf 4228112407) (lf 116558433779736) (lf 4228112407) (lf 4228112407)) (lf 1423172670715166748) (lf 9150593986187843240088) (lf 3195139)) (node (node (lf 88859811084653856798556166) (lf 125357211287616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 70925010329681) (lf 3522857)))) (node (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 128104984289447) (lf 136353669906516) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172896167501956) (lf 9445746397716005191888)) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (lf 132504104607913) (lf 6375989319) (lf 136905372803303)) (node (node (lf 101715094446217) (lf 15435874311) (lf 101715094446217) (lf 101715094446217)) (lf 35737953443865) (lf 999917328870719638) (lf 140754200363192)) (node (node (lf 53328528777241) (lf 131952670539816) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 1567303803253391388) (lf 3260685))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 126458870415456) (lf 102816082665643) (lf 102816082665643)) (lf 963883583378350214) (lf 128108474425541)) (node (node (lf 117108257235091) (lf 11275378728) (lf 117108257235091) (lf 117108257235091)) (lf 1387141674337476644) (lf 62128917192777) (lf 9150666052579048063176)) (node (node (lf 102815008776339) (lf 12885426193) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184565) (lf 48933972287513) (lf 17181958334)) (node (node (lf 1351717) (lf 12483739702) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 1826911) (lf 3211543))) (node (node (node (lf 1679533) (lf 3490135) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 114912455614601) (lf 1612345848116068390)) (node (node (lf 47832447000599) (lf 15435874309) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973103861782) (lf 14698569875) (lf 7584145455)) (node (node (lf 14832345243) (lf 16107044881) (lf 14832345243) (lf 14832345243)) (lf 103916399648923) (lf 123709622493385) (lf 141304358904033)) (node (node (lf 810742502202318980) (lf 1786042) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691389105) (lf 122610245099679) (lf 3391779))) (node (node (node (lf 270353) (lf 3424613) (lf 270353) (lf 270353)) (lf 1450033) (lf 6241755205) (lf 66527500754985)) (node (node (lf 7896026205551489900678) (lf 12214919222) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953558581) (lf 972894631594852500) (lf 9445818463007429755056)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 122610379350227) (lf 3285391)) (node (node (lf 127005875364007) (lf 17047224384) (lf 127005875364007) (lf 127005875364007)) (lf 55530505150531) (lf 106389051217826615441096736) (lf 3375413))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 125357748158536) (lf 26940786663461) (lf 26940786663461)) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 1450129) (lf 3408231) (lf 1450129) (lf 1450129)) (lf 62125695672361) (lf 14027432133) (lf 66527500738633)) (node (node (lf 18143619768329) (lf 13422878792) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558553) (lf 1540282755513507910) (lf 2039929)) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (lf 12685107373) (lf 121510733373595) (lf 3482023))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 126458199326806) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 3219847) (lf 46730922074131) (lf 46730922074131)) (lf 8855301943827363070096) (lf 14966989007) (lf 128108608430249)) (node (node (lf 7969822190145161576596) (lf 16644104312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 48934106603545) (lf 17248919773)) (node (node (lf 106113677910173) (lf 105565196386356) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 630813) (lf 3342673) (lf 630813) (lf 630813)) (node (lf 4094042157) (lf 131956697071716) (lf 4094042157) (lf 4094042157)) (lf 40136939708425) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 103915996995733) (lf 123709085556937) (lf 9150666052578913616040)) (node (node (lf 1286173) (lf 14228267092) (lf 1286173) (lf 1286173)) (lf 136902151184553) (lf 66526426767385) (lf 70926621089889)) (node (node (lf 55528894275619) (lf 14631223350) (lf 55528894275619) (lf 55528894275619)) (lf 9371810785588483047582) (lf 123710025195735) (lf 3424537))) (node (node (node (lf 1433745) (lf 3277151) (lf 1433745) (lf 1433745)) (lf 401455) (lf 8560262142083443769540) (lf 127558852821158)) (node (node (lf 84023517438318590189256710) (lf 16644087928) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107957927) (lf 12544200349672429617172) (lf 13577380161131920359472)) (node (node (lf 14832345237) (lf 2080913) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 136903762026649) (lf 17248952545)) (node (node (lf 56627600613411) (lf 16644522104) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545776) (lf 8265145767599913156766) (lf 3162407)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 17047289928) (lf 26940786647049) (lf 26940786647049)) (lf 125907840344261) (lf 123710025179297)) (node (node (lf 1234000593027235859) (lf 3441009) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 91882494582086001678942224) (lf 15906480325) (lf 66528037642281)) (node (node (lf 84628054252200188107210760) (lf 14362402902) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136281) (lf 1540282755446259734) (lf 1693419987324829752)) (node (node (lf 14966841503) (lf 109962437656616) (lf 14966841503) (lf 14966841503)) (lf 12953559221) (lf 999920078253801626) (lf 3178761))) (node (node (node (lf 1368199) (lf 3195205) (lf 1368199) (lf 1368199)) (node (lf 128105521160329) (lf 15034171488) (lf 128105521160329) (lf 128105521160329)) (lf 98530627489893313900199942) (lf 57731139018789)) (node (node (lf 46732801155093) (lf 1089543) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 999913480378728646) (lf 136904835899593)) (node (node (lf 1269787) (lf 11274616849) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 66526426882121) (lf 17181802716)) (node (node (lf 123708011454617) (lf 14631206964) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 15101305045) (lf 3490067))) (node (node (node (lf 1417361) (lf 3473749) (lf 1417361) (lf 1417361)) (node (lf 12684992683) (lf 136354877866086) (lf 12684992683) (lf 12684992683)) (lf 99135754527523827993837576) (lf 1044961022799544484)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 16175177901)) (node (node (lf 4093878293) (lf 1786001) (lf 4093878293) (lf 4093878293)) (lf 9150449853405433594024) (lf 119311441764505) (lf 17249067257)) (node (node (lf 55528894341157) (lf 131953610063926) (lf 55528894341157) (lf 55528894341157)) (lf 35738356162593) (lf 123710025162959) (lf 3490077))) (node (node (node (lf 1695879) (lf 3408225) (lf 1695879) (lf 1695879)) (lf 11879702699) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 118207768879251) (lf 1105937) (lf 118207768879251) (lf 118207768879251)) (lf 105015642742935) (lf 121510330785989) (lf 141303419314385)) (node (node (lf 2214846487) (lf 12483493912) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 136903761928345) (lf 9482770504547611443392)) (node (node (lf 30239724199971) (lf 117660629778496) (lf 30239724199971) (lf 30239724199971)) (lf 9445602263833815416992) (lf 1843297) (lf 3375401)))) (node (node (node (node (lf 565253) (lf 3195197) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 125358553464916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1026932878649892996) (lf 123709890961569)) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 5436465223) (lf 136904835916005)) (node (node (lf 119307280507029) (lf 15033491552) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 999917878962176150) (lf 141303956054201)) (node (node (lf 53328528793625) (lf 123156577386536) (lf 53328528793625) (lf 53328528793625)) (lf 12685058205) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 16644784248) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 1603338648727093284)) (node (node (lf 83418980840616371454885892) (lf 1187973) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1482805) (lf 53331750395977) (lf 136905372803241)) (node (node (lf 120407194837147) (lf 12215001142) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297241) (lf 66526963769429) (lf 15839494332)) (node (node (lf 8265006124671624741008) (lf 131953475846196) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309471) (lf 14832804045) (lf 3227925))) (node (node (node (lf 1679493) (lf 3408215) (lf 1679493) (lf 1679493)) (node (lf 15906250925) (lf 17047683192) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 7047274567)) (node (node (lf 47830433718291) (lf 15033475168) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 14295916691) (lf 925799)) (node (node (lf 10805813403) (lf 15302008932) (lf 10805813403) (lf 10805813403)) (lf 9150449853405299277976) (lf 136903762043081) (lf 141304358969585)) (node (node (lf 125905692598437) (lf 13423296584) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228421268019740704) (lf 140202833862815) (lf 3244321))) (node (node (node (lf 927837191354318982) (lf 3514795) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 1679437) (lf 57731273498665)) (node (node (lf 118209782210711) (lf 12080021511) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 121510330671253) (lf 1085497268139327664)) (node (node (lf 6375596055) (lf 117657945423896) (lf 6375596055) (lf 6375596055)) (lf 1423171020843745308) (lf 9150562459341049888920) (lf 3219847)) (node (node (lf 100617059377319) (lf 126456722931776) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 53332689952801) (lf 3178801)))) (node (node (node (node (lf 1613957) (lf 3408193) (lf 1613957) (lf 1613957)) (node (lf 101716168335497) (lf 17047388244) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 8302034753247350751392)) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 647239) (lf 132506789404873)) (node (node (lf 119307280490633) (lf 15436144742) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023593) (lf 1777753) (lf 140754200232120)) (node (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 123709890978005) (lf 3293453))) (node (node (node (lf 6198790635083801870468) (lf 3408201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11678351531) (lf 131956428636256) (lf 11678351531) (lf 11678351531)) (lf 1035941177416278150) (lf 128108474425509)) (node (node (lf 117108525670547) (lf 12080685108) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674337476628) (lf 101553901283135817486237712) (lf 9150666052579048063144)) (node (node (lf 120409073901723) (lf 12886089792) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 66526426865689) (lf 140754602934462)) (node (node (lf 29139809902627) (lf 105565330604086) (lf 29139809902627) (lf 29139809902627)) (lf 140200551833775) (lf 53332690001999) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3539287) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 119311039013061) (lf 128108608643271)) (node (node (lf 47830836371475) (lf 15436128358) (lf 47830836371475) (lf 47830836371475)) (lf 1396146674501730326) (lf 981902380739747986) (lf 843855)) (node (node (lf 10805813397) (lf 16107315312) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 136904298930389) (lf 141304358904001)) (node (node (lf 1026915284316102788) (lf 15033909344) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 141300197744825) (lf 140202699612367) (lf 3522851))) (node (node (node (lf 401425) (lf 3457381) (lf 401425) (lf 401425)) (lf 35737416622121) (lf 14027432139) (lf 57731273269289)) (node (node (lf 7896026205551422750854) (lf 1523719) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339772813353) (lf 990909030104334484) (lf 1859795)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 12953559227) (lf 122610379350219) (lf 3326211)) (node (node (lf 819750800968704134) (lf 116561655005256) (lf 819750800968704134) (lf 819750800968704134)) (lf 55531042021443) (lf 106390194929471084095537184) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p2156351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c465867f0d16237c46d8bb98c52193a5dbc3910d9e1b345dacab500be2ece1c9873287231cbc398839115692ec618b803502212ebe505868b13392eb626c85930b16147404c85ab02852ad62d58ab497570ebc39f4ba9871e0b3a5d3c4370cc92cae2a78b2a974b1b243794ba396421c425d0c5d116492e7e18a8b9d8e961c325cdcad50e112e661cd873c972f224c4204b9596421c325c9cb0f11312e4612c805e971f0d0c38f4b8d86861c725c5c1e305e92e263c688550a0d216644e8858970f2ae42834b85915621525c1c28b04312e065b288d896ff0ebc39e4817914e205a5bec6cf16f70e5439847ad85560de4166478180c61e043d64b798dca180a5bbc4bd0c052dd60a08592969713645a54b5796ae139a5b9c84b115221ba5b8c5d10e752dbe2de860296db05041b64b6b871e1cca3fac78b0fe92da6198871e96cf2c6c5714b65802e005431b4b638822192a5a3c6cd168d2c9e1d78b2696c3109c32e4b3987462ce25afc2af07720d9a5aec5e30e752d6e5a687c496b309e403b4b57909a18145aac78510e12d4e34e871a96a30cac38f4b4f969a207a40ac81506e92d3645487fe9697171c28b4b49915221ea5a3c6cf00bd2d1643b87c89687103427c4b418f0a226a59fc89b113a20823e6c8a70f992cf6157837f06cd2cee1c2836696730abc1794b378596194259ac017002613aa3f9c7870fe52cce369805e96631a941a3871c965f16dc3974b2d867a1c72595c4d30a312ca62ab871a964f0aa419282f2960308543878b010fe52c963a2873a900f1e2c4034b238722017a590c899163f22a43ff82c0963b1e244284b1b89d62c6643f8893109d2c5e1608b1590a22c4e43b8804962320fc587c8a910952c36560880296172ba444b4b0991362c1e44e888e960b176c28e4b0390822c06449889e95ff22543f54afd8eaa1cba57dc43915e12be63a283ee90871e244214af7885a12842834af58f4e20e644a883895e70c945774af189a6152c28c4ad395a61ffa577c38f07dd2bb6154832b05e92bae17f81ed058219743fe8ae991562212573c48d00bd2b8e202863695bf120c56f4ad789a6153428b4ab78c9e193424786cb00bd2a6e327864d091e105253ec7570e75245e242825100bd0d8e5178a9b14fa0d8c517891711ae2adc2c64abb95ae28f253eca2f1536245c51788d7156e290c46b8953145e0d8c48b8abb07761cf43a88a3f0e9e1d544f985db1446290453e88990f061ffc44b878d10aa16f42c88ae30e6e0dbc1c48385070e26c402f831509020afc05184ff14b614240698ab315cb02840064ae3948628bc2ef8ae1890a11d256fc4850e5d2b76381835d0b192b6e11e83688aff0ef41dd807686c70d8c1598a9886c728bc2d4895311ae16ac02f838714860d8c1b385810e850d8e2bf8a2f0b52254c46b85ab00be0e1c521891707762aec1b18a9b06d52b663a8873a95af1b5c51f4ad590f62b4e454889895a3038c0708a90959f224c4444a9183e207cc542ca91000d0d8e1b18ab70b2515fe51785a912a6235c2d5805f070e169450a85951486245c2c1857f0b0e0dac1b3823d07360ea41de83b913e601dc4e484a90e761c1400687450e9e1d445428a41147e29fc184870b112e1e3440482dd01a614740508a5b159b028c2744acb877a17943a14ac981460b02542c84b0f062264424878d110a2a143a78a40958f05042c64ac5913e2b0e3188ac18f0e21fa55fc0dd05b92af628484e915732ae442a4abb8bc2177c03b4ab98f1a2122554c007039e2aa255bc4dd00192ad62d4805e95670acc0064ab18e9e1cfa3d2c7a5155f012c3ccc7770f312ab63b880069557001c554c04b0ee22a9e4528796954b0b6c44b8aa391562022550c6810c652a7e3a7873a953b1d3c39e4a9b82822a6648b88d700192a5e36b8a3c952b10e428a4a93880a2812548c0630eea229c3d24a8f8f4a018a546c0a301412a2e384870d0cf20c244fc4a858eaa1d4c3a8874f147e235c48b89f314fa288c54282fb06120c7c19083151392265c4bd89b101e60aa417a82f303c607ec39c8a3d0cf22a1c544c51d083e1972543c4db00192a163a987450ea228fc5438a3d0e9e1d544f98a7d150a288a543c6790e152a163a2870b0cde1a3453f8a05150710e43324a818d021c2a53ec91711ae1d142818a81150a2a0c53e4a85922e235c17d8309063e0c8418a89c9132e25ec4d88a8314b61c2433786790d021a3451e8a3b140a07ec0ec803d046d2a0e26b800c9503140c3a28a8105f60c241908315139225ec4d882a90e0a29fc384851f14b6031c27d872b059d2a0628187450e1619bc340868d14fe28ec502870d14b6299c20887270c9529fe33c8681147a18a451d4a7d94b61c3253dca7b13ee29e44fc4a7b94f6273c184870c94f71c3418489cd14f319e43844a77818e0b4253ac1d90c9d29ce4da8679136d29a65348a6094e30c544df4a6994c629a40ec8a6f937e29b618f898894d7286433c8a1a94d3298c186830903b22632533c51f14b613e42088a6594ca288c2a08a0094cb14ac2978a0494c70bec1668a6194be26fc18a89a294bf0c0c18489a694bb29745248a4f0ce2294a52eca5d148a19e45234a5d8ce61a045264a5b94b62974508852b1429297629b85251445296e50e8a2b0a42290252cc01b012605640a1806500bd) (ReplayFast.packedGroup 6 0x13c176895b0262258c35282350476078c0fd82fb0e2e0d041a58937126a24b43bb895f0daa1f441fa87e70fc2252a3f3c5570a9a250c20289468fc324b428f80890106140c06e82df10221e244a7885d0e5e142c2d085a5083e11ac2b947d190f6212c28f86310d06250c2b18885128d1dde04480870df504c643d813102f62fec0e8c6810c6105ee337863082630bb44ad887b0ffe06f4316851f11da22cc043808300f2014402783f50c5e2fd4606895f0daa04c449b81fb046a08c435382fb065a0c9c19989430e2224fc49a892d17ce100c1fc8897113622840e381cf128e1e343c2878910aa21c444787c902f6252c0e880ab00961e5c3b98771000e0294223c50b05c7111c08640ab833602ac08541d191da22cc03c80d7000e1dc43b98797009602ac1b982be82f724b428f88ed116601e402688b70a92134c4a984bd03421b9c302860305061b642ca84ff0146032c085808b02ee2a12098c62f07ea256c102887b0a3e23b4459870911361e14438888f154e254c098817b03a20bec1e6894317ce0fe425e89470dce153c17186db125a06e40fa80d50eeb001c3f48663914e1dd21e6c08901061a9c21c846a85c7091428f862f0e12226c3c28871112e1e3440488ed116601e45f38403128e153c36c86db125a259c16d80d90736018c3d187730f2e012c0ce8b6e83a3034c31781bd11da22cc043808300f223c445b82310476198c3538a870a3a250c2de8403097a180c2fd86e702de053412282670db21e920bdcaa712a6147c317870911421e243e4889b0f0a223c44b878d1012256c43d81bd010e020c0bd8c0f04761a9c4a18be7128e153c604892c82f718bc4ad8205037a147c47688b3010e020c03c81e3037208d411886a705f6250c5f38403097a251c373854f048a099c49681f50fce1dcc3cb87e100960744055819d021504c655389530a3e18bc384889b0f0a223c44b878d0fa21c1c4ad8205037a23b44598087010601e44a582e303c606e411a82310d4e250c2bc840307f212f41a286e7127e091413386d903ea1f9c3f487eb0ee61ddc3bd87970eea1e9c025800700c6067c07081310b820e7c0bd42e39296147c3178709112e1e3442a88090e0e06f4043808501060b8c06980dd125a0f3417d83030476048c49a86a7018e15c21e6c94b037a147c3178709112e1e34404885505c6037449680e301a6254c44d8785111e21c441087070ffe23b4459807905b60e6c608833f068a24d449f81cf073a259c1e68c13079e2dbe3728b6f0e85304e37383d90db211e40cf87a58f4a018a1e6c39b06de0f3439b87430b2a16f42ff4c118736254c0438085010608ec09186a70146250c2b884bd018e1b9c49a82bf06de0f2c1f2893e85c7252c28f85090b7a0b8c4b34c0f85f60b7a171c74307360b8a604c30f05bd2a9e28f862f0e1222843c487c911361e1444788970f1a2154404895b040a21ec60486a712862f9c20189470ac21524496894b061e037416f80dd11da22cc03c81b90a16111422386e7021a043c1228267029207d40258aa70fcd30261fa81bd0a3e02240438083046a08ec0f18c08981b0bb44ad86a117f130266048405128615ac2a8846b125a252c20f80dd0a15302e124824507b130264a382fb0ac215244968c0512952fd604480870e8a2fd44af86a10df5301606e82de97eb1d143168051009e1b8c3a486d5127e2fd439842ed85da29de36b895e85db29dc1764c0383320e7c1eb4a778ea2259a176c84b14ee0bb25ffc087010a0c541818bdf127d29de0de851f010e020c33786730cea18bc11d896312860d042b1856f126a251c4968885815e13aa176c87b037a021c04186311806250c2028947180a258c44282fb04620bec043808512ce0bb449b8309060624fc577893485db0bec39e83af05da24fc18a8321126a29dc4964885837a300c4a18405128e30144b1851f010e020c387889711361e343c28809110a21c45ff823103c61974213844512ce252c2a4854f12a624b439e873b073616f416d8937075e24fc3a58c078342180a5ffc51f1806250c2028947180a258c38788970f1a20241fc896717fe1cf41cd82db181224da5ffc9670dbe06f4605893717fe0e6c6068345125a301c16e4bff97fe259a606c06700ca0e6c1e18c0d126a0e14155873309e60b4a606c93711da22cc03c82b706a20b742a78ad11295302e39e8c09877224ea603c8ed116601e406a80d91521301604480870d6e1bea407c88901ba1e1c40782de9807022404386b90df530060e6863297ff1b5c39e875112bd2ff6337868117f7257c5fcc96717ef022404387510df52fd61bf893a97e71e5c0254bf197ce250a5f7c23903f624da5f6c51f0ade24b45f5c0af09d12fa6353832312612f9e3438be5880a18c25f1cb1b0c612ab63b98aac97c3109c2834bdf97b224da5edcbdb11412f76340895e97b72c742744bd9875e0fb25ebc3a912752f562028631163213925e9c48108352f4626a858c965f1da45e78b230d9a2cba5e7c7330e6216e45a34bcd813603e25e5c32d03f608e2591c39316452f1e5e38bc98b661b443974bc796661cbc39885b516452f162488bc38b6a017a5e0c48d08292efe246841a975f2ebc5df898f0d0a281a5dfc6910d0626625deca0f0d16292a5d7cbaf148d2ed61c886d10da62ed25ddc66f003a)) (q (ReplayFast.packedGroup 6 0x25c49680e9128e028c28f89631082254c2b589430d0e10145b3484192c6025c4968121010e021442087450e96259c49f8bd707d9210603c851f17fa13b2074c1210a3e159c063856512c624d44a18687101203a2412c36f0e6d03a638787090e8a03a2317c08701060bec1878bee89db2e6c319409789da040403c862d0a3e259c04b89630c5e1d143aa8751127e257c19086810e22202656a86328c5f04042768067009e013445b873309e6034406682ad012608fc1b5893a812f0144027804d116e1d3c39887330daa13cc06880cd012e0ab4382862f0c551ffe2d087328fcf06845bb47e188ea164a3e4c7510e611e5e3a8872e8f1718ac38244ed820213b23b9c78b104913b60348051009a22dc49d894f070a034406584f309da024c259c4750b210fe62028b1b0c7101e60de80b712c601e41fc8931039a1f9c49a4079927602dc4b180790f06202c259893f0ee624d41a1892d065624dc1a0893105f61f140de82ab0f92252c06e87970a3e043408580350342250c2b489528f9301e43c1880b016e258c259893f0ee624d41558343125a0d0449882fb0f8a06f428f85530aae254c4a181a1006a04443cbc0a30f0b0e1416947738e321c5c17d81bd010e020c0e68931066a0d2c11a8937125a078c16f82db01ba0e6c4a589670e7e1dc62ed894e896702dc4b184b3068e0cf449881cd126912ce0de80b712c60fe449881cd126a1eb449d43f9810e020c11d86b70d4a257c176c6d712b508263a684bd0dcd041e3398708816f147c03c8783110e226405b893f037a021c041810712b619cc387870905f60c8418f874b125a24c44a982310aaa15ac0f1894b16c2250a083cbfd0e1e0bec184831f126e041c49841318e962e844a94107810e020c0fd8230816f06f405b8931020e0bec5fe870e820f021c0428083047619bc38787090e8a0fbc1c7893501d32ffc4b340b7810e02140e68689126a0e3c387870905f62be203cc13112621f8409889310966073449a81bd00f224b406380e880f304c449881cd126a06f407482ed12c6147c05b813112621a2460a82fb0e1e22843c487c9113e1e1c42088970f1a202425981cd126a07040e5887b11da22cc03c80a30412037406b8937064a24fc08381110342066c4a9855d12860fe400387710ee61e5c02584030c610fe61fc8421089d041e0988931039a24d460a80b705da258c259851f0d120bec38788970f1a202445087890f92028c10480dd126e0c9449f84f311361e144388821039618b401a820f020e250c2ae8953160e1d2c1eb839b116601e43ff85ff0c06054c23d877d80961e743be881906ed1ffe028804f0b7a259c39f87370ea21b52104c2fb0a3e043408580350412250c2ae8953034224fc19282df126d1fa616f8209021912ce1768963016e04c44988689039a24d443d884b037a147c02688b7128e30443e887e912a612cc5fa82d1059a1014051836f128613a42b5892d019a0c8c045870f113622843c28789071e20843e48a87127d12ce42581311262072c0e081cd126a0bb443d89630d12251c3e881bd0a3e01a4028804d116e12cc49687ff0b2a304c16980cd012e024c23a8591129d1ffe608863109d20ffc3ff4c13826224c43f0c1cd0fc224d2543c5950382072c47688b30112021403c83ff09c6001c3b887730f2e012c0cd8111129e083c1ec87450c46172c4b347e98a0606f42f785750fa21fa4259c121150d02de176896310f6252c60b81bd10f604c449881cd03960704176894b182a02dc4a389630d12212c28f804d116e12cc05180cd0116304c60888ed116601e431883ff000e1dc43b9879700962a9e2cc84e88ef70fd431844b3826224c40e68935037a2a9a05bc92d129624c44b18689126a147c270854b0a92250c4a98c1d113622843c28789104221c43e480b706aa147c344854912a6152c4a1803509a60e3c07484f509e618c420183f9183103a63e882d2816f00d417d893511da22cc03c82d7064a0aa449f81a10e96044408780a3011a0b4c1b783d507b205d413f80e90f761efc3b9877b0f661e9c05b806302a212cc3024c1d85f61c3a60dc1ed0cb9306617d88ed116601e427f80a30592306c38888a10f121f240888c19033a2aaa60dc7450e65306617d8111021a068406a893f064a24da60bc5590a9e250c5f38946982b04c449881cd126a06f43f34c1392a615445f84c11880e18c2607c40509d52c1e19181a10e961c4444d88a10f0a1e2441087c907b2083c08842ed826224c40e6893510f6212c0de82ed160d303634e87610e39302640488ab0f852fd63e884eb01460b42583c6310d16250c2b18b07128d2dbe5fb895e960f147c27587d101462a1a176c1311262073449a81c10396212c0de851f11da22cc03c804d116e0bb44a185630ad215bc4a38953125a101c1ff87ff09d2166402587970ee61dc4003808b019a2a9e3e88a878fc20b4a3ffc8ed116601e405380ad15550bb60988931039a24d40de8089010e0bb44af87e70fd71c5c38c86fa8fcf1f443f4462f8d3a2fda176c131126210144a38567125a00d42af89530fce252c31781cd126a06f428f84bd0fa20bb43f4c2cd0fc30e1449d42ed867a0bb40d0893e8fa30aac49d47778e9e1cba176c2fb06560cf449b893f01ba0a2c3a6810f0dce2c1c3e34131837a18b4043808300a2) (ReplayFast.packedGroup 6 0x1aec35a81a11262257c18e874d051617fc43788750f061e24425882309d20f641b78b06950f109c202850715721392459c089010601a44788051116e110420d846a8fdf24fc4a3894b12a6148404380830e961fbc5cf870d0e1224d417d831f061219bc4988937047608e40ec81fb150d1fbe29088f1116e225c44c878d0f062154425850909d2034c0518ae4816f02dc319460791e222dc006450f95f2251c4a585bd0b2a022404280830c0e182428787ef1166258c49f8525164e2af444b88990f1a1e0c42a884b0a0e13a4272841f01460fd40928469125a250c47680af084e101449b893512b6255c5f6c2a916c318a43824b27810a020c17d8321025624b255ec089010e2d82543c95b0ce6255a459cbed128e252c3f789630a4a143c2de8595010e0214459892d164e259c5ef870f150e24d40578abd09d2037442889370f120ebc40283eb17d30dbc15f4a878cde02240438085071e0fbc19c89310df62a1a593c525112e22643c6878310aa212c47684e9126e02bc49a8b2712cd2c565f6894712961fbc4b185250a1e16f42ca806900ca254c2f58be9127e22cc4968bdf162a225c44c878d0f06215442588ed09d224dc0578b2712692f7e043808505f60c3c5ef4b158112021c387870d0cde1d1c58a48b38a4a02240428083025604941a282fb014624c4274884910961e343c188551132141c387841f0cde1a4c4594be98a4a0214041874b17d12fb64a3894b0fde258c292850f0b7a1654042808300d201943a2860912a617ac3aa893f17d32d54496812b024a0bec0518b8397b61c325aac32103421c342ff887f96aa226a3f7c06900ca1fbc304874f0bd51fbe38f850f1296251c2de8595010a020c17d8be90c121fbc49a887f125a04941a580a312621c6c4a3894b0112020c03488f100a222dc5c189570836073416088050f122144274852312861a8c5c3c44108d12e0e35786971286256c2918427170e13a243fc7ef126a0bec29380af09d22124425884f0f1a1e0c3c388550fe221fc476893706620cd449f89310e36141c3378bed12b61a8c34b869d1286255c4af8035039a2e0a5f6c66f083e0224041842712861abc234895707ea2d460e686368fdf0bec5a8834306820cf449b892d126224fc06e85270a12215442d878d0f0e1fbc42488890e362fb44a1803517de1f444ab4bef8cde1a5c354895b12be07b4145821697db19bc04480830d46256c0f684e50cba0fd420f846897d30bec2878af9128e252c2de859500d201944a985eb0a421d3c38d8bed126a2d441a18341067a24dc4968931127e03740d0850910aa1e343e1886d021e17fc01a8be897db1c6c4a3852105f60214041804d116e0adc5f6892d024a0d2c05180cf012a24c4274870510a21e2440282c1057e07341b789570c761cc25f6c521015e13a4424884b0f1a1e0c42a87c510de142406e893706620cd449f893103422ec42ff8be992861d3435a895e8a1f252c4a385bd0b2a01a403288f101a62fbc4a985eb0a422fa44b1874f17da1c7c49a850f05f624b407e80af066213a449f884b03421e0c3e2810a97d3252c29080d3011202140418abd0a12028c42a8be90f1a24d44248897015e13945cf892d07ea24fc096834505f62fea5f7c0d3128e252c2de85950112021c04280830c122fb449a8bef12c614942848abd10aa028c057878d125a212444b812d09ca0bec1fa870f0cde11c44a1868d16292fbe4a385950b7a18245f6893501a6252c287892d0a4e02bc55e450f810a020c02688b70a1e03b419b80cf0259143e069894712960224042808300ca23c402888b7126e03fc048812d05f62fbc408878910ba14242878523083e250c23786af083611a25f7c2dd07361cf44b34bed810a020c03288f117da2fa44b18b5101fa0d0c0964be981a6252c04480850106019447885250a1221543c68849112e13941fa8be901fa04b417d833f17f52fa61fa894b0a4a2fbc15680ed125a2ff45f48943080a255c16881d912622dbe1918b6e97d30224041806911e211c4234866f08822fa43874bfd8112020c17d832717f71c3c498866f0d262fd6238894297df0214041806511e203ec07f832902592fb6069894b00ca23c4051809101fe2d444b1852515792e865c2889696df1a4c3874b618e1e1c343378749162b1bec4af4b07814602bc167893495f315f44a74a878d1e257a476c0dd0a1122ce23789428fd71fac15f48878586259c04480870eae1bea161c2c312cd21062e58622858701e4319851f10f21e3416186b50d3a250c420895a8fa3101427242c38e26013c31680510daa1cbc1618887128d0b0e2ca887f0f0e213c38c80970c5a147c02788b709ca10144a186bb17da24d43e881df05a103a603c862d0a3e014402780e90ac6251c45982c30e261ad436a863310fe1e1c42784e90b2a1cba459c66f0587259c1618b6e8fd72e143fe42c38a3e03a42b1894712ce01e43168051009e1b8c36a893b0e9e1cc4397838506de165449a84e9162a0b0a1fcc41f08d503a64a1851f00f20fe44a3862d00a2013c07487eb0daa259c3a7872f110f16944a747eb92ce1fac03c851f0eae1c7434e895b10821e3443c86329083109c3ab88550a0e16f439d47eb8112021c3f540e98cde1a0c5fd409780f2147c0518097125a03a44a388410ade0fe44a1484180f2))) (q (q (ReplayFast.packedGroup 6 0x7c20b441d803e107265bc01d03c1077e00e81de83bb00740ee4c81810a320265ac48108e92f4e00f8bd299671ac43904cb183aa08fa657c53311d932b612582a299570abc6394ca983420c4c1ea4ca7894e1bea44ec03d08dd200644e8800994b0acc1b34ca395a61c32650c18906cd1e8e3d18062993f094411f4c9d8ba21cfa64dc4b10c0532662de8740992f09b413582da8f3f012c434879e8ff30b6408546638cc6001a3ccc28d00961e643fc4831912a20c264ac26504c60b6a417c8a7105d324e36b8a1899230dfc3984c8f84ea08fa646c24d06c9322e0de82bc991307643d64c878eaa1cf2642c5db0e85320e26c870498ff107c63f4c8182fa055c0d94c7f896211a263ec6b10e391c8e35d872298f71d6c39e4c798bc61d0a63bc5bd0e8531d6207864a813f027c3c54835914a20d2639c1fb05e131c602d80590da931be26a85a50e662f44636c58b04ba056c56f805e98d70374298850a98d310f425286f698cf1c34632cad305792f0e2dc85b700bd16ce2d98bc298c716fc30184970a0d318602d805d0731317e3ab871a98bb14842724b0b8ce61c2c585865c98b70b44166816501992a6e54d8c59803e193a62ac48b0999314e3ab873c8aff1d5c2bf8b598bb61cea44dc02f16b115fe62a87571136314c2bf8c5787761cf22bfc9130afd31562f18ad898a71d5c39d85db13b9314648980769887006c00f84fc98571aa43294b5b87821cfa583cb5b057d226e49d87570a0630fc399836f06fe0e1449f89351846255c04480870eae1cf437d83b90cde1adc49b893105fa212a2bfc0770afe179439f484b839a212c600487b924e01da42ac4750b1d1e8e45287a290972c3415e4783803605945a341058036007c27f4103988a258c4ab8783020619bc3408b0712bd040e0268c4512c6253c2d0895312b630ac61f85a5128e140c52d8089010616545938c2710f6226444d889707ea1014496857511522274455894308d211c4425882110aa107c353869f09d2142c498895f02060374082893712ce2eac3a1893f0736310a615c747170f259c56c895e90f730fc4a785a5128e140c62285a114b6254c4b18089010a020c2ca8b27184e226444b83f5080a22a4455894310f6212c42a84e901462e1c2348125083e30aa60ac1c917b30dc415e4b87988a02dc4b147838b2a30fc622894f0b42254c2d2850314b6258c3c18b87127e255c339874b020e2264454887b016d2e1e4a785a5188a30fc28185a10b2a258c4a98a5b0f06259c4ab89630ce61fbc3878aeb913222a443d80790c651fbe3aa82fb0fde2f6449b48f189ca2c6431b478392ae19cc4a38085010622dc028896711e21d143a5893f0f0624b45c38aeb08363052575caeb1857034c2854b8790ae215445488ab1096225c2748c2b0e1d2bae0428083024a04ac051832f06760d1449b893515d624c2478c6730caa140c044808311e201a461383f5080a2e1c4a14c4f87720be2588c671080a112c58884e4989b0a2c3734c158112020c20f84271829312e15782f8909b22744264c49855e1c1243ec89d10f9311e3a78966988b013454f89668f8f22743e34aeb839a2baa621c28b07ad310633b8b50987f30d44a54c3d80ce013c11f4aef810e021417d8309060624fc49a876915dd204e413881298770bec0914c398eaa1cea61bc09d028530d64a784d9009a01a402887e10c0e050449d4c3381321f82618cacf10b530be044808311e201a4220846e957b14a455e4c2d8516082258ac339162930ae05182fb0259224e20f85069123224c4484c29897a112a613c709184b2e4c2724c238d92022404387610d521bf2589c4d30a2921464288b13057d2ffe34d864a97af0b7456882da8fdf0bec5ff87ef12691e9e3d380628f071e0c0438085104624d41c78bd707d5308634a864a8f070c84187831b127e24dc3c18934983f1b243e44c1d8112021c33786fa98330c6c386487f83421d2c2ff887f0e2118be191862f12612eae3aa8baa90eb21dc43a4c1782821f8260ac4691285304e11f836497fb068447685ff10db2e14436404d8ee2013403480650b4a16bc2f347718ee2259a5fdc2ab06cd2fd604480830cde1a1c5fa4bd9810e02143aa8bd897df1d1c2a0868d17b621fc3844bdb8e8e12f42a085fa96ab03cc59540e98a8a2d52026c051009a03a44b385d10bb616ea593c5370e112c560ec823a960f022404386fb0e4e1bda57cc089010e1d8434e86fa95eb2bd40314af3815e0b02572c535157b12f42fd480d913a2032559c1cd11130af45868ae2904714fc0578bdb0e1d1fbe043808505f60c24577893e8f1b03cc09547898a7e0c843864783810e021457940e992ce03a447888b7156624ea287c85d10ee2042074caf900ca01a428785e70b022c542de85950f0603a23c3c121023202823c1c75505872f5c39e40e98e0a252c4a3806511e224fc3f789630e9e1e0c314860712ae025c07480a105861c7408c892d01fa02bc1958934858719bc1614783928e252c4a9852100d223c445b895b0f1211040068783128615cc213850710aa216c3c687871092222427480a301420464076871d126e19bc358865d03da24c23c1c089010e020c2b786af125a11ac0d083f50c82139437e884b12be1e0c3a6886f0bfd1e264ad8947129614844ab8a87128615bc459892d0e32) (ReplayFast.packedGroup 6 0x104427c4d3f837e2aaa69ec0a909d134ee24f85069a5f1e8c6978a8e9a131694397873309aa34246364d39880e1e9269bc5951a6b0dbc3994d338e661cc43698ab49a6310146134d2f97e60fec3314d2d9a0233ea695c805168a2c744018b97015e14e401a84050fa22ec42fc84529a531e4c0f3821580720852693c2b110ed34962ac84390a31348e03d807f043109ae133826b0425347e29b870d11322c3c68f4d218f462a3c5f98d01080e139a68fc7a30f4e2a3c5f98d0107f61de468ec0a917050fee1fd84e49a370e643994d198ab622e268bc5ab1765340e46888b90692340a68ac56f19a92d3e0578ca9169e0afa689c19907a9344605882be9a1f002c0174d0d806a114a684c39316462b7c24785911a1213fa683c04b10ca1672636c7330e5e31b42c64c6f8b4a1ccc397825d09aa04146378d070da2017c0ad81650b2213fc685c4ab1969341e2d287330e5e097426a810518de341c0b2805f15be1644684c0931975341e26a85a509f613fc2b18d05891e105a681c55b0e3d34062cc8597155d2c3658682c099ff02bc58b8cfa99fb1a5c5dc4cef8b2e33ba67dc53917d533e64ac891d0f4933de2ca85fa99eb134c2a78cf381e6145a678c1eb03ce2a12677c4b70bf533b60de865299d7193c325825b03b933a614583d299cf03cc1794b899712225a672c4eb05820fd40de8bb899c7338c50a85231409338e290852913fd338638082f299bf1a7438e4cdd8ace336e19b871e99b31edc3cd4cd7897a114266ac6a30e35334e040807d0c0531464a78c5099a30cdc38e4ccf83461dfc3ec4ccd8b2e101c2724ccb99960c7c18a89869997263418c89a6999333241868319134533264c383031311331e25d84b50f49143606e850c998b292c34489a0998701ac03785e6998300c4016851889a3129c2684cbf8342180265ec4ad088132ee0c48142995b025c4ab4c598c6220aa60dc01d18b12f564d08a511836274a5e3c0710bd52cf600e801b05a1244e037806b0bd5143e284850f05bd242e489890a950f063407f492b8d0a1a3c52440438106010a493c92713120c1c4b44927863a0c144b6492380120ad248fc97901ba271a489c913144614cc4bd491b89fa059c27c49138a5615144bb490f953214ac454490b948228ac2968982920f0ad4016802f05ed240e02d81429203007400d82d491fb00c4017866c91f30b44167825903bd23d6351872091e7068418e83d891df09340ee48d5839618ca425c677109522de3b58bc6816f1a0405b48b18a462a1a006c8e3001922a646888a8914f233c45348a5918e229244ac8c11129222e473888a90ef23ac43b4869919621a2430c8bf10c1217645c885c9077237c41d482b91b620aa414c8bd1051209e4628826903b235440e48ad87462cf203bc8b700ed1f9645a87e4805700640154021915e00823f1c00f0fc5078600e81e0915709bc65640438032010a01fc019007d010600c8040807301ec01c403780f600da01dc07b007500e60118038806f008c01b403b804600ea03bc8b100ed002e0058076801b248c00648a9921e0032453c90b00192296481800c912b23f4006488b924e003243bc92b001921a6483800c90c323e4006485d91e6003241dc91f001920ae48d800c905323d400648279202003240ec91300191f96477800c80db01b4006406b80d60032018c031001900be017800c805700ac0064021804200323f1c8ad001901be037800c805b00b4006404b903a012a003c81d000d1ee640e87b880c721a4031479d91161e723bfc88b0efd1f7e445883a8f2b222c3ca4779912a1de23eec8950fc91efe44a87be8f6f22543db4793912a1e4a3edc8a710c11f3e45387e28f6b229c3da47bb914a1eea1f9c8a907e506ee45481ba8f5322ac3d447ab904e1eaa047c827011d1f2e41387ca8f5f21dc3d7415590ee05523d0c8770f411ec643b885c87e720a41f947af90560fca0ddc7dd03751eae3ef81ba8f531f6c0dd41558f9e0552047c7b1011d1e863d7808e80c71eac031479d8f52018a025c7a100951e6e3cd804a8eff1e7402540078efe001a3bcc779000d2ace3458ab295a319d45ea4a91804a2b42013c027152131a60188c68813f027404f4c3389ba30ca411c31b1045305e26e8c1681d31d2c0744bb78ed22eda533c70714cd02ae18980aa96770aac59d4c1d8cee30025cfc75118390a3e2958b9e81cf009407341a580fe0a3a0d1c07d034502d603e81a48027004c05a428d80fe0a320e9c01503a5039601280e483eb009c0fa442f805210ba219c029086510c601484308817005c2054409802e102201cc011007100de0088036897f020425f403b802200ea059c0130165078612681e099231d946484cb9867a1eb2656c0871959322619c8c8898ab022462a4bc1803e2f025dfc01f177d2f360168bcc89a3022426844418062110221ec031087910fe018843e8833007c20c40438056010a266c0890999133e04484ce8197006c06540cd80360332067c01b019d0a8604382a0853f021c14f42a5810e0a92153c087054d06c604281b0836f02140db403f805600fa020c02b008106ce04281b281f300b407c40fb805a03ea07ec02d01f907fe01781fe81ff00b407f4415803e1052068c01b01a10a8e04382a2836b02140da4203805e080a100c02f0401106e00f841a882f)) (q (ReplayFast.packedGroup 6 0x392e27e88a69c9304144534d198012172c40e41098322034c00d80190a3e042409288b886b30b141ac839885cb002439d873d0b7a063c1cd82e51c8a0ec4460833b00ee21742f18d1911a138fe27182c09c770024444870d1115306e60d88da9c4f23ac713873d1c7638fc004873b0bbe2072723c73d1c8b0ea41d789229c87132c2384e418d120734404c8090e1538fe03b8c57077e248a71ec5d515b138ee1de83c1124537c66f78df1036938be71088a89be7034c0c881229a5736944684d198012222444580dd061e0b7440887b1195d22264448e2881e3014c00d8019025a04a407881b4911322243a788ea9a07073469582c09777015400c801d046e08ec13882a291132224681871b0aa6235c004855b10ba1c746f988cf0e02306c46d851f0aae0bec05788cb080a38ec5dd88bd068e231c0d082b7066a0ad468c800d097a1d345ab85950e660d64712c73d11d5346671e88889777232c0e68bbb15c5340e0048e2f1c4a232c33788891be6233c28184051a32340c057853d17c538d62de8bab11d53106004869d0d6e20ec62088289a3322244638d191c6a238c71ec57f11d5346644482fb0626346438f4e359c4a232c4448df3119e101433780091c6a38e442e80af0a7a18c471dc88111062c7440382bf1a6e139a71cc55b1c6f0d2c38f4e35918e389446588891be6233c3378009105207341458e3311062d24403888d057a0dbc39982091c3a235a719c40516a1389633780091112155c35786bb0d461ad438f88db105220ec00681cd1c4a220c60e4e318516084a712c2fb111237cc46785030fea201c16080af1172340c19b88c711820a2c0f682129c471cf42f285e3076201da710c01b0032350a444c88911a21c0c00487631c42041439988cf06de388c38e871f0cde147c2b6856910ba232c7128895055221840578e31062e22f463e88db080a2f8a718c0091bbe1014717c8db0d2e1aa4716c83b1c571b5c0064e258e663894714c8bf1c4f0aac4624e2585ae37d4463830706de1c0c08288cf00120adc3f582b50b7a3892711c0091c4620723f5c527015e1fac4764e239c4622242e588ea9b970734342828b1b9620841e94e23801222243b18e210e660b1471182b51c4b2b7440e4e23858a015402982af06620e62710c8891c3f002470ec5a11039386e096812902fe06d2436cbe110da2b92444c88911d538662908e1783422fac70acb730bfd384e44a82a9117d384615588be9c1f10140e688f0911323144448009153e1d3c706805300ae16ec2ef85e118ae01da706c5a51039382e1d488c49c131d6c39f4e079a7a073c0e38e058162380e20383ff1555380614588289bff14844768ab919f537f638181b502fa37bc2c64889911223aa6fcc4ab0b21222602a80530e9e1ccc44482a9055e2dfc1cc48898e9e1ccc1b788d111ae1c0c08288cf0a42014c00488c11bea231c6fd88c505560d64430873f05fa2a1c6f7888910ba03740d088ed1bf2217a444c70100360064004812502461c642b7834b1836232c41488db039a2eec4444dfb8b7a2a7a6fcc30700121f2c08580af1bef22fc15588269beb00241c7837f056937ce381854d188537c60c0873e9bdf060c0da4d938e9a2af2635c5491b2530c60e7863285c3142c10bcc310cb900d60f680dd084e19fc01a8c6b10b6217c3f987cb1026085c08783cf05c137b635a84709bd712942204de9885610b45424de7872a0e5c02f4ae78e621cbc1ca839715cd37966da8a5497231cc4397864d02d22e426f1c38707122f0c02f848f0e5d378663785a50e661cbc1c38389091e017a6efc527015e21442754ddd8dae29526edc15d06d537662938bea9baf09441b54dd586ce093c1b64dd397f60dac13b8c9e9ba307643264dcf969222326e6c2dd1b7a0e7c3d14dcb90fa18ca6e4c3b906c9371e4a9800b15312aa60e38aa89b8b00a45578dbe9b870cec3d64dc1830a03e26dfc49d02f22a3a6dec2dd04d20b7a6ddc4210a1536e60fd8335046d36de05282be9b6b1b5c5284db38d121c2a6d8c1af025936be00d801f0a0136b62a38531145536ae2af8b689b531d9c3994da78a7e02bc60c8ad395a60afa6d2c5250a11368e34089989b4314245d0870c9b3f1db45b44d9d84ba0e626cdc6851801365e2da873296671b445994d239a4607344aa4d919b2e36426ccc01b003e233c2d785009b2f0214044804d0c4d36562d78d9389a613ea6c8c085011218926c7c029004a142a6c6cb230e652a0e3148a82952b154454a4d8b8d1e1c2a6c4c2870dcd361e2908506904b16544124d85863a360e0d083d69b0313e46bfc481082d35f666b84fe9af7109c2254d798f261e6a6bbc4210a0d35d60cf81510bfd35ce269854b09f135c631486c4959306f45644d6f8a9e13ea6b6c4d50b4a13ea6b5c64d0ca21abc20a4d698102331a47ac56f11e9359e65d85909acb12a423a4d599ab2162a6b1c4dd05621c126b0c6950c521b243264d5f8a5212f455e814d0c05357601a844e9ab7335c2c84d59831216420d1c1a30f3a1f626abc60308f617fa66bc1590126032a011c0290046335c4824a838d322a0a6aac1bf0581354e2008452926b24d400588609aa314ac5164d4f82f216fc5474d4d8cee18da6a5c5451831336666c80129a9302342844d478e02199a6a2c4110ca5350e07981289a83) (q (ReplayFast.packedGroup 6 0x310c46780af056e201458e81011c161d8c38f871b069a1aec465853d181d2b0e2a981011c160adc3b18e450e3e1c6c057834d0cde1ac435d88db1196101429e84e71586213a705ce0b11d5340e0578d029cb707343458ae29cb307245574e27803e0074337867d1c4d395e1a28db09cab2e842854e53803e007435686529ca3007c00d8e4d8b4a392e26a84fe9c930dd43bf88189b33002445385611b31391e34d8bb89887134c6214e458012229c2af8d989b63006c00c8db09c471d547114e0b8eaa382c39e4e3b8cd6237a714c0e30a11389e5dc88de9c3b00ec0864e138bae1cfa6fec3a906fe0d92695c2c5003600741c782d29113147c29d85411b32235a172cb3d117d0b1600488891116389c00682c511d61d2445282e5055234aa6fbce1d0e650b9600488891116389c00682c511d61d24452874505ca1cf2695c7551c8d2dc606980f31a550d6618d8da6858b00245b8800906b20b144528c3911d537d629284e8998f0f5c0a583d298371b5c41d42c586b20b1446b88eb12471d4c39d490188f211ec27247d38f420f540a6814909d11e860a9849b829e13a2162c7d30792002424d8e53112e2a8c3d082dd01a60b6c1ac8e27001a1c0c457800f058a12f4434887f120235a407180d9115222e42ac851692031e84004849b1ca6228c3b9819f07aa0dcc6fb487f83c6015400c801d04c207a40f982a3117a237c3538234858b002424d8e53113e224460d8e27001a1b9c029887f0b2a17bc1e48009103a37f4444849b1ca6228443a8e55119e22d400787d31a021ef4726889715461e8416d81e305ba034c5c282c51c4e0034457801b0032007413e8c95051622f411a89010c0606640d08a8f1172039c09285030a0e15c421686a711bd240643f849b1ca6395446788b5001e1f4c680889715461e8416e88af02ee1284547487f8012126c72988a110ea39544678e4d0fa6225c55187a105ba034c16d8899169a2c3c1628e27001a22d4457801b0032003c30285fb032205cc0d0819f1172048c43f8c9505160f4445e833f10c20af40dc84a11a5d21fe004849b1ca6227c4488c1b1c4e1b9c00647d38f42002424d8e5311461dcc713800d051238ec1e947a186b20e6c3a188ea86b323ac1ac849b85ae0024444888b05f6384c18188a5117e37d4480435980120b5c60d8e27001a22d4457800f1ca6227c44b88a311222a8c3b98cc71c920e6c16e82e5118e0d6464b86e707ae0f4c24d816f06de052c71d87a30e6635a43e985950f4202d21acc2d705ca231c0048e53112e2a8c1cd82db03c6389c006805500a6006400e827d051622f4118887f0b2a0d64399487f8032007400488891116394c44b8aa307360b6c0f1827d1c4e003414588bd04620a2464a82dd031e228443a85bd05ae1e8445c833f12460eec03b85d50bc6235c48785ff0bf6067c71447a18b7a306c004888911161e8406e887f1152174446b42e59c8a37d417289009c931cf4663c0091ca6228443a85bd0e061d543a988c711ae3934663819f0bfe16542cc8e48998f0024713800d1836394c44f8891112e2a8c3aa88c7192e1d4c46b8e4d00a637bc4518773170a22645a68b0f198e0a2410486e7096a38ec1ec85f9103a002443480490b7a0b5c16288b5115e006c00c800f0bc2176c46880ff11da142428388b901c6049454787a70aca1ed441788cf09d2139405983f1057a1de40e2840a9c7700241b88df6998f0024663881c9c53002472988971546389c00688b5115e003c25a84bb1ad22fcc6e680e3115238962ed881c998f1d4c46b8e4d0012394c4508875112e2e142de8e27001a1c0c45a88af001e17842ef85db00ee234413085090a0e038c66385fb093e165454781051a02233a6b2c4b10dcd0b1600482c516e3225415788c496971dac39947a1801222244458703003e006c28f853f1c950b16004888911160b141818e28858b1c0c00487a101c2035445488b9058a229c2a78c42858b1e8406a88b900120384454808d01a6389c006888911163594162874711ae15565b888ea858b0024162855516962072162c0091112222c7298899169a0b5c029801b0032235c7268b830b2a2074399836f1bea0afc6fe88bf058a048a6b2c0091112222c3d080e111520234069870300ae1d1472888eb11ae39345c18595103a176c28e8d650b151e863d088d71c220024444888b0f42235c71288cf183638ec387852511d6393e5b888a89c770024444888b0f42235c71288cf112e2a8c16e839b1c7614944548c9d11d538ee44b8aa305ba0e6c5c287a111ae23ac39f8c9d0b7a393a712c0090e06007c00d84ff0b3e20723d0c0091112222c3d08e27001a1d1c7268e3b112e2a8c16e839b1c49306e0048e27001a222444587010cde1a0460d4e118ea623aa3d0ce55119e00243a28e53112e2e1445088eb0e06393472b8e590a1222a440e85db0b1a04bc3d088270152384272cc7451ca6225c55182dd073631dc4754e579c9a233c3a280091112222c2ca8d1d1c5139560048703003e006c70684fe9ca70024713800d1112222c380801f003a2a0446d864f0cde1c2a728c7030036006400480d301c2035445488b90aaa145c30a81249c9f14244684e279c4e23aa5ecc1cf17b1384e004888911160c541848e129c9b0024444888b0e06007c00d851f0a6e392a713c7511c4d) (ReplayFast.packedGroup 6 0x3c403882c500aa08fc1b6420d9c16231c46082fd058a00241ea836f1c2103c607888ea83a70dc468040f18012389407841098e9a1d2c471857f11cd03c65928e0b0352014c0da80f1181e042454f88e68213382c463837306e2111c45c81d3119e06a446b88c105fa0adc00d801900120074383853702121c3413e83d1112e2a8c16e82db01a6078c09281230ab20d3c11a881d09b208321fdcd79006d083606985370e1a225c5518c95114221d416288b5115e003c00487050a3a197c21f883b092a2b640f88d1f001a05dc5bc41d38a9e310a084c7070a0606a446b84471172230470588c705fa0adc45a801b0032003c29b870d1132227c44b88a111462c3c5a68b97154621d43b982dd05b60f5c0698199024a048c2ac834f1196081408480030152347427582c10b2e10143cd87dd03a5042645a88af001e039c3de87c11a022abc3ca87df096e33bc20083fb006e198c22681f1093a10ca078ce0b0352014c0da8c0f0a0606a446b84471172230470588c705fa22d400d8019001e002407882dd01a6049428f855b0a9e222c467870d1132228c5a68773057a0afc1ea83d30212091404681991a021ef407340f191ae231c004880d1026208445183d301e2222c386851f0a6e310c45340f1918e00242ad857f01e200341a58e00821306a446b8e0b118e230417e83d503320f4c281844711720adc00d80190012034c08481250246156c2ac854f069e222c46588cf040a1c3468e8899112e039c5a68aa30f7a0af416d87cf048a06e41068d3103a506a64758009035222a42e88922835306a44758d19089f1d6439d43f7847e0daa0d4cc6b119e230428185ef088e22e470588c705fa00244458525035215ac46588eb0eba1c3c44c889711462d3455187731a22185c1fb839d192a327405a87d50fae1e4c2274c9d80120f5c3a2874911c63274413461785fa0e7c07182dc87ef382c46388c105fa31ac4678009111614942818447117206a42b588eb0eba1c3c44c8b4d1a22225c5c2889f172e232c15b88b5115e006c00c8d1b0f222a3c21285070a16126406980e10896114420083f7006e08141a781230c36185c69f8d35057934fe45a88af001e072469f4d1b9c16231c46082fd18d6233c004888b0a4a140c22388b9035215ac475875d0e1e22645a68d11112e2e1444f8b97119622d4457800f089e1e3c3c987a3084a141c285849901c2112c20083f70f36198c1b881c3057934461b98d10889f14943878899161e22d4007844f06de0dc45578753080213942ca87328ebb232c33786870cf61a3446d88df11c618a43328e3d087911ee3ae873a889f14943878899113e2d345cb82bf057a02a445a88af001e113c33181bf038600dc68d444f916a003c1fb842109ca112c227847b1cb200da3e1c8af001e0b640dc87c2841b09f40f18019003a19bc10682351179354e3868b3f07a9346e55789011aa5303e1cd87428c17064409241a9856e382c22388b90a06303c1a780091116231c0d487450e92238c4758e430e760154029860b193a346a728c70f17422f82721c01b00320024709c12501fe2a1c0c587408353081463588cf0a4a230428184471172382c46382fd116a22bc00d8019001e00243868899112e228c5a68aa3170a1dcc0d4812501a603fc7098dbd05be1424285816d06de127415f82bd0f4e02a40dc8aff1bd207d20d4c009104e06444608e0b118e0bf40d4836f07aa0e6c4758e1f8ea61cf20d4c447117206a447582c500aa014c00487530ffe05141b3836b077608fa709c503058a002407f8185031638461b388269b7723ac64e88c49b4f007c00c86b91c8531ae22388b909c23662607c01b00320024094812d02fe03fa428c6a50e411f0e6dd8662888f002470588c711820bf4223888b0f86235c4288595181e31ac1b78e110e6531ae45a88af0036003c0048da7114e36bc635851f0aba234460c88cb01ba226444b8b4d15462e146db82bd05ba36f416f850b1b7623b40dc86631b7d303e15b88c700aa014c3a2874911c623ac6078399193b38f462b8077077a384a607c0091bed2146004881d0012382c46388c105fa201446787c311ae0adc02a80530b42303c3a288eb0b961ffc1b7839910a222a426c8c9d06b61632607c0091c16231c46082fd088e222c40288cf0a7e02bc5c147c38012111c44588c1056e382c0808351118e0bf400c801d0a8a1d2c0d08c19112e22844518aa3168a1dcc3e182db07ae078c13e82311052082c08880af15852d3e5878cfa8f870024475839b100a233c3e188a9190a2072402c0091009111e22388d71182382c46382fd00a6015c0048c0f1152377c4678e1f11d61d3c2bf800d0e9a2d3c1b7873316b216ea70fc39b153a23aa6efc54d1885303e22388d700121f0c561c8a7100b394440e47c3918203742968e0b118e068417e88b5001e02bc08587c50f862c3c5a68aa3170a2fac15f82dd1b7a142428585970b32154e1b88dc4888f230470588c705fa00242a988d101ba1d8c72280af0a4e2b0c3f58851057e111c2de8595100a21a45a28569021606443104ac39c3e3972223c527015e377c15f87fd100a2e145a2844690a302bc293885117d5154e2a98c43119e2b0c2ca80af0202230470588c705fa0adc72e82bf181e236c3b1871f0e361ac41a64e5d86de1d8c3994c0f8aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x239c444886100ee231c1888313117a22e43ef883b05c203dc10e86bb10d10b860138053003600641e082e105de048c543812885c3015400c801d046208dc35b87c2843b09a446d8675004e0b1417982f101a603cc0f188d1084e0b8203bc2e510ae0bec30588e7004e0b141d7875b05e6034c03b80f31182234203bc02705f60b141d782f105e61d6c004888910c2217418b88bd03ee03dc10e83ed02fe03ec03b85e30e810b9630588e711d6009c00482e5114a0ebc63d42e580120bec4448861062222f443f82e50e392a1e2b681b481ef0b1417d802705e6034c07b88d111820b963ab82e481ef009c17d82c505e207dc17980091112218407980f710ba01dc18985e31c122292460cc990a1122261628b3c90ff09a446d8b490cde1aec408cbe511951f7e0138019003a1a946dc460b8c160bec13488db004e006400e810711be1f7c45e81fb046e19bc38447df84d2236c34487088c170bec162801b003a20443ef88b9112e2e1417d80270c16009c43f8e3516e121fe01382c505e51f7e004832106361f7c452481383f631cc3e182309023231c18a880d85a222fa3efcd2b117d1f0e13982a28c431494386426980121f0c44582690faa238c3ee862111491f763ea88e30e8a009c3a588d711d638f439e87d7877e0f0403b47d58e8a009c0048749114a2dfc47547c380121f0c41d87d51c5518960d886248fab007c00e87d684d3007c00e826911ce1f5447187d78d9230aa3eac00904d2239c3e18c1a840309e410047c3803e007467e47b1804e0b1400d801d06560b42172c75b177509a63d888df003a007c5dc86991196002434a82691052389c004800d05ca2224388889f11221f0c3e7ce0b11491f361d78c868f87009c004828b0412209c46b88eb0772387a3d8c0091c56198e01388eb0cc61d7e3a8873c8ebb009c331c3b91189188601388eb0ebe2dfa172c2c505f60c64172460b875e23aa2a9c51f0012234448785331cae22e2134c0090aa620ec71586c91ca5098e1348262837306e415e426384c60f4a2a9c01f003a391a223cb0f0fa110ce3028499097d08362d085cb0c421cfc0c081b083a7149c47641a98012149472740f18ec22d4a013c027011f22fc162801b003a0b4c1c288c4804f23ac07888d10352235c22388b91c16006c00c8009104e009c04781d310221ec421988cf041a14841dd83bd00ee03fc09281230ade0d2c38b8719119607fc39d85bd095a2f8471d4433804e111c45c85670865083670581a9004e023c22388b900360064106800901e22a1c3a1420d824a048c38b873c83a7382c0d48009104e009c04784471172006c00c81d3024a048c2b38717041a014c02b873d0e660eec1de85bb00ee12de2ef873a841b382c0d48009004e023c00d8447117200640e98123024a15bc1a588291196159c46787190e2e230446382fd003e00741b7873d07360b6c0f688df17722acc46d41d3804e002407880ff150e062c558408f80a61d3c6f8402780122b0c0048e0b118e06a446b888b0e96230407888d10a560bf438688971546228c3b9875d041a182c5c28899169a2c3c45a88af001e344404782df0a12142c0138d4f03a6198c05484e50f8610042a982bc811f03c44688009104e382c46381a911ae222c3a588c10a560bf438688971546228c3b9875d041a0e6c3058617114221d45c28899169a111c45c82c5116a22bc029801b0032003c0698125011e06440da817d18c617fc1b38a8f06de12dc680420d918206a422388b91c16231c17e80530036006416e80d3041a0492305c8c1088e22e470588c705fa006c00c839d192a36f41eb80d30c151d7646080f111a206a446b8009111614ac70588c70e960bf438688a110ea225c5c28aa3088e22e415b8805119e1d74102834f0f9a1f3c1ce81e905b51f3e70588c711820bf407888d10352235c295874b0e1a22645a68c151a22225c5518617114221d458788b5115e003c5478d1f1a022abc0f2890105b6023c2fd47cd8a56006c00c85bf18c637cc6d2475d81e206a440285711182234446b8009111614ac70588c70e960bf43868897170a2a8c45e875d073a0b6c0f181f310fe237c3e687758b7a2b623aec8bd1c16231c46082fd01e223440d488d70012222c295874b0e1a22645a68805119e34442b888971546185c4518773170a209c1628055003200743ae82dd05b603840f187bd0eea06e40f882bd11be0dbc35382350f9a16f456c88ab05460eec1b247cd8d4e1f06283841f0cd51dd6295870d112e2e1445a88af001e347c2df85071bd210a43ba81f48f7b0dc415e8795848a0f4a3aec0f1035220142b88e0b118e230417e88d111ae0024445852b0e961c3444b8b850736023c283841f0eba20ec39e80090ea238aa3aec0090d4e20743a185e10bbe01dc099c1f90cd5023e1cd8c76804f382c46388c105fa03c446881a911ae14ac3a5870d11322d3468888971546185c4518773170a2c3c45a88af001e0b7c284850b1a9e16fc3e687a7026620e4047866309ca0fc401384308cc722d400785f31a020dc425bcc0b0579074e29588b5001e0afc0e984e8811f02a4047420d832206d40c0817d041911363a5852b06e6067c6a9443381e206a422388b91c16014c00d801900121d3c6f88e1281e3231400480f1086604fc40e443381e210cc1de88ea8867) (ReplayFast.packedGroup 6 0xadc080820506ae0b044018ac104da03c4471426d84d2366c46d420b8d46007c00c84390aae11b2007c01d11be01dc45e81eb113222845a2800e83d700240138663066a222c03b870c801f22f4057826911b622d400f8019001e00245a682c11a22071c1058407080a0ffc557886903d61e4435388a9007610e4088846d0342154446b420b961e13aa00ec009004e198c00e832710c22304463833511160ccc42e8805119e09a446d8077040a041c44c88a1168a2d3405781051a222d243398b830c6209a446d88b5001e101c2028aaf0efe1e44431803b022206842cd41eb916a22bc0078bf3155e2ab43c880d71c3904161b881cf0575007600481050dde00240138663003a0cdc42e832b10c2041446288d104d2236c41488c1118e138426f8b3d05c220fc42b886f11ae21fc0d0875c803b041446288d10caa09a446d80091116041c44b8b850c4a235c23d885d003a141c5f0841f04d9007631288d70012222c08288c511a2230446386550cc60b1400d801d02020d5c169836f041606540cd81eb083e109c136c8691566157446782e109bd07ae13488db001220a446288d1020e225c5c28af711461dcc44c8b491182231c03b8027058a22d4457800f1616142c0f181eb01a6035c54782f919e20e6c1e98285040e2abc1fe8d4c84170b1400d801d0cc62304080835705a60dbc13488db0012222c08388a30ee6225c5c288c511a2231c03b802707aa0e6c1058b0b0a16078c06982f8841709a446d80091116041c451877300ee0b1400d801d0cc62304080835705a60dbc46383d502f20f6431288d710522314468889f112e2e1457b88a1168a1fcc44c8b490caa107c213850510d2043c559820b0aba09b44674625820a09a446d8009105219dc46288d11116041c44b8b8515ee228c3b988a1168a22645a488c1118e198c03b82c50036007431285c1103a1354467847b10ba0d5c0d087af05a614141b7810b021e23cc05686348c4b041400486250ddf229c26a881c8c4b002413488db1116041c44b8b85118a23445f088690a0e107c2f788a110ea2304463801f0032138423d885d0aea068464d8468820b2314468800910522304463826911b6007c00c810511ae1894270880d1116041c44f889711422e5c5c2887508f621742ba81a110fe21a4377850718fe180a377c00904d2236c41488c511a21894406888b020e227c5cb847b10ba21fc43484e1020a15d432a801f003216f447587af083e11a423686bf0dde1cea406c8c511a2189408288d7001220a446088c70cc6009c195833710c2217405781a1167a1f1442b886f17621d76434880d11d61d743a78c98901b198c00f80190a0e180c20f84b108d21c64235462580122b0a082c009020a207223dc26911b60024414866300ee11ec013410584d2236c00488290cc601dc0138105119e0b8423dc3370652222c720886085c32314468826911b6002441486770cc6009c42e86250656222c083889916921ebc170847b101a0704319447b8dba23ac47185cb08f50b8613488db0012198c01386250656222c08388c511a2225c5c282e10a1109b646288d104d2236c00488290cee23044638077116a22bc007810b021e02b4053863507ae084c13681c11bd118d613488db116a22bc007828504fe083c69c863485c316f4013800911d60b843a1480d916a22bc007880c8f5f2314468826911b600244148107112e2e1457b88a100ee22d4457800f0a162c2c06d80d719e20ffc3d74ab384d2007c00c8ab28c4b002442e88c511a220a4460866304d2236c4308357167a20fc43f88690ad2189243fc677084e10146ae46259182231c004882910c22cf4446883f0cc60d5c46288d104d2236c33b865510fe00341458d6500a6007c00c847108d21c542208cbd00e6189243fc01f003221fc6f641058b3e0412462c8c511d52cf613488db164b2d2460e48c5964a231401383b919092c96004881c956711a423684cb0d7d2ac61cd873e918309a446d866300ee009c0048331064a0cb444588611c8220a2406c0db01ae37a2331ce0b0cc51f0e388889916923002331c6631562232a331c8c700121f0c445880d0cc600345dd882900ee09a446d86810e22227c4488897170a009c16288eb15662344592841f0a16230406988df05e610dc3eb4b2580120034145826911b61a0400f801916492ace004800d051609a446d8681003e00645598b259aca11aa559c26911b6009c1628009083e10d421c87d710760bc40f18b0a8faf1f5c0134ab180121f0c4458805119e01dc13488db0d0e1c44543c89916922f9a460c07704d2236c01382c50a162c2c0698b8a90ff09a446d84b10996232c2028d7a90230684085480d858a006c00e880d00ee00243e1888b0cde1c4444c8b4904d2236c40288cf10fe238c46088bd0d722042460c66f04d2236c00488c110d21a7c60e883a918309a471988da90ff01dc00487c3111619bc3888899169209a446d887f180220a243fc6e30012306c01382c500aa006400e88128f8723ac3acc8c50e9e009c30cc3b90e79182e0cc87a485df014c00d80191c350b962af87590e3d0b861dc882680ef002403b8ac2843b009c3b28b6882ff009c029801b003233742b3812d025236bc0bf86190eca06d207bc0f7004d01de03b88ea81ef156c710407785ca215c00482fb0c16)) (q (ReplayFast.packedGroup 6 0x181c5998e0d0e0600b4018855104d2007c57884110aba13fc66181590b2109a6004806f058a1b4423a860716663834381806b198213ec0ac81650b221ccc66187530bd9007e0048e0d058a1b2400687030e0200bc018801f043b13fc32286691835007e0048e0d058a1b44364800d003e087428f8709114221d42a8870700de11d43038b330e0601ac0ac80c502ca1644399860d153215e42f482690eaa22922a8c0091c1a0b14368806f08ea1c0c26fc58b1039007e3a2801e8997383416280090e0601bc40e8ae10b1511ee2b280ca87c318b43718e0d058a1ccc177c25d0e061b54638840d09f213fc2b282c7858e032a162ce0d058a2072046c08d15590b8612a82a2843b0024380802f006219bc33c821c858b0b140478876858b00240358737058a1cbc17788a50e8a0b8400687030e0200b4018860707c21d3c5828739111623f40bf883b0cf21c2444c8b4d08f613fc27d84df0996379c1cb84811acd137e0048703070e0d741c485910902017a265c009111605fc006883b0cf21c2444c8b4d06de22944308315057a06f44518773153200bc01582b518c2241c265885d0af20d5c0d0846307b209f411a44cb8e02159419984170d8a193223dc36f01460b1c4308315057d0f86004870300d601bc3b785eb0a9a3302177c009071e0f6c1f0837f120d0b86706879710ed0b16381858d15ba09b60ad814284d30024381802d006214745958af10b7a21743f3886882ff00240bf420d841a1d5443b421d8cd220ea106c009041a0e3c036821d04d20ce415082570e6109a6004821d041a0e3c036860716d61cc412b84910542017c36a816703b20b5210ec21d10ee0ea4413421d871e0f9c1f5833b043a058c399421d80120e3c0358df7036508460ae8144841b00243038bb71039082e1818c650e1506a616782d30682077a0bfc51f121e1c0c660408f8ea61cba03bc40707fe2aa202bc50b093a1422029c63311aa014a02ac1cb00a707045554027839a0b0200fc0090c0e1d246c688a480370cb41d18caa8033071c160400f81ba042a004c8eb001e1d1401380090032235c3ac888b0e96007a00cc0190036003c3a2805511ce15a466a4019804e006c03b8503001e1d1413482c500a6002400c805511ce39142b484e119b62da410684df0f150156013800f0e8a00240bf801e8033002446b8019011e222a00fcb7f114900663d88027003601dc281800f0e8a0154029801f0032015c39d873d197a1f5c1dc83af094e177c1cc84690e66158c2dd401b80122b0c00d88ca82ff1f74007401b801e002400d888b0faa238c3a2808f1b76235a084cb9309d5023e00780090e961f3a00dc26911b6101403b801b001e1d1401380090f62218408488b919a2336c337856d11ae023c4718c410d3a21e4440883b170a210c2138be10bea112a084c0090f62218413488db080a006c05784eb02120b844144109909e2b0413488db080a00243ef883b0cea18c207bc0af05c101de00488a900ee235c00780f7118e042447540f7801222a401388eb1c462eaa047c00f00121d343e74077801e1d142aa401b801e1d1401380090a3e006c45c80771116023c4548e21065e231c3a588d711d606a46cc408f801201dc445801b1172140c2928d99121d01de00d88b90a3e003c3a28cdb004d006e0048077119e149c29f85391152239c46b88eb0ba22a7a007c0270012003c28f801b117e023c19583291116217429f8533114e310c454408f8036222445f401b801e147c004808f05f6006c47380f7117205fc467821d042221a446b8db1118e0c4445e8da70d762eea07bc0f711a2006c473802700120c4c293852d114a229c46b876d1b5503de00d88e705f6147c0048ddf01ee233c42e821d04220c5c189886911ae22f4452876d0e45006e17d851f004e006c00c8009062a0c6418d88a5117a22e46a18552811f003c28f8027003e006c00c8009011e082c445853b0a7e14dc29288691172235c45480f3024a09b446f84390a36184c234426d84d2236c004820b1116003c047853f1172009c28f85251152388419988290d121c2c59e88988417023c007851f004e002410888d7041622f419a821d10d2369c35d8bbb0eca1c92108c027001214e429088b911520cdc07b420b801e147c1058210843b147c01380090a7a148c71788b884231d8c38f420b84d2236c0e6808f001e009c004833710ba14f429380af10d222a4105883b161a3072047c00f0012229c03bc51f1b5e00242d78c43121e2344047807711cd023e28f8009121e087447340778a3e009c46b852d11720cdc177400f801209a446d80270cc6003c45c832910c20ccc4148337111601dc34487c2801f003c04741eb830a03ea00ec6810e21003e0048ac304d2236c3318077004e0024057800f114a0cc4196888b10521a240e68ba2801f02bc13488db056e040400e88df0cc601dc00f801900120f240078371020a200c5a68ac1103e22640f5882906ae0a1447982e111ae21a42b486a308e2132c136800c801f02bc13488db00ee003c0e68b17015e084427542e1880a2c6c72d421180ee02bc13488db001e073458f881f0f8a0f2433182b7020208141ab8009080a21a4160880315822fac2ca82e10ad21c5c46b81a102221ccc1b783d9042218ca170c0af04d2236c03b800f039a007446f83c90cc6) (q (ReplayFast.packedGroup 6 0x1d4c4b349078d921bda47ec14106d5236e09080d091671c0419682f2910f02f42bc4131908a12fa027c04f12ae18a44ad8a77009e308c4ab404f9166013c4af8131110e252c027895f0afe259a459c1311166158c4a1867511b6256a459c66f0c5a04c446d895b0cea250c2ab88b291b7013c57c895e809f0144622862d0dc6013c4b386d50eed1fbe3418be48aef162c62842ed82821642098cc4712ce36444a9871b0cde311437f80510262257c5a986a90d6a256c4ab8943082e13e44a384050a6a15fc4a586310e7621e42de8b8517c104c6371871b188a013c028872f0c761b52026c745009a258c622872f009e0144098895f0daa0b0e31482ec826301344b1896715f2256c611857f1296255c3a28c450e5e1bfc04480870e761bec2de866f0d6a250c21381311b22254c2948d0509f2251c202850704d318c410ecb4910ad04c6026896312ce15fc4a5808701121d1437d866f1846221c4ab404d92ce1d14026895f0e920b0c49f404d8e0e1d1437f8089010e0214041804f00d20144098895b043a1b2423a86070e5e1bf461a8c3f009a253c2d086ab182e1694619859312a629944a1857114b21d2c092893f11fa24b210ec06700ca01a40818269127e1d2c4a9821d18a109a661e87010aed04c63808067009e08fc134894b026224fc2bbcdfd127509a63a280510c522fdc34f84171286255c56c85bd02062e7c37f852f0aee236c6c884f9127e254c4a387ef150e09a22bbc9430a5e140c4ab87070dfe02140418cad00f213fc319857710f22b045c2889f0a121c3c0698c3a91fb2f7c33d84270e1e225c5c2873b0e7a16f41d7850d126d236e3a2874b11b523ce096812b012203fa475c08501060bec317892d025604b4473c0910c0d238e06384fa91bf140c04380850106019c03280690e161c2417d85250a6614bc4a3892d128604b409580c7017a24d407f8315063224fc49886a71795236e6c8895291af1adc468c3350e39233e1c282ab06c9085644b8aa305be038406e82db02ea227c3f98427192e37a43d181c10f1e0852465c53b0fa1080617a820105e5231616882cd02ca2312463c2ab059a0e0e1c0838300bd231612e805e91831a0438448bf8566225245ec49102d2017a45cc2ab107d22de45785b50b66154c45ac3870e6122be399872f0712154a444c75510ff0ec439e4841926e002c44a483f818e0b3a40fca8115aa074240ec0c101920512406c4d51bf22f42402c52101621f745b984e88fcf24b4005885c8fbf0bf416d47dd833e16642ff47d788e237ac23647d582ca032a3e7c463178108763a9821c8f872e7c5ee47b185121e9204bc4ff012e13e21f8c3f10a0d00260048ae68f5f00246f0478b8012378a3bdc0091bcd1d760048b328eb300245c84723801231b2377c0091a650e4600483908ddb002468746eb80123422036c00900d9198e004891280d70024035402d801200b2037c00900dd00be004802e8c6b00246604031801200c2312c00911f9184e0048bc28b6700242d945f58012316a2f6c009179d15560048bc48aa700245a3455180122cba27ac0091769137e00488b68997002459143e380122eda1f0c00915690bbe0048916858f002455b405f8012017a162c0af034204140888d2d0f2200ea134c70d0e1e1d1c5cf895e843b0224042884082ff05a40ae836882f7381c274401f80121c0c380802f006200ac30382c51c1a007c415817b0a3e05fc334883b04d215742b18a99111619cc10e800d165e22943a5810711322d243bd84ff08d61e0c3758732843b002400f882b005e00c4380817f0cd220ec0bd82690ac6222c339855d1532147c162802b0e8e0f84083889916921dec235848b043909a670682690e6613d40048e0d04d21ccc3a28703058a007c68284ff005e00c4380817f0cd220ec41588690cea05ec28f806d0056041c44c8b490c6606f416380590192218460e8829046a08dc37683e305450b1e004802f00621c040bf866910760b143038b471c5509a60048e0d058a007c01780310e0205fc334883b0c0e132c715417f82f6007c70682c50e0605fc2b185670e263414163873282ff05ec00f8e0d058a1c0c303817f0e6609a423184ff0f060bba134ce0d02fe1ccc00f82c50c0e132c13442c789fe059416344cb8e061b343c1841709fd09a60048701005e00c4134417f8012007c1628701005e00b401886e902fe22a457882698cda1af20bfc00902f61d14445801f10560b1437484cb0c1a2a642de851f0cde1c24451877311422d1444c8b491c1a138438187010fca1f8c28189130eaa23f445286bd0c661594231863110ba13fc0d080e90642028c605810b08fa341c06e8147112a0aa4065417b8012007c4158e0d058a1c0c018802b0c0e13e41fa848f082e05ec5a3800d05de1ccc3a2821d08de19bc26f888b03a221dc5608753113e05fc384417b80120b143818e0d09f2123c00f841707ea330445484fb105600c401580c502ca21743998745043a11bc337817b1582227c13484f59116137e3a7887684d314cc384421d80120b1403786eb099e1844265401f80123834162870300de1b4423a801f04d2137a00fc0091c1a1c0c00f888b058a1b24006860716661b4c380802f006201b4015821d0e0213d406481650e661d9438b8713054608e4675401f801201bc16286d108ea) (ReplayFast.packedGroup 6 0x134c26a8a2097eb19b4333869908792fc63ae873697d70dac0c3814497cb1c0c06482d286fb0df41bd805e97bf1a6449f4bdd8e6e2f5e1c4838700bd2f3e399872f07121d725e5c3870c2522f63a888ae916f1d9c45b479584921e52435c0bd10d5007600e88bc918b007446248c7803a231a45bc01d116d22be00e88ae8013007400447af803a1eba3c5c01d0f151dee00e877a8ebb00743ae4759803a1d62391c01d0e451bbe00e86ee978b00746374391803a0e42375c01d0dd5002e00e800a8b6700742d94783803a1e0a2f6c01d0bd9155600e85548aa700742a94551803a154227ac01d09e9137e00e84de8997007426543e3803a0f8a1f0c01d07c10bbe00e82ee858f0074163403f803a00fa020c01d0081017e00e805e84230dac1b2818704212a9633e81ed154a1c2a5e1c67318612eee34f8bb7886e19aa5dac01d062e002c018866a8f1b0ccc3c645a7803a169c2d1805e9763134c2a784fc975714943844ba78666339a5d1c3131b6d2e7e00e877b0e622e6e12d82d290f700742ef85e110f52e664b18aae8c2700743094b93803a07646e8864f091e23121c1c01d07052e4612e825b05a92e2e00e86a308d6119c2b7803e970f145428e855901f12dfe0ae8aee95d3024407c4815831e3282135c2ff03da19dc0e6863710f2220c5748aa30fea201c32e82db05be09ac10982bd0582127c0ba82470796053c3d188148b6313ec27f855d082d16b600e85ad0b62017a576c2b115da0cac04888f896f314a45f04b738b461642404c6811011209e00e800b104d2dc61848bd696d300742088d410c96193c48d849104b6017a33fc1ed0cfe19725a3c0f505f12cf603a843c95df06145774b2f831e2cba599c6990ccd2cbe0c3858c96570c3c4d14b2387820efc49a4b1f807a15d258dcb930e1d03ae075806a962f022c5564b0b84b20d92568c52315a12c164f081cd13152be62c9858b02ba050a577c09902852bae5048683080a14d461446718cea19c45054ae7803a002c0164ae3936e1b5c4da4add890611d223fc4a308fe133a563c5391c2d2b0e0fb82f0956f02bc1898810836f06d40db815f007a04a255ac2fd0a42037405781a1157e30240854ab3839a33fa376c03d04750c5e00e86ec80ab0c5c02a40358a6200d2555c301157d2aa600e815900bd1a2e1888dca80ab1a2c6814015802a015203bc01500ed00d6182803494ef00a46f440858a76021252cc3191c811fae18087ea834701f40d1496791ba33e24b1c3111829257e29a8cee92b719dc46a4957805236fa4a9c5491b29253e1578dc8929712a421f46418c8234124a3c0991b81250e00e800b1075229600e800b114924fe5d3893a83d702640f5493b803a002c312489b803a226a49bc37f0e6524c61fa8652925b104427f491781460b3a489c2fd0579181e5848710820710f43324069855e0ee41784067855203cc19482f480cb1504384401d80d2019c032810312760074303870491d702bc18082be91cf0cfc16846078566181a46fc6970e41040e0818c5090e70e1439b486b8aca13ea3e1c4d916091ec604c858c84cb0f541ec826503491dc61d4873c8c5f1a8c2fac3410b871d3c38e45638eaa0f0a1fcc6a30ac61d3c38d43cf8d16068414584bd0c0621cc4488208879b0f3c10942c3863e36ca081c4dd0c0d025e14187b081131e0443585c2810f0cb46394083894234ea03cc4dd158d014606682d2809f2e641e9404d85160f6200ec01d009a244c6c8404d92a6013c4b18097128e14dc161895700f2250c028841b003a2fd40268b9b17cd01e600e810312b6014416180970836022404184710cbe11a200ec079003a16f41e68b8680f30b0c4ab80790a3e013c4b1804d0112021c276866f0d02257c3b386fa810b1a1c2028906803b147c00e892d0586040c4ad8cad079a257c04285f512ae01e404b8947009e258c02686ff0e1a22645a483f91a4a250c3438ae287f3013c4b182c30206256c656801d125a0f344af8085009a147c3868897170a014404b841b0112020c4a585710d3e0fe428345f58c0e013c4b1804d01a603bc6d0894a810b181c0278963010a020c17d8aef024603b449b43cd8586255c03c851f009e258c02680b78d0213b200ec51f0206256c02882c3012e106c4ab804f12c601340448083020215d42bd8439079a11ac498869f0646257c00e8ad5016d15de16880910be911060de84ec8207040c3b8844082070b0c08186ff00ce0194034805108ea15da220c2c312ae013c4b18673012e251c026894b0a4a1c2444c8b4917e201a432a84410586025c028841b0112020c234804d0586255c02789630ce6025c4a3894b0a4a2bac384422185f2088417940978c5e01441618097082e022404187c31296237c237843912b62fe453b48df8f86252c37f82c3020618bc27d8051012e105c22b88e715e11f0e161862b11d60b0c4ab804f12c618bc4b387c300a2025c20b83f5009a237c34f889912be2d240e848eb809e258c31789670a0601441618097082e0fd44ab804d185e2fdc475881f12bd18be02882c3012e105c1fa804f12c6255c026851f08c615944968079120e19cc4ad862f0e1a22645a48638920f1c2431dcad50c6d025e161810312ae1bfc04b42c38c52256c1618a770112021c48342c38112021c31d82c312be259c3a886f89227)))) (q (q (ReplayFast.packedGroup 6 0xfd43a280091ca6393c72aca4114a61d344fd4e4f9996393a729ca1b142a1d344f64e4f9636139259fc321167d39262928c269c8f0ca41684e459996249c4fd4e419aca16947204e4380e6061c65a85929c832efc6b24e3d942e309c5244dc991022b0458e889f0e12139450e4dc187060b4a6dfc3090e15369e26a858b0b1a35fc5328dbe9acb37046d3872f0e6e0d6c1c383891a76017c240840f1aca1ce46e44e3b80f238842c54e35801612ac1764dc99bda21dc176c4dd05d9369e6d38dc89c67295c70d870a9bf314bc29289fe9bdb120420a4dc993d2370431e8dc909aa37b439c8d329b9337246fc4e2f94321b5c50d4e2793b632bc4b74e2593ee1b5c4fc42eb824a0bac0964df99bf2389426e8e0100d60f0a712c58d0b16061c65a8e2380ea0f0a6fccdc10c8e18f41e08ded0e061374017802b005a388417a858f14ca050c02d815b02ae10546b582d308c61acc09283569bdb1c142c6858b013a38826e0cdc11bf237b2710c06f196937b66e08ded09aa34ec3978a651ada118c6bf858b0e7227a2168c2a905a1387658289a49c37274c18189ba9c2f026407d4e1393c2279c40f89e49bc70cfc1674dc197a637046b2872f0e72378c3b18e129bc737045e98d650e5e1ce41fa866f1c2e287c6f1837f0e6d378e6b2872f0e721d146f18ad49c2f37045e98d650e5e1ce43b38e1397a610642318e1309b213743314e138b220504708c6350cc529c629a8a2294bf297c4e882fd13f5297e52f8a709c132eac29d8a009b8338246e089e89b972954521874714ad37065e98dc11c1a240c6e54e0d8bbe162c705c4dd00dd240e0058903083538265e98e010b1637244f44ad5945a295c7038ad51755381e5258a5503a2295a6f4ca571bd226ea532c09314c9380626e806c9bfb115c20c4df99aba34ea6fbca531be71b5c5274df18a2210f26f6c18f030e2f426f5c28b13e937a65258a5513a60c0c40f4de798461c2a6f1c4d90b8e16443b7835b0e69378652589fd14aa274c184881e910b268416189fc9017296c4058b0f169a378450e88851305378666582bf13c6378405789c3154a26426f0c969154a25b2664ccc90e15377e4d08a5713760c644d08a5114ae2a944e947858f0a287a6e5c58f1b931ce43974dc1831e061c2c74a6582b2050a294ca65141a28ac2948a409b7f118c27d4dbb8e261cea084c1090e1136e6094812b02be033a6dbc9e51b631b5c4f14daf89b214526d5c4cb0e6d0e2e1c58325864a0b326d4c46308ae14526d3c73707b61cba6d0c33b107d366666587109b2f26ec52b89a1149636560e689069b2329342138a0a9aa3290c6a88a569b1b1cdc397837f0edd361616682d3067e03326b3ca2b144a074451445279ace149c4ba852d1429149e290852712f5359e5118a110a7225da6b2c58f1abb0d6c39b480b9016226438489d113062aac5154d539372268c4db89b314be207a22fc45f090e10526a6c2fb06060bd44204d43914e0d643f34d3f830a026407f4cb3825a32cc0214b638d562d8a5cec2b306d92bd629b8b9c8f0b14dc2928a430b8e28b22e9c1d906720b5226fc76b1b2e137a21fc6ff0c52146428b84ad087d173e2e985cf190d0a7614e86a1047110be1558784842b07b424f88971546085416f82db192e10bc0ba8af49a7713544068cb50b2134e661a82d29a6b13fc27c80a30a3e328c15f4d338b4a1354377872f0eba056c0b2880d0b2232d427f4d318e0a0ab40184d2d8e020b42695c6290cca19b434d81fe9a371a3418f828b0c0d2fde5fb854f11c50fee0cf81a107f534663fb828c9763031c5d846078e92150430382089a1f19b433586290d8d3426314869b0ccd341e3a4831f19d1340e13c81fe99ff2f4c2354cf18bca33c267ec02d0f8533e63a88c1a99e3178c18b4bdf8c522f7a677c0ed06ad336e158801e96d318a434c8b68902b0624157836d102a093c11f4c9b8bca178c66d81fd19361c04018866c993707f464d4cdb8562002c0fe8b4699ab0dcc1ec4cc199820db2661cafd0e660e4c3ae4cc184ea0be265ec7fb04c932b60fb82f8819713f448d80ca9957183430484f8976f1a9c5db4ca18baa248a64ecc810bca32042f1800a99370be45a3802c99331cbc5fc8da8990f002c43b42858f2a0a1410c4c8181ea136c28e4c7f875a226c154832507562b9c17a40a7814e005263dc9fd0e92295263bc2a9064e31ca637c43b001600c2636c00b115131ae1548327071931965da893b0cbe1bfc28e4c5b8e8e0032623c7a3188b1e3c01d4b3f8a8a1a3c59f8c0898872b543f742a3847208dc12982a298830aa41938ac2894b129421e4c3f83fa0efc1784c3d808615c40944b3f967e1c4230dc0430252048c30d857098770ee43a14c35855a21da0bfcdff01ba2bcc3f585990b2e2adc0e78e48828b12443b2817f07d60f9c0b1834900be09441b48365190205f415985a1028905fe248825700be05fc137823e96730d1c1f383e90532058c02f432f865e2ce2619c5251caa2eaa614c72d185130be1c2887318530b3c0618552871b07ec17a438b871a0e2c02f4b8d8e960c840d08d529077137441d46c1971a2e3c2b786c0962715345894c23984625c4184896c98470c8418789be983717b45fc87310e5e16dc3bd4c15980635a2604c74d05163612600c7330e5e2fe6366877a97ef) (ReplayFast.packedGroup 6 0x1ac64b28929149626844dd826b13a51abe3bb802a806b1bfc01584d50c8e35ac02d84d9191a1abc6f686b109ba1c0c0438bc100123244397874f0e261c543b180cf008632cc0c28db9006932ce0da8cb301f600d61798a511342283c51689d313fa00d44c24c8d8d2e1a8c20c402b89b213540438bc107ea19bc01584190e5e1d1464687970d7222dc52d8d969b2b222c430882b1b2a20a2646c02b0e5e1d1426e870317820fd44458861005e00b4036882b00de01ac0068d4d103d00ae74680870056118c26a84d90ae21374646402b80563a3626a8bc109ba1a6420a805b019e1a6c26c8703010e00241fa866f0e5e1cdc3a2837f1116229c430802f10d200b44548cef0a4604241a780af0c362172015c4dd010e00ac646c8b71c5620ea015c0870e6e0dfc397874509aa2f0426e8c8d082a016c06784d907ea19bc52d888b0056229c430802d00d6042405781b5024a2172736ce6d13893236043840f17b92f06043800905562f04746848d09ee169c1c18c8d06c1368631e870486f30aac1bc8da09783021c0048e8d091a2efc5e083830d321aac5fd8e91828238b2747c2d302420b32746c873010d3a2e15587049d1304fc2e6858e80a30aac1bc8dc300a13a1e47f893913c2262c4f1826b13792f1e03a8bc69d0b135473a84fa9c9f07f41784087810e27a2713c4d51cea34ec65a8d4380e62992043c0870e9e2f143978731091a2efc1f082590c7a35aa671c6d713c923c60e6852111e129c66718a0114e22842047c2d3059a0d0c066408793d2021c04785a517821aac35985a10b2a0fd43378e571a86393c4f385a50b2a37f64ec8e4913b536b64c98bab1321023e04789e899b7336c382453389b2171c2c5452f8a5e36b42998a009bd70c5c57382f696072c0c6864d99813200b20c2c18d030a163a0abc157186d0a4e149825e94f726ec18a89fc92070aa419382cc811f021c31e80090e6e023c6f588e702b630dc38248e78b1a16442ef8cb48d8b01041a88230811f021c3978745011e1e5c39b8e570c8e18f400483f50cde1c0c26a84d909ba296c71387430b7a18946cc84150d8a31844818df714f6225c5c28e690212028c4738dfc9d07289c476897e9b3319bc23184650d66103c3bd89e714b6366444b8b851d0603fc1a78db91bf93a0e74180d30a12276a741c703005e0be2026c9f7009a266a740c993145201344f74e7f939e1b5c4e64d7b938227244e284bd1af539ce1a781229cdb27045f089cc9af727046bd89cc9cd328645088a1516f227fa669ccd312a1309e0848151184d021e04389e91c4f00246f5c5e10e8508866f58998810f021c26a8bd31cc6137420d805b0286163c112822092070c9c7394221810e135473184d91cd20fd433782211206287a110c08709aa2f4c73184dd0836016c0a1858f0b7a106423284630e6e1cbc3a284d90e061bfc734800907ea2bf40da8c610c4a279c11080cd059239cc47942218d7e296c33787091132225c5a48b851ace14240698125044237f2043ce63010e01cc65a8d5895a72b4c3854dfd9c4e26f256ac0910059021e7318e6d010e08962e589e8810f398c7368e69010e1af42318e7108362f4c02d8591013e050a043ce631cd200241fa822515aa1cdc6d38d3b0e5e056c23187450ede30dc363838f010e37a256ac2251cc639a41fa866f083610645e98dfd143e016c231859115de1464481c72f0e8a2b52112ce631cda39a400485df0bb632d42c88e7512061cdc6b68afd02b6118c2bc8c371cce105c363870503f201746308241067e09ec1128d2c9207106c20c890300b601743538889186e0a9c120827b0cc21c1273ec303063625b273dc9cb13660c0c15f4e1783ee0bc417c83331c2d39e60fc866c9cef07541664da79b4e34ec73784fa99df0be41788cef005939d62c58e6f0b2139a673489e89ce700b41794e719a7635b4737c18914c939b62c58da717a514be4bb852f12e539ae6bf8417091a162a734ce630f2d399e00581429b4f162c6d38e6580e632d2720cae513d535965ba806e8013359424680091c8218f432385a51ad5398e24685a5083538f613b827304bd0fde1da82af07ed37266e486311c79390e38282b30c6937061e3818f1c8500266b285a5001136be2ed8dae86c30aac6e040099aca19bc5df8bc10d321aac00485a1177e0fd41b04e599c92229a1b0ce610b2a295c55d8a1f0a6e309a152c3e1070e1bba004cd65177e2f0435586b30d32191c31e80090cde350c2d083a9054a137452d859507ea393c72c888a854b0eec1d482a507c20e1c12f83610e09350e2ed8d428f9f13c43e74e618e8a13d44054e5b859a0b5415680cc954b0c345524d4397821f3c22b8dae96471d9427a480b948629543a689fc85d7290c50f89bb13fa2b1c4c240099aca169472d8d651c82191c31e848d0cde2f043e78d6b08ca1a6435986ab13d2063c2be859507360fd42ed85cb0e72177c38285ab1cae1bbc0048def1c9e0dbc17582b1013602541a789a50246202a175c39b019e0bac07f834f134a36e440542eb877e0bac5918d431115397e0b3816905a5397619382d09cb735942d28e410c8e18f46b2866f17821f3c22b86990d661aac72d89e887170aa41c54e5b891a35ac2ca8daf0b42395c7278a5b07ea279c72ccc271c5d395e3aa84f49ca70ca41664e4f94b6)) (q (ReplayFast.packedGroup 6 0x4bc35c8a0f02aa021c5258a5114ae19bc50f849b14862f045438b2689371e142de8c990b8e29ec7288a2c825f0f8c4f4808714ae055435789a11782292c0978a59137504be1c2812f09351abe4d08a4b14a219bc64c89bb06321abc3b385a10a3e1e146b685ed0f061cba357c70f164a22620aac3e302a918062b288e282ab27a40aa838707c2111e03c887682ab05544f4442388461cca0aac6011782290c4fe8a5714a2021c097849b14f605542f684238dd21cda0aac9bb0cde292c52b870b11322d246188b4d125223a44b28a1f182214dc0aa859917e6111c35c8a0f080a02140e381090152108c55644479376292c4d08d97039a38fa0aaca570a6e19bc38588991692292c60889bb169a2c3c49488e912ca111c69e81548c031d9c3ff449b90e61ba4457412f93fa021c5258a57125223a44b2866f0b2a16942d483e10b56168450f8a4317822c9c29b889916922d34608812f137629ec68e844702ab283c35c89a11b2e07341ff8ddf00a504be3378a1f14ae2c9c44c8b0f0a6e0aac097836b049a2b341b0412f94a2021c5258a1f0486295c29b866f164e22645878b4918220adc24d82ab025e05040aa86c303aa36120aac2b70cde2c9c4518773114221d4121892911d2259437184430d72268418f86e10dbe18040cf815507aa028c1cd86ae8c032fcc5578d130f4621140bc8600893723a44b2849b0ef909de13b836696332c6460e4e8d8b4a17b4739c72f0aa61e0c0ad8d3b1c95398e19c81d504612526315845185661c12040c4d509f101ee040807b1292109c228442388460fca730c38103aa0aac1664e5980de11d271ec03708a538d62fd8aaf092e2114300ca8f097e0664300407f934a29644c5407d80fa01fc1eb4829801620a2708c77b0e6d254666989450a6e25423d4c4d50aba1ea2689caaf0efa344c5474e09849a077a64cc5a10ece32626efc0b106e60aea6d4c7670e6935ae725856519ad20ce419840892d30c7c1908968810f021c6f24c8f8182392a043c6c9010e27a25bac0ed0059161e2c385a71af92a164d58303138518fe26a80c916e90dee1bd825106c9161e2d38bd0893f38d403c42a5854a1cba096c38707c1021e5288ddd0cde1ab435583e3116e2f046b586ff0e0218fc52b89a1141e27f4521831f0a82021c439842f0b2a16940518b83143d021e4d08a5114ae27f418f8a0f0a821c4444f8acf0dc2225c5c28877028226ec04385bd093e0e6c0c78ddf076a321c2ec812c893f26ec4d08a510dc221dc04589fd125223a44b28dd5191e161c4e98ddf0cfe0e7c24f84231509021e5c28141141e15044fe831f14a224a4474896500f2164c2d483e10b4a11d412183871baa38f450f8073092a0e6c1e380870b0e28b4213850b089a2f840bb8d1e991f0db46478cee9ad71ab40048651196623bc0ee825910ee23f615988fc996721cc0ed83e097f70dbc1054b758b4e13fa2bec2ab028215f403c4b0b89aa169c27f847b09f123c6005888a917f0abc45f47cf961607723d4c59f09f11c0e1da800a8c8f13e427f80c70af1021e043863d9902160a2c3c1bf03ce1ea21aeccb30a6e0d722c1c02d0a3915f62c98483070612be5fd836b04ee08fa043c94b16ea00c2015c87d10e100263e78009177e00aa004c009010d11860218e7288af1dec747441d8e0616146ea400991e20022149ca15097a27fa004c6470c7a1f3c015848d1ad6382432387cf083a00ac246859500120f842d585a1070e3984377876f0526105422b8461095e0fd43378c171c2213646d444af895e160c2c3857c9c2301ac4458e5918d938263e7802b091a1aac20a46af86c20aac12686ae91e3002420e87428afb164c6ea82b31c4110762be8009153a10723bbc99d1436291c51f88f1136d10762be802b0b02123400483f507c21694704841d0d761a8c3bb89e887231d941c847779baa2cec15787769c1315f434b8e091bc9093e127827a9c1300ac2be86a9091a1ad42d2841c9b4309d43364d4d8e8e27e256dc38715b51f3e2d2802a8afb00ac2be859507ea19bc04387cf1cc60f842d28da1070e0acc37788a7111618d43a28e4911510df650d8a29139e1fac4c0429386fa0a4c02f4cb393fe150450a4c05938630144ba4c8d98f6295a5e0ca5714df290c3a589fc90c326ac0e689908d5f0e0c1b2446586f60a4e11e8292883707dc13d44199c121c221aec53b140900d65378309061a2632015c02b010e1cdc01a8387019d00d601a802b010e342c176872f0e9e1c4c3b18e10830b1d5c62b412d97c228b2067c58b0b1a120409d805e806b00ac0438e3b1a160bb401a88bd10ed00d6043802b1c76342c17688770056021c01a8e9111cd00d60438bc10cde033c01a869f0d4210646bf82ed07ea222c430882b1052073418c86371582227c38587450f161cd201ac0cf010e2f0400480351a7604fc0a0887707ea1d0c2ef85cb003e04b201ac0cf0056021c5e083f517a60bb42c88d590b1621dc2e585df025a1c0401a412d91162184017802d00da20ac0068a991a9a1d1c40f40cf810e18f40678d3b02821892067c699010e18f46f682ed0c4900d6382835d0e6d00ae01a84d508362f0401584190d761194231805b17a6323426e84d90e06021c00483f50d5e324439787150ec6033c0c28cb2819f033c0da812d01f632ce179877794a2) (q (ReplayFast.packedGroup 6 0x1654399836f11c619d433882c51ca1238e60e899d12ba248431888e3080a2e8c7288a0a9d0f37647528e518e4a2602096c72f025a1cc2671c3bb077a316a620c3bb077a22925c7c56f0d762e3a5fcc7070dda2df63b08e51115d2d5e2b688f2844b08945ab46ed8dda279a43fc1d9040708ec11b827104050cf63a88b7d07c22fe43cb411f9646047c19e46ed93c61bb44d28ea919c50bde1df8c4081f71aec46883350e421ce46f5856f03ee0bdc17882b101f51bb64f386ed044a21fa62ac6fb18aa1bd243fc6ed1d0e27a43ad85e10bbe21fc4134ebf9bb2261275ec98511da274a1d7c331075e37aa75dc00b114d3a1e7438db684d3291c33882689a6f002c4344269948e282c20282690a451fae3f58d371bfd234635d88d09d0f1bb44ed89d913be275422f89e913c2177c2f088270ebe0e6c1df89bd156a25bc62f8eab13ae1014743445f8ec21aa422f871a9d571d8435b8eaa98bf1ad42b78c5e9d7334f44714eb78916133a376cb5713cd0a6614c81d70dd92a9e0588aa682ff14840bf42158cee08521fdc74d07f5389e292817a9b4f13546d343cf8a860f3a59bce27166d39c61598e7098cb16946324b3f8e8e2cfa64dc3bf193520560c78814828b05146484b4785622d1a5e4c76716fa16cc60044df8ed6137c5e484ca8e4b1aec2b78724858b0c4c1624d1380fa344a0bfc30102fd0fee00883fa82f7005c0bd4da79b4e13e274ec74d1d6d378663d8de0879f1d341e7486d8a6a21b26b5c5a51ad539c63808624895f0aac2574e1780e2385a632ce7101012e362958b8c8c0f1a343034c2f95ce319240ac07110291cb61558c2e828b1cb40a24b9f80ba2e7a402c5991009374e1558dd29c4f3a743604df189ee389a07bc53d01ed2ade29c8ab6889b0c5422645238a462f8231ec6ff0c7921ae26b886a966718a45994bf78a062fda5b9c4d516e5355618c8d549a9b172c49140818b4a02024f9cd4d13e5297e15b8a5e8a5f1c1c29745d1895a37c22e7c5d10b9d055e0be8156803b097400e46ed868a1bb275bc24518163ad62fb86e6838b34843d381c50ef13ace05885991be93a0e2e081990bfd2f0e6668bc315ee2fcc37087a28fc30f043f04c2b9d0627320adcb110e6e056c1cc4b11890a1b5237eca1f0dfa29521a0c34114a91bf65258a2d14a2290c5888a0e80ab0154525445f8ec21bbc364872f07c2096412a8c2b08be1bf2758c2550de90fbe1f789b69d5f12143254ead83b2240a61acc3517251c961a5872487f7313414483fa9d570d2c38e4ea79c461d0a707c76d0ada0d243924b91812605640664b8f86961c825abca9f13d12c4621384bd16210fbe4d3874d136106ce38f83ef0ade06ca361c5a907c21dec12d87308d831bbc74f877a80ab26ec50789a100aa26121a0c6e3101626ec5078a1f13fa290c4c28405097a02bc0d08b5684bf26ec5078e0f1341047e1a083910eca2dac361825f07c22e3c08f8b90867b3aa41c88765067a345c1c78b6b07c21b0412d8b911d4e0b3260acc1518993aa63b08b7d07c230025fccbf90e653a9e04a80cc9d4b28a450d8a4715a2282a751c4d50b3e157c27c4ea1880a283a62dc00b10550b460de80a305a12d9e20282cf059a028c0de8b6695330ecc0058c5b15312c6e2928b1b1be91c8e26a85a50e4535363a4874b147d27ce6a689f29d3f1b442d4872e96ff162c5bf8592964b02c459243b187620ecc4784e9d87c21c9c0ed8650966f392c31f875d166e1cda74dc75d0e6e194412c83989d3328fc50d89f9136e2adc4c04e9793c202dc4f24e95944e1b5c5144e7398e21cda711c0731c4536be1e087429ad735ac04046f988fa18c2152c3e10e5607544814181886a36ba095c181031604aa043c6c90ea20a92029c0530d56021c73985df0b961b243a887970f920f842d482550df13a4e24185929d232f44725818714c9014e0438dfd00a5396e1dd875e9ca30f8436788b480a7279c1f180528e830ea43a0407b92b201ec4a04053810e014c6fec8bd07c21b3c1c387c896b33a4c503442393ea28ec51289cb1c7e25f2029c0871ca2014c2e5873a80a7021c7288e8d1cb62d6435c8e730b7a176c3378053084601fa029ce8d0b2a0f845be8709114221d44a88899161e2d244f088c311fe27544ef8dfd13b2262c4d287dd080e0ffc69e805296b3021c7288e8d0cde396c3848897170a2d6473985bd1d213a4e5228be11449108e3cb8bf908453a464f189db17c2275a739c0871ca21cea3f0ce670fc1398e1df873c9cb72d6452d4e518ea2021a71fc1a1001d01fe03f89e09bbf13542c68a6509fd1be626686f88c7f016431f4d97876617843a04c9981de00b23d6c7ad13d12c960548076810f29440438ddc959b24dc3754a878b4a1354399872f070a1dec24784851cea392a471c63300ee18c20aac70b11322c3c5a488090c62073c0aa478389f6020466b8d3a82ab101c03b804b02aa34f2378c56509f11ba64fb83151369097e19c838f0b520f840ea82991cc60e2c101827904ea0f9c393825e8d870ce41c785a507c216ac0ea8e5a8d5f075402f449b80960556432859a825f0c0c16e408787c6295c04384d50b4a108c1b781550e8a1ba4004812f137629ec69a412f810e169421181550dd2002472586f1025e1ae41658c8f018e0b24020802f046105562d28e72810f) (ReplayFast.packedGroup 6 0x16f42e385c90eda09c459880d10d46010c17880fd043a05040ef800b014232e4311421d8c52225400688a9114e21a4415885d03a608743f740d188a206c42e4805504e21db42e3804f0dfe383c66a871d0e362cb407e88db00610156027845103620344330887700aa0f1c2ec8703168d0f1e068851310ee01540d88bc7093e1144380804f0d4618a443b81b1178e1a943308aed07c20e1c47e8c9f025a1c5417a80ed1731015606884510a2621dc0a0870103620f1c5e38277009e1a8c228862910ee197c35286ff070a2f5c1c383e105da2b7c389851901de01521e3c3c706d9144e0d885c908a21c0443b8141001609dc3b185a117ae0ba656f82ec81a3013c22886290e021bfc0d8856905d212b40188bb50bd6050421c85130a2209dc050872106de028c164816505f603441a58baf1376290c2b6888f14aa27f45078c2d134115b640082be85d3013c22886290e0206c466a8075094e01bc3358141093e0db42ca8bbf078e07ec17481df0e3a1cac2b64569809e06c42e385c90ad210f466accd5113619aa66acbb50cd601b4659c275069115a62b487630e3532c6038806b05660db2627ce0906d5305e25686649097141c514436d90960db2602c2750ccd2e2e51689bb13a62aac4c24b6d936e286c5238981133a03dc5054483980a28420d9ca1f1d7e28b20d8c1b1036510760a08c1700f106ce5be8b6d08a21bfc027806f0282164c254847f0c5201e45df84830b2a1c0403a8073083a0f845eb88fd193e0934648812d078e32042b686a50d46198438a8a7115da0bd407681b28adb19ac17481fb059a1c845c58a1f0a3e15b260bce93182d31164fe8ce913412fe644d866688a3013c31284dd08a1111e3b28936883b2db420e870100de050403c8dd507c11076223841d009d2e8e03c806e9733287c50789bb1342261407b8a4a8adb2ebc2b64b6d90ee305c2d4807896af1c141598ab18062199242ac4a90cc9163e31486fd1c1601e42c6858b0276388429a441d87c210747388704881f103c5eb42258b1e21542408eae809f0894027844f8b96113a471c14100dd1ffe19a8ac28c472ac413b461d93de26fc0e9897086930acc5b64225809e0d24112460f944a281c52289cb11c626622b6c25f14950fb612d8cb68693379445b804e866338ac4a142f1869206bc5ab42718eda367c1d183310c1e0fb417882711bd514d6245864b090a017a245c64f04b6192a0d8c7630b421ffc096893707122f5c2458adf0c461874744856d0361013e02785350bb62a7a02aca4300aa287a46dc2b30282002c050827702ca236a2c1c0310b05150e1808af2828b1d940a24539852e07dc11c45358a6a27a213bc27706d514d65be8de4890f1d8446b446f88de27fc29c897288df14d42a189748683136428a851712960d02236c46f08da121c2674b23947628fc3f78a04963b27b455d89aa85470c5c1514add866a31f2568c59315ba1632162c53905892b0e15783b515852af639b849317ad2aee17e82dc95670f1c1b24ab182ca03423e5c9a3137e272455b896c8dfb16ac1f0875d068f075c3264341928e164a0d9c3411495023e016802f05e9013e38386ed009e214c0478a2c823f32c4704408f809e0f8c027811f009e1c1c3768853011d05160a28936811f2aec50f804f0e0e1bb43b289370b2a023c29089bb14961bf40d982fb068e0d244d08ab3130906ce3b2893707220f8412b837f1a2e0f9c1d381b282ff074c42b885f169a1f2c0bf48538eb61dc2047cb23009f013c75487070dda013c4298de505560e143a787310e6631c41f086c304a223f404741df9c12077c12c88fc90a71c1c3768853009d238e213867e8993132423548bf85560e0c46382cf03b6030c02f485385561b041c287c710a6117c39385a90b560f84659808f118e13740a088fd0e2a2cec11e8dc10ca5117e1c2845f10e5214e1c282ab06560b34659845f8eba04ec6e9404f809e1c1c376845f0f8e294222fc7070dda117c027484d862e2b9c42088bf189d117e22f87c71bb9212e6ea823e85070e7414183d685e30abc178410f988a043a422c5e1077a1cfa3e3c74f0eef1bbc74f8bd68ceb025c3b983d68bfb16640ce85fe809f013c2fe8a508ce3066430145fd8dae2fe40278a5486fb067c66a404f97f2013c52286d7148d013e5fc8ae30e0e1bb45fc804f1c490a263158d62809f0d8c0278e9484d321343e388010589013e717874f0a4219c44108871111e09a43a686d70512266c188828b0d0a313402786db0db212ec1b7837106e61ccc4b385951d050a263a685210e9e0df42cb85990bfa282425e84050fde1a0c37386db0db221e444082890e7a2a8c42189670772185c6bd45fd8e9e234439289cd12fe2ad433a87ea86fb1d343a7837d141237ec55e437d8a42234439289cd12fe1ddc5fe42698e9e29342fe85950e660dbc134837d133a0c4442542699bf609a21bec8d10e4a273c4c0837d0eef2ad433ac5bd156117f62908ad10cea267460e88791102220c5c28b1d100e2a9c33b899d12ba248447085210eee101c57b86e117322a3c42281990b8212fc2fe46759d4a3a1c468872510a6273c4c087cb01ba2ada338c5210e9e21f442687c710022cd433886d712b2366c3f7899b14120b14392897e8ce314844268aa7166a20043e3887d149a257460e899d1d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce430e8d0b05da38b230ec4d51c9613e42bc80c5017a1d7455e801f00da16241b6460b98e23672136c26d1ce632ea1c8c3910b8704ac6db45878eaa1baa1c8c12b0c560e42278c9f31ca90fe63c58732872304ac26a87051292007a095c39102560fe42d28c850c52135438285db0b1a182c0c3809d00de30ba1fcc5a507f1032e2ed843b1d4e320406543918b4a04ac2ed84d50b1635fc1fc85db07210fe626a85db09e104ae09585d10b8618a42c3812b07f200bc26a85a51cae162c30e885519691c4e611870c8e071a3450346838d062922322cccb15a5161e2d285c30c6a04ac2c346358c8a002230ec4d50b1a191c6ef81371d35182e26a858b00ea01c465a8dde8b8716942e145d18ea61c8a2e1c4d50256162c6bf858787f20e42095c12b0ad31d44746412b8ad204ac2d285868b4707e421e866a8b0f15a42c385e10bbe2ed22c3c02f0b960fe463285790bbe10f42b485e100da222433580bd113607e40fe8e4d0c3a1cf40218d3f07ea04e43a28def02460bec70945698b4a177c2f083f9104e172c1fc802f0ad218a43ad8da700da221c725456989aa1c1400f8095013a18721fcc5a5117a16941fc84d509e3162c2c680791cb21d0c2428d5c87f3177c2f083f90c5224ec1fc862909aa1c14245c2b300d90fe61fc848b1a0a0022245c3f9005e1b1c10285cb0a5217842ef85bd0cde1354245887b109a316c0058dc71a6e31b400687e50fc6008425e8747016e2fbc38485951132227c44b88a10c8e2d244488aa310ea24d437c86e71abe180c18181cf192a1b643058798891700bc2e584d50b4a01b40a0861d110e13e21fcc4d507f2122c6bf8e6b0bbe17845da841700da05045b9448b8c522d5a1fcc3f9036213542d2858d00f204fc0378bb4825718a4095441d83f234221fcc081005e172c2bc85a50bbe178426a84ff017a01b45da43c39492281c51d8d1b13310cde5298a47136e29644ce42e59492281c5f78a3a811f21f45a08633199207344dc402f805e0fe4381402f8e06135401785db15ae2c4c21d808f043b2dfc23a8ad100b62bba047c7030bb62c4c21d854d09aa107431a402f811e1c0c2b4802f0c521a5c3e3812b1d4e040a095c5df020500be095821d05ca00bc6bf808f0e0615a42d28e850e2e0a8a017c21d09aa39ac095821d05ca1c0c6bf85df087a1694176802e85cb1c543d7421d81020874095808f0e0615a438b871905471cec39e85e1078609e419b421d843a020409587170e75087609580810bc2177c38187170e3208720c2c2ab06c20e04126836a82571c0c26a812b030a18a434b88df0e0a13c469d809d156106160c284d5025635fc38182a30b0e13c46ac856700820b942b48e3b1c1a168c24545878e9e1c7a245cd7f0ad213c4176806d0b850f1e2d283919d221d0a151c75719bd04ae09581858e9e2f12095c7030ad2135409586290d2e237c3828e8b09161c742b382b319d6161c3ab80411a1201bc2f081f9054504ae3818a9f0bbe178409581850a2504ae0958a9f0ad21c0c02085df0bc2168c17285e10bbe0f1c2b483910b8717842ef85bd18b61f9c4528dc710521c8469b45a38d4a214438e8757054607e419bc5d10cd504ae172808f0e0615a426a85670256214448d85e1008637bc479412b85ca023c381856909aa159c4288043066e04ac3a14337900223ca047c7030b86023c26a83371afe1c4c73585df0bc2105c02d85a316e63a1473387171cc51c4e6bf84d505ae105c73585a30bbe1784176806d10990cde1958335066e1c0c2b48ea30e26020438b84b71cc61f842de85e100161f9c4528dc7105234dc62d85130e411f8673184b709aa161c39f805d00b21f82389c2d701021c5c25b88451cc62132047c703011e170e31486971ac62ac2047c4d50e06203c41582e50ad2023c6bf8df11ada13c469d858b1c1a07ac389843d0e3a199439c8ce0811f1c0c40782e50ad2023c2e185df0bc21c4c38e87391bd607f46a38e4e8e2717842ef85bd0d4a1a743898e630fce22946e388291a6e316c0058721879e00322e1cdbb0b85032e72c8af8811f1c0c26a872109fa217406582a9011d21761588d630122198417a482b87720abc1798c3f03d60db2407c74f19b9161e26a85868e071d3c3814801836a057c0b184fa8f731ee44324703896e1c0c746873b0bc2250c0058e2a8edb29f439e85e107851d6e32080088e071cf41dd8bc48cff1ebc040465f8faa0da2311c4d50b4a2a1c39987af0faa13fa30ec4d511ce392a2b6c6d713ed15a63ad88530dd50c2e213830a8a271a745da430b8cfe07b4185880e899f1d6c6cb41dd953633ac0ee805d082911464ed89d9137a074c4b742718c3a27b2068c05501a217840a2c3bd0e85034602a804f01a21a743ab8185096e2ed2068c0d110a60152068c055028a177c1e38055028a013c13886a30d4a1a5c33785df01a20e44228449f931e07344d444519b8e3aec4528c5b1a6e20a400684bd0e9a113e3f78dcf18990f1e005839187762a721a1c34311e90bc60fc8cea84e301540a285df009e1d3c10ecc57176906c61dd8742828b2a7c02a402f805e19aa07ec489099d034622780558362015409f818f196101565be8055036203442ec887700160e940a240d181a201540d88bc70cc60e441bf8c9f11f9034602a804f08a218a438086ff0362) (ReplayFast.packedGroup 6 0x4c115873904f2040c34d843d1a1d040e399860b0e5d004e2ef85db002618a408140138bb6177c2d185e1005e16f40218571087a19ac0f181fd069e09044798012848306d40b08e728457177c7008009045618d434d86291d361c1402d805904820a9c13d81fd056a0274259422b8bbe176c2f08e01001200bc36381f9078608ac0fc806d0e6e318423a859102720e64148824e84571b1c0fc85bd18e237bc115827b045b0944120422b8d8e19bc2b88a5b045608b461f88f313ce1c2444b8b8508a10f0e380843d0cd900261dd8e01005e176c52d85bd04e200240368141056609dc1b78df707f618ac504868d149909c61f0858115b5002600483bb0bbe176c0368349087a09d43354013975e2db40098a0d148227ec524899f079e260a009ce4514b61c2444c889716922a8c5c2848304e20f0c3f7849f016d00261dd866f09a200bc2ed8a5b0bbe16f4700856900122f7402e84770926162421e806d173a0acc455827504ee0dbc38280131bee0fee3848897170a3894571831507f6034c2848e9487f720ac0504151947a285450285231445004e52d86291a1e32dc0098961141a294c52089fb1492287425e87ef080a22045a4884310ea2234229860307f61b9a009c2b314b61c2444c889711422d245c28b4510ea17440098ac305f20ccc0698e9902a2369450087ef144905464f689750526301a009ca5b0e1222645a48897170a022c3628a610202172c32f80a30142034c00984e31b4a359a009c15100261ee42ce465f8e1222645a4865f15a626a45f389b28cbf2b4c4d545d1964628522e5ca6114b61c2444b8b8511322c3c2e580a30142034c2848a111402232c51245cb8e1222642c3cb4d161e13a415f89aa8ad30eec39e872900da0504652447b8eb6164a231c1f9007a08d220dc69f00a50f1e665870c86af1a7c335402f8ad200ba119c23303c209ea0f5c9331a4624ba0adc2970835050e00e8b9a82570efc656409f9cfa2cac4b5402f825600bc3a28d330b0d00be01785cb0ba100be095809f082207ac23d802f081a37c426a85a50b1a162c7328356813f11ec0f583c6805f00bc23d89e70256197c208847b03d613542d2858d0e42162c65a815b00e601640a1809f0cbe13540f585a50b1632d4095847b1be235b423184550e4210441fa802f0cd63a9c0fd8ccb1c25197e2d2865e8eb712a456846f1830e1d0a32fc12b09aa07ac32f46eb89aa197e378871888f711ec0f584d50b4a38ea23dc1eb08f613542d288730b16323c2428e5888f716940f584d5025601e42c6813b1c7611ea300c6d7148907ae017860103d6279a31fc1a1060e003a0f5c02f0c02294c0f584d50c7e0acc5b08df28c7f00bc44546018b4a07ac300812b0822323c31f85e10bbe1d740368873104d18060f5812b0822178430082f11b6d18060f58d330e7204ac2088e4b09aa35042b28cd70bc2177c300800b003e0db2300c12b03d634cc39c84110c02395c72580a309aa35042b285db14ce09d432f8a3f145226dc4c089f918320c6c0d088a1168a003c08589cf01a6312a32fc12b03d634cc39c84110c0209d42ed84d51c9635042b285e105e2395c0518a6706c601b4159809105f2298438988a1168a197c74a86d70f8d197e36b897e8c030d2430042f18d3218a459982f117bd07ae2d286eb03d50d5e7088c710daa30dc1ab41eb8b4a197c0f5802f191e222a32fc5a50cbe1bae685802f03d6279c176888a8cbf169401781eb13ce00bc0f58a41005e21ec1dd89b90bb628ac09584d50102161c7268d6b0a3e15943aa80a30b222b6c4c189fb16220c4c0d0873706de1f541a482b3012209d417c89d1160e003a300c4d509f2392c2b28cd70cbd161e2d28a870e5e1ccc3ad825d0da907ae2d285e10bbe1804413812b03d601b41568c8f0182103469d813900be0d5e708877b173509b623e84790bf507ae300812b04da21ac37583f51a7602742ed81eb005e161c3f383bf05e6385c1ab47e79846384a375c5df09aa392c73a8475090a1baa3d7c9b70d0226ca375c58718c21cda136c6010bc21bac1368d3a8dd704ac725847b02ca39ca300c5e10bbe176c2de812b09aa1ebc0058c6d18b62134006890f0d021c2444c889716922e1462c86eb0c0232bc3f346eb87ea17842ef800b0256135423d805b0dd511ee26a84f908f6392a415c0a315a51ebe3d783bb0bb604ac26a8afd10e61cdc1b78bd7070e0e242068b0b09f23934159886b0692147c0518ad504ea0be46118713113222845a68b45057e26c44d6896b134e38fc4d1480f8d4e08ca3d7c3bb0f5e1f8659d814100d91f1e4e68e3f13ed1ebe2ef812b0eb611d4176806c8eb7135420684851ad6164238cc4d50b1a335c725462b8cf219ec505412b8b4a04aa1c8c29b03aa08ea198c1db126104ae2b4812b066236da1adc75d00be1cdc12c864c86630e4438c84d50b1a162c0958079027604fc00f835f06620d6c38287370eba18aa198c36517ae11cc198435f86be0bbc39b47218eaa1c8a38cc07509aa0e442c58cb500e206c46ef47178e12227c5cb807b114221d444888991692237448e8a09144e28f45268a45097a2fbc6af86e70c061be436c87158332025a1c8c56907211bae2ef813b0965187614d823b04b61bda1c8c5a50721170e19f8b928723170c1c885cb09a2176c095802f1a66)) (q (ReplayFast.packedGroup 6 0x259a0a8c5db0026070c0178a5b0b7a2eac44b8b85114221d44a88899161e2cd444f8891001209840a88253137a0eec44a81411675094e36b84431756228443a82b7147a27dc3ee86d904672eac44b8b850a12038407188ed1b1e141c54787a70f6a20e4059843107e204220a8ca5b1b1e141c71281510dae1f74504895f0465070e0098094819b176c00980cd1d2904a61dd82ab05f209d446740cd801203344f283bb1676050400640cd802618040098a5d005e176c52d8709112e2e142de8507083e22640948b49016e07440de83f51b62004c00483bb1c020aac2ef802f070a2cec138842f12920b3439b813b019a048408e8eb708d104a63848897170a389438b85070dae3642009c009002604a44f3402b94a6292450e8a2b13f629044b0892511ca296c22187ef005621e44408b490b2e16645c28875111a08cc28341298012004c0e189e50cde177c2ed868d0d1e1a044f081290b46263a0e1c0090026279400480130bb6276c004801313aa00240098149005e176c52d8709112e2e142de8507083e228443a8951038618a40948e7903fb07f44ef4233897a109410487150c0507f64eb8d1b1315070e3848897170a3694283841f1b1e22645878b35114221d444f88911692277c3ee81bb84c2278474b87ef03a230444eb83ff0266262c00a8c4d0396037c6b44149805e2762094c6290d3219947008d3080270eec3f04009802637dc2ed8013005e296c2de8009143628fc51489f9136e29341478899112e22845518b8510ea141c6d289e50776034c2ed8a29085610b401788e11242257450d82610b7a04a44e78a91013504a61578148813710b458788050c2e038453b8a8f0376070c6808aaf120217ea004c009002636c2004c02f0b7a176c00484430026296c700812914d629cc33c8959144e28f44fb86e9051e026c44c4129802604a4571414980da32cc17c41298bb6004c74a801300120d8c2b6802f0bb6296c04a86d70e1216f401788a110ea254470084430e12226418a809b912e2e146d288a30ee6228443a8b4d161e1b6406985071b1e2cd4130809b08620fc403684eb02820acc546409b906e20f43c08e8302ea1ef46804095805e324a013c0b70e1222645a48b651862074444b8b85161e363c6d28b2506c63acc03b80df0db23482009c01313ce004c004802f0bb6296c2f085bd004e1a64599862903fa07e4332834f078e38040368897170a0bc4382845908aa025404d812908a1009e01389e50d022782013c9e50b7a296c4d28709112e2e1401386a703f219ac20f850713b5009e4f08b05016d004e004802f0bb6296c2de83bb004e004c5298a41137228ac4fd8a49046624ac0a4423394a629240178a1d13f626e44b088e50776110c4cf86a700da07e40a082b3069209dc45581e106de08cc23182fb130609a40d0882110e2180c37283d88293366c0e68311051621e44418b850fea201c10981e30a0e142420f80d30cda1c0403682f90282274413b836f1225009e700806d05662d82009c3bb005e176c52d85bd002619bc3d7806d0692301413a866b083e009c51f8a2913f2212c5d0828e804f1a0453f8a2513ea2e241474013805e002422185db14b609842de87091132225c4508b49161e2d345c2887512a2004c50d892111c228fc4fc89b7148e212c6668aa7062a30c420f8e35004e04cc4ce4027839a009c2718906802700bc2de85db14b61c24450887512a20024009814904a504ce3538132829300bc2de85db029216643848897170a22645a483bb052201b4045834904ea19ac20f82a70a0e359a153c507054d0a4601785bd0bb6052470086a705221c2444b8b8511322c3c5a48d670a1213ac06980a31b2a050415980a085231a9c01785bd0bb60524384889f1122138c245829100da050413b836f0c8a269c62689868523138c00b8ccb0b321c244518773112e2e1444c8b4d161e0eec70082610bb616f42fc84b500da1c1404581410cc233bc13b836f1d02363c28483f115a639ec4d180b701c60712129c897170a22645a48a2304821a9c0fc87c082931c2444b8b8511322d2422188cd121228444f689ab142e0c5440f86f9016e071c1f8840900da2c5c4164013805e16f42ed8a5b0e12228443a8951112e2e1444c8b0f07763724009806d01160d2413a866b083e094c14885ff09d2141c0a482a7921a26b4512829380ee02da148c9151476288c4d88e27016d094e44b8b850a0e2842009c0090bb600bc52d8dc9091616f438488a110ea254444b8b8511322d243538ccb002609042ff826d005e38042ed85bd00da022c0a0827706de161c129814911ee26cc4c380b707fe0052129c58718ce028c05080d30a1224345928a24848328ec4d88d9b132d004e50b886109d900260048db7001200bc2ed85df0b7a004c2ca82410bbe176c01783e10b5616a46f7829104a6279a148c6290b4610546754253805e176c2f086290da615c452d85bd0cde18d434d87090ca2010c44b825911de094c5c286ef0e7209ec0fe834f11e61142120c02b045619bc2d18bae8457296c3848dc9113222845a488750ba225442fd822b0e1222645a4824f17de09044d4424f94162f9c52342418e12227c5cb8899161e0b945f7802309da389c500422b8526286a015ca0d14a6290451589fb149228746c9802b0fdd004e2ef85db0012) (q (ReplayFast.packedGroup 6 0xe141558a5b143a285450889ed1436270c50b8709016e22840de8b45085e0b34051833f0c7e25d20abc00915b219bc01780fb077a0e6c52d804d04f608ac0ab86ff09ba1892148ca2b13f627444dc8ab5130508ae529870911322d241274157805e01340048ad901f60e6c1de866f04f6296c148858d0b2616541f085a91b92090c23a8e59002e055c104849501162984384822b1132227c4518b0f172e1dcc0118293144a25544fa8a070fa6170436d82a788021e92149c40513d625044d487d305250a461de814100de23c453083bd19c634dc202881e84f7296c50e88cd128a242450a8a111d7627b450d89c3142e27fc54289ab0e12125440f844d112e181c2018aa30c2e025a13ac92b1b46267a138c21d14a6291c3438a0a843b09a43418a0c841328342028a4882af28545498a3a809b0134094c009153d0136026812913cd01360048ad90099014e5e9847f00a62c7c233404d825227940948db1009a1364094807100ea0024017874311120efc13c821d15a21f0c28b8a650872147c2bd815713ca2764134870911322d2410485d082af18a468487051a62055c230420984d2082459342698d021c0a104c89916920822116c9eb0fde27d2104c9d70fde2782026c129009a276a0f0cc330cb60b7a0ddc30913e905fe6088c311d662aba0adca3d0cf228fa0a8c2c703ae017a0a4c5c11c5104ae1848a6c809b002456c812913ca01346d88129877603ee0048742819b3acc5e1405388fe33fa026c009036222244ea802f0a0600243a181b1009a2b6452d8053019a279c03a850304f200841df839b04c226f42df85c106122bd444c889711462c3c5c28773166a363c3e9807d151e2bd44518773113e224444c8b0f13ca27843408ccd155e3a7427640cd80a6013428180090e860efc13c8ad9036200bc03a802113ce140c52d89bd06122bd444c889711422c3c5c28875166a141c669841f0cd619bc4f2830915ea225c5c28507083e369445088750fba363c44f889111322d240dd4053801206c44ef404d801206c40a440218c522fd2004c02f0bbe1784004802101a2209a010c0090bbe1784026894310f6371c029802f0bbe178475d85db18da148400587e50fc600842de88410dae003419e893506061c3444b8b851b4a00bc75d852110820cf449a83030e1a225c0718899161e2a9c5c28b49104e021c5e18c5a809b00242ef85e11b8e17842ef804d00a70b5c4268826809b17842ef88270bc2177c005802f1d7621ec2ed8c6d0a42014c006804d114a01fe3aa877080a70c5c0058031005e3aec19e8357010e34dc5da8c5b080a19bc3508d94809b17842ef85db18da21040178ebb0b7a1484184870d112e2e1445088750fba22645a4800b00621f9401088411b4a03845da8d2b0cde316c05b87ef1822074469b83f10d4e0054414400991120022009c339052a07e440740098bbe00bc0048013009e314c3ab869d04f209cc5a9866b18aa116c37d40138bb601344ed80130bb600bc02686ed0012296c3a8833d1cc62984386802f0b7a00242ed8a5b0026014c02686ed0ea20cf44ec807f08861b8c44c8897114221d44a889e313be275407d8b850a0e10b46c78b0f166a2d2413089a50fba03344f040fb974a1b242588cf70e5d03363398c111862012c5578847151e12fc338407f8012004c02985df0ea23154139875e809b396c0044013801217842ef80130d2a18a45fc875e8027002419e80090026106c72d804d00fe279a026c29703f204cc0268463046a203c1a8845d077e056c11686f6809b078465b827b04b61ce437a40138bb600242ef80131cb600bc4ec89e713c2275c70e808480271a842d14009805e002406889e50bb6177c004802f009e033402680d10bc2004c33789e10d0a17d44c54013802627644ef89a513c203ec342898a8027004c5d7404d8012033401780d113ca04ac017800901a2013c2f085df0bb605fc026812914e10136004802f009e176c2ef85e101a204ac0bf804d056e16f40a883430412277c461893913aa276c4f0898b137a11444b789270516215c42f885903422ff45a4877310e20f646ab85990c66094e124877c84130024017862f009d080e6e78208838735a4626417f82fe277c29089da82ff054435185bd13be27544ed89a513c203ec582898b0c660c44145887911062e143fa821303c61f0207dc9db1272230c2de80fb137a05fc5c7896e82a3004c4eb89d513be27844c584bd089d04ae017800901a22762094c3430a4d0336017804f0bc2177c34b862917f22a72026c32b055230fa009c6a50b4500260098df70bb6004c74a80cd0bb6004c004802f14b616f4026866f02562934315867d133a076417b8a4d139e2a2c44b8b8511da04a44c0412b8cde19e4346868f13ee28244cd82f703b22734184870d112e2e146158129867e00f4101404d819a18b42ed801300120adc0178a5b04c216f40268a1b12ba248451f89f9149a2eac44b88a1170a21d457b85090a0e2de43ee80d30856036c4e7812913c9036e5d588a110ea225c5c288ed01c6038454787b5105e02cc084826d081501362ed8013001200bc52d85bd038605445d58897170a142406988a30ee6228443a889f0fe6098415483bf05e60be409582fb0652078c36b8a9713ee25fc4cd87dd01d2068406d828b0426165c631804d0492) (ReplayFast.packedGroup 6 0x8c24a8b3511461dcc4508875169a1b8c36b86db15c625644e686171d662a3c3d38aff00521d0c1cd87df0f7a07d46808d69037218141e886e68053258c0e140278e1a228c3b9807d11322c3c3e98b49016e3044029879500c217040138d128047051436b89428043002461c800915b2008c4f2802313ce008c4ea80290042008c004804d1b5e2f7c0fe808f83f63422014c021005e296c026800900520c5418f874307820bec0178ad9011e03fc154813704ea20a44cc8dad096e02dc44c81bd16920b340e887ef0ef61cac39483f5131e11cc2608492826f31ac0ab8ae681ff332c49a89b30f5e04dc3848c431351023e50b89ab132202dc0de80fe805300840118009009a023c6d78826804b00a4012850b1219023e017802300122b6432a84950e860e6c0474157896e31ac152806f1c161ec209bc1fb176d03fe1548c6b03f6397448183270aee044c1708230811f296c38688a30ee601f444b8b8511322c3c5a489d913be230c47f89db13c2384c74b8ccd0fa6014c3f783ff0f2a012c2e0883d0862141a010c0210046279a010c009009a008c753808f026e008453080ff0069015e3d18aad01c2015a09bc6291275008601180091d4e26f40178a5b0e1a225c551808f181e0b6c0f1802081ff18a434d86fd1ba2089409b875c811f008c0048ad913ca008c04789e681f716fc283408f805e008c4ec89d5011e0c244de408f805e296c02680091d4e209c3a189e1073605b4340804313b6014e38688a30ee602dc3ca889916921a045b28c1100fa225c5c28b0f0fa62abc36d8083151d010e014802518662432015c9a91aa610144d94023801230ec0048ad9009a00bc07d839b077a00ac3bb862912762f7c24a8053011e0d3c02180ff0046286c51f8a2913f2273c4db8ab5130103fe52082911439010e021857111e606d42d5815f00f203fc30d408f9c163a2a011c1df0ae2296c1a783c7112e2a8c047802302ad077e346868f131d055e1a780430ae227bc4df89a7155604bc4b880d3187a23cc6dc80b90369008e01189b11352346c4c340238db629841e388a30ee6225c551889f172e22645a68b0f00860d8c011815705162cfc1eb819111e6346c4b9415780fa264c4c4898f11761f4c30b8a8f0f7a340455784011c91023e50a89ed044e27fa029c69b0b1d00ae0048ad901f60ef40158053005e01341cd815714b6023c4ae892111c228fc5148a5313f2291c4ce812b05861a2444c889711462d245878b850ee630443e98083066e0adc0ef81eb8f2a13b20efcd130efa09fc1e9408f80122b6407d83bd0056014c1cd827503d629044fd8a490db6023c15583851116077c21782cd01760d52047c99f05162744182892511ca26e4047868b1042223c1b88373182907ae0048ad901f60ef4015805304ea00bc026839b02ae110c32a8a5b0e12227c45188910ee607ac15b822918b628944aa89cb147627d4110849506121b6c66383d71d6a08ca114c1eb056e002456c80fb077a00ac0298275005e296c026839b02ae1c24451877311322c3c1148385055600bc52d80b7037a10bc1668355017601ba114c3bd073631040058dc7105204ac3f187d30fca341c6668253016d07ae0048ad901f60ef4015805304ea00bc52d804d0736055c38488a30ee6225c551889f0fe622645a68b0f169229840f582410452316c5128919139623644fa8999136612543e986170db6258c16d81e51a3d08a613a8709113e1fcc53081eb11322d241cd822914c21c2444b8aa311322c3c05b881f00de137403c82b3028216545c180a30142034c16e89c511f6389c4d14229877a24d46cd882880a70134004802f0d4e2ed449f84370dfe014c6b2415794b628744668945142a3aec4f68a1b1386285c18480b715021a0444f88971146224455187730f2a055c15b82b513220a2c6838c4d198e12ec3be4157935621843ef81e3176d00ae0048ad9005e296c0ab822b0056294c5238a0b041310143438085021206f408fc0a3085d00ae017800915b2055c11583850556013407d83bd023e2ed424a839b14b6087411488e5124a25845208a2b13f62834524820900561fbc6e48b670b82220c2cc85970be60bec33a42298012055c08f804d01f60ef45da822900de13740a081ff0b261d6c3354229843a00bc0048ad904560e141558e0b00de2e8c2be81410b520754463818514c60cfc05182288457287450a89ed143627fc13482b5044f346c4c84157823e03ec1de839b00122b640178a5b009a055c1138a53148e282c343822a844f00bc026800915b203ec1cd83bd02ae2ed424a8a5b043a089c472892512c2290451589fb141a29244dc820900561fbc52f8dc90b82220c2cc85970be619d2113c21d005e01340048ad901f60e6c1de815714b61c2444c889f16922e5c2e88023043a1c244518773112e2a8c44c8b0f14c20ef45da802f0736089c705806f0b1a164c3ad808b0b2a19ac6e481e30526272c4fa87df1365089e1de88e31769055e50e8a1b142e1a0413d411f805e15c407d83bd00122b6452d804d0cde1b1c0ab82ab070a0ad4113836b023e10bc16680a305f60cfc1148a53148e282c116c405021108a652d8229083229241048be2845322644508b49168a1744211822d0fde28044e0863f12e5089e155813b028206d46c2822704520b3c4798b90856b)))) (q (q (ReplayFast.packedGroup 6 0x1dbc3068cab18ca104c69d863502760d6a006c00914aa002452580cb01360024525800914ae015c04685c70bde16f40048a1f11d224a44b289d313fa1e145168dbf016e225c0de8b851d7a00344dd842f017621da006cdbf11322d34184800c811b023404dc00913d10236004876f0b7a04b404d8733070a0232065c68114ad02363b7873306de02345258a5714c22a04404889911422d3443a8951143e24a44dd8b25057d026e2c083e1003a0944738836a812b287c7508a4a80af00244f480570b3e135404a8a8707f21ccc0408e4d17ae158456f8d5a812b13540048cab07ea02366f08a56810f0dbc69a405780121dbc26a85a5150e0fe439980811c9a2f5c56f859105da335c2a78662809b0c1c4c1404384ae09741f5402f89362fcc0468df480570ee439f4021931a0c8c4b8400d9a220552004cd4d0011002e3148d30801300243a2802f0042010c015804f096e398c289800b1b8e00343a683af1149010e2f08b5a804300243a28021005612dc02184cf1112209a021c0090e8a00bc015804f096e0084021869d01e229f415185e10eda1cf444d82730df6116c3354043801200844ef89e50e9a2752015c02b008600243a284b715b2222439f8a990761010e01585e10bbe002444488f10016371c3a383e3001900ae01089d50012277c3a589e6804300bc06880090e8a12dc42287710e8a1cf41dd8c4111e21d2c6e34009825200ac4f38009187600ac5208021009a002456c8a5300ae1f0c5658df311e2034c02189fb005e287426c80951306251c57485930b1a11cc2ca83e1030a26e455b8b4f0f89015e5298df309b210ec478813f15a1014e36586f68057002401080530056015c61d8e57010e2b646db408780e6136421d80cb08e62eb202bc02b1cae014c01080571c46321202bc02b1cae014c010800900e61364026802f01de1f0c28a80d30a3e015c2ac8b8715aa308c4a38bcd00f20db41f085a907360614389889711422a8c5a2809a80af00840048053005603bc3e1804d01b6021c02b40ef89b212a46b240db887634aa015c0530042002403984d9009a036c01580ef01f212a464e806e81f30a2457c40ef801230ec015c05300420024039804d00561cec2b18c848057036c029807300421364004802b00ae10d44a48b8680af00bc2bd83408057014c010802b0ab20602015c0090086008456c80db14ba00bc26c835d1cfe1c2444c889f112e2d245cb8aa31c5e03bc1cd80570f8614540698119022e04bc015838505560b3a02bc02f00122b642e8841f00ae1b5c12740ef990a008206dc0530042013421d80db193a33f206dc02100121364029843b0a2a147c3e180d3096e1d5463c839b005e01cc753809501f2308c4a38ae90e2601e444b88a107c216a45518b45030a026e04d82dd0f95026e58e89c2812b10ec3e1808781de01ba03ec3f509cd015e5268aeb1489014e004804d004213640298c8509b2062c0c3847b0f85014e005858280471e6c5f9877900ae03846de40218012008c021802107c62792010c0210012008c6d880438eaa1d02011c04300122b6401189e4808700840118db080531b042ca83e10e4e0cc472440238046002461d4023804200bc01186ed005237f45294029804237cc011c023005228a46fe89da8053008c014800915b22792014c023005237f44e74029804600a45308309067a27e2014c0090042008c021802f14b600a41b18621112e2a8c5c2802500a637f44fc867b0cfa196432b850b01ba37f43378a0b133a29744c0803d0e860e6c3ef89b7067e21fa029c621112e2e14013814911322c3c59a8b490dc2014c4fc893d067a021c54789a702fe27d2029cdfd12ba014c4db82ab070a257402989b70c42225c5c28027029222645878b35114221d4551889f159e228c0f080dd130201f40f6865b152226741f9833f07fe0b340ec8a4680fb038406e87a30f662cd432e842b084e141453b87dd0f5602cc0e280da80a7188444b8b85004e052444c8b0f166a228c3b988a110ea2a8c44f8acf169a3acc0f0805303e20b643de8d1e80a72c3c59a865d0a0a026a021cdfd149900a60178a1b1bfa2762013c42d01f5008e0108db10dc6008474a86e3004200bc52d802905560e140118a5d0cf21a3c535815b14d227dc4e6899b0c420764450842f059a2d14051833f0c7e25fa011c0290dc600840178a5b0046324c0218e250dae0e141558a69005e324c1b1804d0012273402984950e22225c5c2814912b2228c3b98aa3113e1fcc44c8b0f070a0aac15b80090db62a3c3d388170f261d0c1cd87d3004e341c59f8377050a018668d8038804f266c0ec82cd157e0cfc4bf402380521b8c010802f14b638bc021856d005e1b8c71783850556008c24a80270612298c22089ca804f1b5c3848899161e2cd444b8b8506c60e141558959139a29140a480b7004e06f41cd839d085e2cec54780a302b205045c18d851a02072c4cd4023809a00240114029804215b40108a61001200bc52d870d112e02541b18b85004a226458788a30ee62d34371804d005219bc33c868d0d1e29cc4e68a090292014c24a899b12b22cd437180090db61d0c547839b156a1ef44bf8d01007a139441d83f51aca11fc254846a80a705144a14029801201340178a5b004229843868899161e227c448889715462e1404a802506c6) (ReplayFast.packedGroup 6 0x4fe48f8a20826f123402f412f82c205f40da412d9cee017a094c055147104664e98a5103da0b7a065ca430a8a032c6a8411788de281429e897a82271cc439783870b6503fe352871c81f70b4427540f190aa11d2077c4eb143d036e02f875d18e9033e067834517520ab410640cf8176083204dc5e7001217aa046c4910b7501465d08da4806707e414a8238806318a434c864a805f2f2463d402985560b3c46380c904b6017a00fc00913b90036078800d0012007c01789d2803f13542d2858b0e462f4401480090a3e02046b683f5090237c406780931b56007c12d837b07be231c6f4402f801a1c8c2d28bd109aa162c01480510792002449489651496290c34088c1016e226444f88a1169222445a28e0707ea020472680a3005e128401884431ae6159451689850b820c3c06e800f021a17dc37386db041e311a018c6810012230444f8891094216945e88e4d0126020405b8a4309aa283c25e86e70db60914019854f128e00c428e4033948625944948a2d0c8e17044dd87a314b23462017c0091496230444c8b491c0e0fd445088750d02003439185a517a213542c5802900a2290c136802f141e35cc046402f801223044508875113e224405b868100a2290c4b288e907922fbc25e86030dce1b6c0a68245011a1e64186809a805300243b7802f14aa002410e89d31afe020428f8028805f1694004855d0f5235b465a84811be20564049807300ea2f5c00f835f156500a60148009005e22845a285ef125225944fe8de106120fd425080811c9a15842a480a3130a28b400781950db60222017c8c103761c42014c00913fa292c6f0830911820fd444b88a10f5202047268b85168a283c2b085490146261451680dd05c61432006c00914ae002452a800d0e8a002463d84f51b9601442d08b6b0b8e17bc2de88e9125225945258a1f0f0a28b470d89bb0d021c3c44c889716922c3c5a68b851c0e18cc6088c310a120ffc59281c7005e004e3d082be801b002452b80f10026003426f80330026003400489d300521a3434786790cde002452889a10c52036c19c8c3481b700245078a83145a1e1450f8a43079216f470d80ef0c4100a600489d301f60e3c2de80db0012287c3c28009141e259415b86d70db21b6c5288699150628b401482330e6e051c3ae40fb8b7a036c1e4800914861e1470d8e3301df03bc44b40f9829228b2077cb851546283c4b289290dae1b6436d8a510d322a0c51681490a0e1e7420f881b0cd6078c1d082da81b70f2400480db071e110c1ae8709114221d44a888971546227c4488a43143e2fbc25e895f0b2a166430187370eba1b9c36b86d90db6294407c898501de030c18685d3134103e613e892911d204040cb80410f462fcc14389a10d362c52077c9290792015c0d140db88860d7438488a110ea254444b8aa311322d3447489291486287c70d89bb17de12f44af85990c06015c64b86d903461e8c1ac8af304922fca02bc17102de0b72019c03300121354009800d0c5203bc70d89bb01b61a345078b6900ae147c65140db80120034009862901de26ec70d8a43079238cc44c8b4d00ae283c2a080db190639c44f440db801216f406d8a2c81df169426a8009071e2cdc39b8d0b1a761d743248d39027639d206dc709114221d444b8b8511322d340048a4313a624a470d89bb00ae283c25e8d5f0c06052428388ed084a1b6c0d140578c521a64208864f15923932009c00914ae036c009805681b7002452a800d00a216843b58b6b0bde0024474892912ca292c50f87851c3626ec6f48681118202dc0aa8899164a2c3c3d08ad280a31dac2d08acc8027003400480db14aa0024077800901f217642ee84d90b7a292c5218a1f0f0a321c05b8b27037a22644508b4910ea381c60883f507fe025421c80fb13760e3c00989a100a21cdc1f0846513d1014652580b7037a287c5218965125231c475b80ff130a17f400a808b00a227a207fc4390ab2349419d846902260b5207dcd9b0266268207cc5bd14b61c2444c889711422d245878b8510ea254452d892913a6292c5218a1f145a381c05b85091d7a06f407080f91376370c4f440f99d6601da06dc0db01e3002452a40db8012036c077c6811495036e00685a50b7a00244e98a4b148602342ee85d9190e098404d8e1b061e032e5fb8984813700244b2892911d21694540881f1012227c45083f5112221d46b98081141e147c2a784bd0806261430186e7033a065c36c82450f49023600489d31aa21c2444c8b4903a20fd40408e4d011a386c18780c7130902365168897170a354444c8b491486228443a8aa3113e22441e4808d137627a41bc8ebc811b07446188d9b04da274c4b288e9192e023450785651d79023625e8d5f0f321b9a006c00d00af002452a8033801236d2006c00914aa00244f4800d0c52015c00487770ede185430686110c1217bc2e385c90b9a117c0198a570cde2984347868d0b7a00243c28a2d1342283c3868897170a141c75e841f113900ce0048a57001a29843858897170a2a8c44f8b97112222645a68b0f0b7a002450f89d313fa1e1451689bb1d7a185c68885bd0a0e107c28480d30012321c1308965125223a40418a8f0fb600cc507869919a900ce0468e4909d6166c0518901024a00cc229408d888a100404b86e680af002426a8d330b4a)) (q (ReplayFast.packedGroup 6 0x15fc39e873b01221c741ee827301360a7c01588d703f906ce0b486cf07c228e200ec1690d9e184c1f08555003a00ac4ee40918e7a063c39d401d84aa1d8438e81690d9e1554048857f036607fc62f801d04bf026c53e401d8d9e154c0b1815d07c2007412f834d05472d7c4ee425f87660faa0ffc761012206cc0b486cf0aaa31520d9cca715b102460b481e1012209543b0871b0a3e1b3c309859504be07843b0871b0d9e184c2ca85570ade26ec4d08a4b14a22c640d9409182d21b3c00e855302ba02440ff83e113b907fe1578116812309543b0871d0e3605a42a9816302ba1b3c3098555003a02441a683eb0546155c62a8075087607fc33542a38ae61bec22d8d030cd5024638d871d0ab63454151809084bf26845258a1f177a097a048c0910cca1bfc3c3806a85471c04048866484ab05a436783e100aa27720b4c7610e5e1cc40b482551d62017a12ac761054507863b086a90d920784397873102d2095402f82a389121bca106c20d0e5d078636486a90ec21bd2049c2ab070a10bc1b5809302b20782150c1af0ad6189a14ec5af1b510236399808d0e610a5e1cb82a484fb26bc00489ba847318a46104235855a01aa111c0c306520b3a0eec0090ea616ea076c5d501d9062e314871d069a34540ee40ed8bae070a04cc2b300d5024625286fa805b27a40fd86a11a4e03b417c8091005a19ac07a809906da37541b38297167a32dc11a845d0df61ca437b40ed83f603b45dd818b03860ed44f440ed81da062e1db89e881db292c0488d2701da0ccc4c2833514ae283c2a382fb0d0e1c3c4518773065a01041cd89fd03f61a84335818b046a09f414b83c5116e290c5e08d8283171a8465b83ed0446017437a8c690dee1d9c21d84cc81db07ec3508c73071a062c016866b01ea03b411c84a50082187465b8236847307ec350866b1776070c14b8539101e11741f686f68123349c0fd86a1064e31ac63b8c0d0736295c016866b01ea03b40488a2d130a0b3c1b782a1053a08e421b8040854327f45c68bc914850a4e32184fe851319dc3cd8d291c050a1610f8b6084ff0aac1b5421f89b601aa0b6cbd70ec216dc4574129810228e208bc3f706cd00ae068816d01a228bc14480d1025200ac08b8487043e271c0688a2101a201544d780d10b2a37fc4bc421f9d5600aa08bc57f147100ae068821f00560cd44e3402b854203441498e390512045c142821f025209fc02a859518fa0ad4151802b139e1d344df402b8ffe00aa151ca310546280a15ac80b1462283c151c2a3135d00ae0158cf100d10a8e202897913e202bc0d08e1509cd0a860688a2e8527087c14481290b2a0a4c4e48a2311a20cd456e8a0501fe28ec4588a3c8527087c144812904fe01542ca82a105261a9407f871b069615ca150c72511a225b44e789bf134627143a68e188527034451980d1043e0a24094827f0b2a280c51088b105260a8456e89ce852721b43a68e24843f0a24094827f01a2165410f82930e4a38e453887251c7228bc1a58a0318fa0a8420284e510922c3c5c2886f05462f8451942a3945227bc3a68ae4854328944fa8a47148a1d344364293851204a413f80d100aa16541498285145e25e44d78a3505421d344f842a199f62c3c4378ac71c810a4e144812904fe034402a85950a4e0a841498978852b2d245878eb885270a4c51489ad13de1d34563429385461fac1f7421f85ae04a413f80550b2a1a9407f871b06960a4c2b98295043e1cf2152cc710e61087e1de83bb03862edc39d84ad094e34ac10f8bbf08d50a8e3f58bfd134d0a864d88a2312f6376455c81d2852b202c175429381a228e4148cb5d0e7a0ef41dd81c28513034450941298b7a1cec0944117850a147c71b8116850b1aec594427f81a20dfc648876509222ce41d48a3884f726a429189ac817f02fc03541bb83c606ea13ac4d700d509a62978a2b130614c4506424b849628c2130c3a70385094e26e806a849f147428b84390af5092e3408a34848328c405b8a34847331fc63b4233891e13fa118c50109fe134c2bc40fd8d7e03f4238422b92ee264c5008a1101ee2892114c24b0541089e1948ce6844b031c2b081b8829f071c0018019057a053c66c4221864e39843098872836f0cfc01e86b30b8621fc1568ab0830700f467980f30f1a060c0db40658d0e019210ec5e50bc6070a108c5af0e65083e29585fe8227044c3ae85b507121cca106c48d0eb107f6711873c8353123c27c406d85560e141b584af00b2017412885bb10e50156036874f147201ac036874f00aa059c03c82ed1a16323a037cd050a0101b61c2873300da01bc00481678b4a0152036c3850e621ccc24881df055601b402f8dd301262e7a036c05900d901be1c287310e6612440ef82ab0422094402f806d82ce06a2035c06f00da01ac0e141e185560e140f041f190a237920f0cbeb119d077e1c287310e661d74369815d095d07463ae86d30712304a0e2c74716ed070e643800918a106ee1cd87de837316bc27d41b58d921e5a0c3c55d0b5e3502028c0510c4106062a980c912a505fe1848af482fb0aa45c94171873630220b7c0ad09d105b63a78a3882c312341698e5f09ee16ea0adc0a3018e13a450f4157947235b46f8808082ab2534004896482930024517414585561d8445783850e62154c72f815d189d) (q (ReplayFast.packedGroup 6 0x29c0358d38819f0aa419240a79376024c52a8a571b961a04384889916922a840de80a70396268419c87ac814f1a043848899169218c450f83ff17ce26ec550896511d21e6c3c9838f143e029c0de86810e1222845a2889f1122226458783c91486259447484e9052e035c4d082450076033c48185f9130a095c4e940d7871e287c44c8b0f014e13a42ca8737037a2594494801501ae26146e180a081af28e42ca8a1f037a22845a28897154604041918b9101ae28b426c8591090a0e2c4e980d50fd1035e06b80510be6042a14bc42f0141029e0de89651252028c16a8339067626840538984852b1c2458486e6828709d413d80c709fd03f6064875c812727a46e5876f14ae024c52587771471024e4fe8a550c5a1a0414a89bb05560e1414b87310e66124402f825b028609444638093119e0dac17d8a8707361c2c40f8b91114603f419f877318890a56340896512520c54385881f101222641fa8b4d147203f415f80a31c9a2c9450f40fd86de03f450f85a50e650a4e05e84fc8513169439b4223945a0024510418b80ea01c404d81b082cf1c0403588f881f72d2458780fb0c6d03f6004862d09c2025420386e3079231ec4b2892901fa26ec53d837106e6202403b8223051103f6004862d09c202541fa86810dc60f2463d870706de27a415581670b2a16841f085a914861dbc5bd8b27173e1b0c46282511132028c1b58b0f1bea16042c28b91145a115c19f811d022a34940c580fc8513290c29b8d1d0b2a059e004862d09c2025420386810dc60f2463d870706de259447489290e661dbc2f781670a6628b45d58525113202dc58782490f421df424d8e2682cf18b4371836f0e6e31c400483c90e0e1ccc3b784e10d0231ec4f4848505de2c44121825b044626ec463842f055609fc46782fb17223a3c2c4839b15020cfc0b389a0844717bc34080090dc60f2463d896511d20dcc18a849b1502202444c82b90dae2c3c58d84e914a228b428f8222848b1b9c12282670f310a0604c8b6084f7184c1ca861303b601ac106426b855609ac30981db04e701ac169426b855609d4439875d0da203241b082930e09097e65182ba812332840488e6303850966194883e84af0c3c0884255843e08d664c851884570eac1d681c2844f37d42728d3d1c09088e21c84d90b8e1452009c0b10025085e25082670f45083611a82d284071a1c562806483ff073c5504183866615640c141fd81520b020f8c0bd0371051629e81448197032c52b418983121bc20e2c5410389009e290802683c314b431f41b38552088a017c02f14dd0306154822680d703040354135826a01aa09ec13d00d503d607a806a817302e403540bd817a01aa05dc0bb00d505060a0806a813b02740354191856201aa045c08b00d5063e18e8e30831710d42ac851a803f0bcc1dc801e82e3002451b41698a7e02bc084416791461dcc44f8891051631341eb84b10322187a09cc13900d5058e2928b890c4103fe2928c250c4103461d1837f126e1cc424883e907ce058c12b805e80f7052c0a9820e80f3031c7234007800e20ca02ac18f17f100960b2825905960e6200ec025001227a4068801d0ace01e200ec025001227a40b3844713fa015406884d5003a13e46b683f51a76028c09d8cd700f603fc1a581f081ff26ec4d08a5514960c440e68685161a18c203dc4130eba2f7203cc025001227a406884d502ce01543c18025001227a4068807b0ec6059c2a6806b09aa00240a082b300f220345e385eb165e0db203dc00902ce034433f87330ace2f5c1748622804b28e43a7873d13ba28e43a7807b0e760eec0768363077a070c25683b90b7a009400e8a3510a601544d789f11442271c0b482fd01fe1a941a5871b0cd604fc28f81e30a1d05a64ca8055135e05a45188d9b11061dcc42989f10e9e06cc4bc81710e7905a6429874f00aa1a5c0b48629031633ac1578e630772074410641b3932a27c402a89af1a2a280c0f08a3102d206ca0f0c6910516080c6cd41b38d2e33440c5416d8dae28ca0b4cbcf0c261b4c45a414585020a9c68640f78772277203dca330dae007451a404f8dae28d2012c74f05210076027801d10a605a200ec04f003a1adc0f0876102d2051430c87750049013e0278a38804b007434e804f1466007435b80250afe1ad40f089e902da02543584025809e00940b689dc804b007434e86b50d6e19bc0b488b7004a28444ff89911432270c73481ed084e085a012c76102d222bc2ca801d0d6a22dc538804f01ee040434e86b70cde078401289051192281c4d4898f128227ac4e08a0905fe09ac03d88031582307203dc407039a258c68882c1052a02a43f88288804b05a400e86b5116e29c434e86b703c200945ac885b159e183a012c76102d222bc2ca801d0d6a22dc538869d0d6e19bc20284e51092213c5c28ac1172e0094736807b03662f8413d826b132506ce00e84050d3a1adc33789b516a2266a0b4c9dd009f007434e87611d1a013a07bc01d0d6e0d343b0871f003a1ad434e86b703c206cc2b988b713ae278407b816912de278c185898a81ef268c4c489c312da03dc4e041b38ec2157c0b68a3903fa024412f416d8ec205b42f64169845626b2050c01f13d100ae050806a803b1d8400e88af13d21d8400e88af003d00760b486cf0ec21554309801d0366) (ReplayFast.packedGroup 6 0x277458787f3170a0a741af8a130ebe28d4347828b042606fc0e681c9146218a40e886510c9a0fd434c8c5d0212280c2cb8d7706210d7e00e8a3704ea2d8451881cd0e7a1d44120416781ee007451b80ed145e0d6c10e8149144216f40b389af051e225c4ee8b85055e0bcc069850882cf07ec07b801d146e03b4517874b00d20d6c10e8a210b7a0aa417980d300a2284c13a870517da059a034c2fb06be26540fd806913b90d7e00e8a37063e0d763e689f086b730ec4ee433d81da28bc00e8a370e8e2a0457a833d146106563a483150e1622645a68d1081db28e4076892281b3065406c810a86b305d40bc8da4820b138c08282c686a30e1400e8a3712060d3e0de824081db28e470f80ed14720eec4ee4261874a0982076c0ed14710d36518867314650c9600e8a370cfa1a24519833714610b2e26382a0836f0b2c13a84fa8297052c302417d8d660764192817d036d0d2e19b8a3286931d4436487c9115e12345eb4343873e099a1a0c17b12f10cf619b8a1286730ee43af4083912e2e1404140e381c60b740bc8050816713ac61380b2863b0cdc34c8a1f1506274c4c28a2d01ba26ec057801d14ae14fc04f8629063a2a8c5c282df0a16078c20f866881730d1405c8122866f09d414080a0866b16f451c85a70dd50bfe13a82fe866309d403580d6811b02342f6430d817a13ea0efc5650619050e209814280931a54024408d979622f2036c385011a057403641c1980200240ef838505561f240468c290382397c19f8e0886571d1460d402192d200820f9c1f3073a0b6a192c0bb1a59060e10f818283d719cc0f54323817623e210ecc9b04390c7642487fd19c90c661228846862f19043824311815202c4137430f9496207c52a430d88222d8c37f829284470c640e68b211b650526111852b02921c1c6a842f586662dd417a429d91de1f3a038c07500e2026a0c0c18105390bc620887d682e71acc2dc817282531acc178812902e71d740b9430b89a635ba181c2a904b10bfe03584fa85670e3c5a5410f8566043a17bc6511ae2194a178c4111ae50bb6062816a831b06345e642eb87ae091c15d42e984ea24b2172c2af03860edc1b6417182e2295a137c26f0419089e12a820c82ab0554667415b82aa056c113414582aa056c0a2414f82aa053a171c15b02aa380a011c15b02aa008a044c15b02aa022216ac1550f3103360ad81550199025e0ad8155012d0b460aa815b16490b1e0aa849a858b055416242c382b605545b8421582b6055410a42bb82aa1df200ac15b02aa005203bc15b02aa01da15ac15502b6389a159c15502b63732158c15512ad0ab60aa8dc4854f055468042a582b6055468f41a382b6068a14fc15b02aa34ba14bc15b1ad10a360ad81551a9d09be0ad8aac84cf056c0aa8a8e84af056c0aa87a684ab05540ad87a2848b056c0aa8780846b056c0aa879c80c7056c0aa8062845705543bf422982aa1e7a025c1550095085e0aa879a841f0554557420d82aa2fca0f8c385014107061c28ddb0119001e0038a4a834f156421c8234833b09bc11441978b2a21ca09ac1a7017e04d40b54193843e2a520bdc4390ab20952067c191019d056e0ad891082e735140eb861282b70024494414d9442361c509403b9bf2280429d8a10802305540088d79007504a62a5841104ea246a06fc56103e1035e13d84ff08261dec10640cf81e62e9c5788cf5095a08aa053c4330bfd022e5218537143d020602f85ad168501562a38b0316dd012660b8054808f386c0064045803a268418c8a56801b007452b400794ae372c52a86810e1222645a4862d0126290c5508631037a012402284bd000e011c4dd8081001a28e2040ca571b962954340870901262264587838f014e26140b78a1e808f295c340870911322c3c4b2892902f60adc50783f50d021c2445088751486287c51c85a501021bac6b985650b7a28b44c2819d041d001e52a84bd141e011c1fa81bd14ae1a043848897170a18b447489290b2a17c42cc8a39143e00346b989bb145a071c1f8808b000d01160228a5714aa1a043848899169218c41fa8aa1037a228443a862d07922594494829504ce035c2ca814d0b32180c51c8a1f0b7a020400689bb0e3207342a7828d145a1fdc2e08216801b0e3c067800c81af1a04384829504ce011444c8b49154206f44508875161e0f244b289290c0a17ec0ce81930942261403187fb051a29644dd838f014f0cec0ad82d48093295452b8dcb0d021c2444c8b49154206f431888a110ea225c55180930792290c4b288e91252029c024847708fa0ff423c826d0c0a0a54250817304ce068c3d380630ff60a3452c81c10646081c4dd87790716274c06a82de814f295c52a86811b961c2444c8b490c620fd455088a1168a225c5c2889f11222c3c04983c9148625944748929014e07340e789a1048a2fcc3cd84b1097a12d441a8793141e00ec06b8a1f07fe2c9403b84e90be217e406f8a2d0dae2944353843908d600f44c2831b0221037e283850901be10c436e8d2081af12f450788e912ca1e6c41883f509c210240cb80a301ae26142b2812881af1a0438488a1168a225c5c2831b01ad065e7268a3881af12f450788e91252043408880d3032e17dc6b483f10dba28b457d8a50814f295452b8dcb0d021c2444c8b49154206f404989bb071e))))) (q (q (q (ReplayFast.packedGroup 6 0x16410680610db2095436b81991466180c03486e51806271a030c3f5003a28dc0768a2f0a3e14dc2a28a1312f209d41494059802226bc0d988991692007451b807f13e20c540768a2f0e96207c34088a110ea12ec37c840304da1b5c65f8a0302920d04519404f802226bc0d988a110ea22645a6801d146e01fc4f8831501da28bc3a583731a220afc50980a31aea09d428f84fc8093012400f8a31003a28dc03f89f1002226bc0d984a10b7a1b6c44c8b491542071c6cd88971546277403187ed0dae30ec0fa89c7181e1f7a024c011135e06cc44b8aa300fe27c44ee85bd02ee05e461d8abb138d007e00889af0366228c3b98897170a22645a68b0f00fe27c400e8a3701da28bc4ee831511a6007c5198049132a258c37086d7146a02343a88c1f036a284c148836f0b2a14dc5538a21057a34f401381fb037e0a7a024c01f1466012400889af036622645a6807f13e2007451b89dd062a01640278a3480b3307c1a486ad06de322c329404f803e05b2024c6c9009d007e02c807f13e200444d789dd0da22f5c0248a3500d2271c00f89950d3618a40d988971546199c0f181f90fbe0e6c64f809906c9016603f89f1003a28dc00889af13ba012451a8069138e007c4ca869b0c5206cc44c8b4d062a192c32681bd03ae0af402c836f02ba04dc39b401f802226bc0d988a30ee6227c4488899169a007451b807f13e20c540768a2f0e96234c4b1868f0516300c36d8c4d06fa0a5a008c07f13e203b4517801d146e01ec50980111472007c4ca831f15ea227c44b87f3170a01b451a828b01ee1a3c4e381b113ba0aac21782cf037a0d54109810103da28cc0888b6100c2087c0a6818b03d1044603f89f100da007451b80ed145e01ec509801113ba10bc0de85370e96090207bc01f132a01fc4f8806d146a0a2c0768a2f00f6284c00e8a37063e2bd444f87f3147200440348a330cfa27741548385085e0ee45af81bd0432084a036ca3900f603b43a88c0100da028200fca390022007451b80ed145e01ec509853700fe27c43a589dd085e06f40ec82410ea201b445e40119472028c00e8a3701da28bc03d8a130a6e01fc4f8874b01ee16542cb8599003e271c184817f113222844518b49161e2d143b984eb02b228c420281f10e661d4451a8aa1037a2774155813f059a081419f897903420444605801082b308fc3ae839702b2374c050413f803a28dc03d8a1300fe27c40768a2f003e271c0bf88a30ee622845a2889f0fe60c2405180f70b2a14dc4ca813f03621ccc16681890ea206f40618a3512f23024347818f03421fe20d8c38513b9062600e8a3701da28bc03d8a130a6e01fc4f8874b0e6e0b343ae8553069d04fe4ca801d146e01ec509807f13e203b4517801f138e05fc4518773112e2a8c44f88910612028c07b85990b2a14dc3a588d305920d5439b873301861d443ae8a3504960904518828b189a325c0e58c03052d007e051801d146e03b4517807b142614dc03f89f10e9601a405d897917220c840d0878911422d1408580d3003e04fc1548200803f0c9c00f413f85920a8a00fc2a9003d03de00e8a3701da28bc03d8a130a6e01fc4f8874b170613a41848321161e271c4bc889900d2070438480f7146501ee00e8a3701da28bc03f89f10e9609d403d859504f6093406384f312f2151419080e90e1a16f44508b450362034c51c8517027e0624050424d947201ec13d8a310c26007451b80ed145e01fc4f8874b19f228d4050842f031206f40ea8035101101ee13a801d146e03b4517824d14422fdc4bc854500d601ea126c01d146e03b4517807f13e21d2c295824d018e25e4190870d11422d140d8891f01420e1451c826b031109360768a2f003a28dc295827500f713fc1fa80d700f508fe43980a080f728c400e8a37047e01ec1258ac4847f33e451c40d789fe035c20986491c2104c610781308367007451b807f13e20c540768a2f0e962bd41478d4b0e1a1c2c5098a2112f215041928a03132a05ec094834c825b0aa43bd81b3025908660f18d9905f107a620f8d2a80c3007451b807f13e203b4517817f11461dcc3a5828b18061a3c44f87f3037a084c10c81e903da28cc1428a210b7e09543c7806084331a3c10c421d8932059a059c21705c61edc05941fb8e9606641ac83d4838303b43a881c113b907763e880a700720f4410c41d1818e378a0c4ccf9070a253c5af81d11c1210bc0c4881c83a303b4517801d146e0aa41c2825912f2151403f89f10e960d420d8c07f13e203b4517801d146e028c06389790a8a2042043c0870e6d057639b815d01320daa02cc62901da01640c581b11b42087c2888e4280b318a411f805d00b20e1c12687310e6e19440ee84ef050101263148ad900921d7a046c751011906761f483e50ed2067203fc9dd00fe28e20b3c5c5046a219a084c755198503de33c8a3480f703b4517801d146e28d43a3870914f20d2c125406986ba0d6c076821d00e203dc03489dd055e0be46cc836c80d303b4517816702120ca44bc81a1056e07ec4ca81e301ee007451b874b00d20d6c10e8149144216f4469875f146a0cf4347828b113e228445187f310ea1dcc0c78d5707b2302c03d82ba8213059c17381fb132a078c07b801d146e03b4517874b00d20d6c10e8071029228842de88d3135e0a3c44c889f112e) (ReplayFast.packedGroup 6 0xcc4020807f029a08dc0fb82e0804b00745e4898102e6016c02e802104ea02044b9868d03aa0e142d7802f037a00940ec81b709fe25f428f83f5120d07565e485af005e007409482a905f60c0c16681bd0042076417f851f03620c844c080b712f906c64fc80b713e905ce00e812905520bec3bd8303059e0b34064805f03aa00820b2c0c90aa500be017801c82c32f240dd414d808201fc11d412985f6013409480a082570cac0d84129870a22e201ac12b006a0532093c275024e335c0248259090232aa093c27509f613fc306848103e902e605c82810826184c6d54125873a0d0a084c6d500be184c27d81650e6d03b602482ef06d103ae6bf84fe80c716741158862805301ac13a816d04c20e9449b83df01d6044427d80630052335c12c84ab009103ae0358275047a0a22066c14106d502fe2cc859706ea08ac40c40b98c522ffa04fc76b047e1cd2019c69b007a00cc0e180eb0171011e0048046811b04ec024406d866e023404f817305d202fc20886b30c9e06f453a80a3025201b413a8187019a09f40d881611729033604f817305d202fc20886b30c9e06f453a80a3025201b413a818702c204240c58b951375027e094806d02e60ba43598411017e29d466b80cd013e05c445680a0819b0cdc046c08d0dae049205fc17305d209d4094806d0e02016405f8ad50eba1cbc39b825f051603b406683130602053409383db11650a2e17d809f02e20f6c179425f82e60ba405f875d0e6e0dbc39787450d66104432981bd04ea0164051812900da061c0b0801d04be09f2036c6b3066e00f40364289828209620efc23f10e502e60d580b880a70504356825903be094c126847500be128c14d8052850f087c1578c49028209dc172823d0c7a077c21a894a85072f3c398824d17ad0a06314869b068d092e129824d00bd07061c288cf16762e4416782d3064e382203dc21f10e6094c126805f0282061403d80bb15aa070411ec24b047a070a13fc7310e5e0934265416f8b3205ba13cc1f51cde0122138cd0b196a350c12c426b8aca2d0a113c36d00e209620ccc19f0332089a0acc4350a390046154832916ea0e34008412b8256049c1828158802318a4008422d8d0e08b2017c009005d09a60338279018105161438144832b1a340ca40d784ea035a047c41d011d01262c8804884b3163402441418282012209cc1390091094e2d58048849f1604024413b82760122126c5a90091092e2ee80488483171c024423f8b42012211ec5d90091053e1298048828b1a440a240018002053a118cde1001908be0fc8bd48103157404041518d5a054206bc27b01ad036618380d88433064417a40558d260152047c08f1a55005e00b82e282af00240ab418580ba0612109c885001904b6194812c84031acc14c41e9866607a20bec33f02f902463a9809083ff29ec00641f9998a00320f4c0f303d107d62c5804883d306441c641df8b2601220b8c00914f5007600e817083a3007417b41cb803a08c2049c01d0125070600e824e800f007400341bb803a32320dac01d04e106ce00e82688197007406541b1803a13c20d4c01d0c8d063e00e8bc0831b0074719418b803a372a0c4c01d1c0d05e600e852882db00746c64161803a242a0aec01d06a9056600e899e829b00744fd413f803a1dba09ec01d0ae904de00e8352824f00744e84125803a294a088c01d0af103de00e857a81db00744dc40cd803a260a046c01d149d01fe00e86bc809b007461189d1009a27ea03dc381047a09fa036c56505e101a626989850a9e01a452a88b700da274c1578cf516aa03cc25680bd005635b409e85e880db01a452a88b70aa227f44c2800d061201b4525807b1376013c44c8b4d00fe028c06282bf0aa60dbc1448048809f00745e08a43001a1c2c339804f14a101fe4c2854f019901ee00e806d149622dc2a88bc1001a0aac5fb8bb1070a07442d283f502c2331444281bd0c7501b6036838504d501b600e800d116e290c36481df141e15042a889fd06120b5c5e0854f09a626ec3868899169a01b40518be9011901b600e86c903be154445b854f09a60c2c2db85b90132326421f802b027a2004093812508c208bc0a84069803a26142a784d3001a1b8c03d807f1c3601a4525806d01260dfc04680cd9ada0122046c0c50eba1cdc27b829280ff00741bc8225012501ee00e80f3065e024c036c0bd12a501a631686e3130a01a4035c5a5009101a62a784d3001a13e41fa83f90e8a0c3a032c515031a1462008c70106450026004801080c712440d44029870600a2030c09705fa0f641418371044d016603580d6809f1c3403281490a8a283c0bd89848093004451c401f862a2f62008c011135e06cc44c8b0f169201fc4f8801d146e03b4517874b13ba234c00f8a31009228d4046875114260a4429b8a21199a01640278a030d0e10140428421186213ac0e3831080b3007451b80ed145e00444d789dd009228d43a882911442023450985370366225c5c287750a0d013e03f89f1003a28dc0768a2f002226bc4ee8049146a1d441488a21011a284c29b801f146206cc44b8b85154622645878b4911a6107c19c89c70c2e0334519875f03760d5a024c01f146200444d781b311461dcc450887511322d2400e8a3700fe27c418a80ed145e1d2c46981ff103e0fd436d8049009e)) (q (ReplayFast.packedGroup 6 0x4ec6e9404d8056024a018cbcf0506094c3ae402f98620832015c0791bca00ac0188a83005d00c64f48031005e01746f24035870a3ab2018c02f005600c4023804d02fa00d2018c00d014229546da81bb0002287c516862111322d345878525005e00ac34c8001143e044c11f803100b61d7439489bb063a04ec0d6816b01463392018c069081e00c2031c4970932058a017c0a1005606ec040800d14aa292c01789bb14b226840318db4805f02040158001005e3792031c439032604cc2e7402f870a0aac0ef8063085e0b340178115043e3492031c1df04b62c44031403b855600ea040c5ef0002020400681bb11d227f450f8a55149628b44dd81ff0d020c3c3858809080e0b4444c8b1b169a34440824091858e0ad2040c1df01020032044c8cf18ee07047048e528103000411f8385055600ac0dd89fd143e29545258a2d0a4a1a0438480b71132227c44b81bd169222445c2842f059a18c4017811b024204741fa833f13423134258861f08d216f4449407f8f7609541ce80e4805700ac0504069847e1cda031c241047e087c0fa406182762fc201dc0c1038100ae0158241047e0082015c00d00c600ac0dd8001137627f40ff803b14aa283c36c8de5145a287c47485ef00c201744e940618e1a228c3b98897170a2a8c44f8b9711222264587868d032a038c36d823504ae02243ec879311da02d403084011202313471e405d829e0172031c02b00b70e140ef805b0da612ba02dc05b03bd013e0ed811e805700ac006402f9722374a015c001037606d401d8709149622645a480950c6100860a7828880030024000818f00f206ea000c009001a002400089e8801f029406a810a80030084000802f0d92003c0b8806b04ea1cdc5eb8413010d008600789ba800300244f48275000200ac03f800f005607fc525804f11461dcc4508875168a22645a68001145a00340158149148627f4474800f137613840358069004226140d0806313a60abc040839b089a024465440638342037400f80ab00c501fe2a5800f00d600846b9807f09f502461b880628043159413584fb17ae0314010408180d6003c0408bd7081a09ac27f8cd7044d0206035802102760d9a034c06b001e16f412c813b00420e1c5eb840d0669000613a89e90002003c01584e100d602042de89bb001a23a44fe81ff00d2292c5218a0f0a8a306407481a10d0e22644508b4910ea30c40318d7502a62b4a031c5ff1aae018a040c0c704b207d42a78cd71afe072a000c0a100d6003400789bb005605e40b8870d11322d245258a0f0d0e30c45168a4313fa23a44508875112e2e145a684e100de00841b78bd708ee0afc05184fb09fe04446bf810103ea00042de8d771aea3524137406f8276016427f84f9018a0442017c093005700ac048807904ea003c01789e90b5e15740dc8187017a13e42068cd7012d00be13a802f005637943148cda80bb18a4624405b82761d72017c27501be003c040802f04ea16bc00781030c1a01bc02d402f801e16bc13a805d005e1cda02ecc71005616bc007802f055e032402e848f09fe335c08b40c9855e017c128836b19ae16c2015c0090055031e13a8d8103e900ae01585610b5e09d4186409797ae02640848dd70e6d00ae015855d001e02062d7827509f206e403fccd700b100ae0158079916e0282015c02b001901be0fa8cd701d500ae007802b005e0282015c02b0b5e1ccc39b875d00b604ec4f4405b84ea096402c8caa8057003c01589e9005f09d42d78bd7024e2b7c3c58d7d009100ae007802f0b5e1ccc39b802b13d100be13a85af12a6090466b8258805727f450781b5024e1b541218c7104ea011c017805b073626ec0768cd71a6a00ac27d405b9bce225c5518b8a805f379c44c8b491702225c551889f11222e2c4dd8a5507960dcc37386d90972274c00ec20f0249003e004800f02c204aa007c1f1001201ac007801d005e09d401084ff027201660248d0b04b100be2d7855d05fd007600e806b0192008604985530e6d007600785af0aba007413a827904e213e200ec021003a16bc439807f116e003c2ae827509f20fd4187400f80d6002400782a90e661cdc01784d3062e0162017c73700fe1ccc007830300b600bc0b2813e80b7003c18181b30e6e01fc154801d00422f240da871111322d245258633037a09ca007c05b00f227f400e80210e6e2f2403f81b500de06cc38889d3149626144748a0f14aa08c451688a101ba100c05b8b45037a27a421780a3001e043406c819b08920a5436c809680df031c2b0806e80ff03f406b405b804a01e40bc801d0e661cdc5218a4b141e1a1c10184ed07ea06f402d4079803a008426980790a92060427c83f5061e254c0648bf080f300943998737027e0164366841680b7016409f81a917ca154a02cc4d309fe13e4064854900f100be68281ca805718346bf81f4804b09ec13a805880430024017801d005600840b985b7004a016c094838504421ccc03cc553027d00be00e802b12de0c844ea402b804a04a415482fb00f2031c181802f04ea2dd4015812f0246086c10c404193fa0c7c4d0402f82e6050c09482a9018e0bec47c4025804a09d4112402583aa2f242d7802f003a008402081bd03b206dc012851f064206c2020c17300b6017417d8129003a008413a8081008207545e482a91026) (q (ReplayFast.packedGroup 6 0x274c0bf8899161e013400286c9002a087c00c80170141006602686c9047a27a4155838510e6093c13b4017809a001436482ab070a21cc0298253049a017c0ed842f059a02ec0ae4015945a0284439859504a609340a08df500be028c0c240118056290c4fe89d302fe22645a68b0f009a00143648d61047206f41fa80111376244c1b787370b2a1392008c4e5032e0282007c001143d0016006804d0056063c00089fd143e290c5258537000a084c0bf810713a600b45284005914221d444c8b490002287c0158a430a6e292c4fe88e9009a1b8c0c7802f0fba00440b889bb000a29443398c11186208a410787fb001e012c4d08015130a005c4e9818317ce283a00bc8a30ee61b8c37081a518061b7c133401591422d1444c8b4d161e14dc057822d0589003e50f8899169223a429b88a110ea1f743398c111862225c5c286e3145a148c01381310c061b840cc4005802226ec01581710002287c4fe8a430a6e228443a818f005e1f745a28899169a2c3c52588e9009a001410f800f0d0e1a2404b400f943e14dc5258899161e33344748b4d003e083c3c882290ff6228c3b9889f172e1b8c02589a1005a274c0078985006e05ec5078095119602141168453057217e4132400f91422d1444c8b4d0a6e06840078af300ee05a2002c655002226ec01581710002287c4fe8a430a6e228443a818f005e1f7444b8b8511322d345878b49149623a40268a2d199a058c00f820d106a00540fc8687005a274c07c8017000a071c00c843100c617ec2718638802f22645a6801f041e225c0b88b851546008c2148c9704cd005650f8537149622645878ccd114221d43ee88e9169a28b400f816300a2225c5c286e30096268401689d301f2074c00a81c709d9005651680e111d222645a6801f041e08344518773112e2e145518b0f143e008c00b842901de241c133807f0572098c3ef4011805e22645878b490002287c0158a430a6e292c4fe88e9009a1b8c0c7803d01423334104801114a200ec0d08985010226844ad86e10dbe0662008c001143e00ac521853714962264587802f007a333405082b713fa228443a818f0fba225c5c2889f0fe623a4026805b145a01440b1801113a63af407080f903a6020400e81f9134210a4631801500d20b641e6403d912e2e1444f8acf1132000450f802b148614dc52589fd009a0bec0208321061226144e9802d025a29443398067145a03ec28383f5012a107c35c803d0991019e10f806704d208f201dc8991692287c5258673182214dc45088750fba23a4301807b0dbe04c2017c8a30ee622845a28899169a2c3c5a48001143e00ac5218537149627f4474804d0dc6063c03c8a510ce63044050803b02e226ec5538c31005e08a4107804b0ff61e444d08093141e0b144c28089145a060c4e986e1034a300c36f8254811322645a486730a6e30c460886e1011100ee0158a4313fa01340c78001007601041908081130900ee50f8a4b0a6e082444c8b4914a219cc60885bd113e2b3c47486e30076261404089a112b61b840448a2d043e019c4e9822f154a085415683ff184d02264508875112e2e142e08027048a099c0cc8847054e029a01dc2b711322d2450f8a4b14a219cc6088b0f0a6e23a40d0816f007601ec15d820f145a1b841468b8c81030aac1c2833f1bc61cb416680c3049a1aba01dc2b7043e140c44c8b49143e292c5288673182216f4451877311422d14587853711d20684044803b01020edc1da8599015a070c273810b012a034c0ac40899496294433981a100f622645a48c1111461dcc44f8acf114214dc47489d30dc20294044820f040a2a94158822e80f7228c3b98899169201ea052c1a110ea2d142cc80ad0c0a036410e4089857608a465e4081856e00ec1cd808080f7302c319407991322d24525802b1486000450f89fd11d20134371818f014201ec01681f90082268446a804b1376016c0088a2c809714dc44c8b0f199a228443a889f0fe62a9c11181cd0096085c057890718ce211c3c980aa8023287c29b8a4b11322c3c66688e900f2082404483b7076a283c4c2869f002224fa03dc001143e00ac5218537149622645878ccd0142228443a889f0fe62d344fe88e9009a1b8c0c789d3061201ec10f805b13762a9c00f804b042e211c3c980a50d12088c0e680af120e319c055c4e303b902964508b4511322d3458788e90126025e50782c5034e2612049c89f172e226458785370d0e101446581690be238f203dc9fd13a60c240008a1f0056290c29b8a4b11322c3c66680a111461dcc44b8b8515462d34474818f145a03e42df801d04fa2a9c00f820d041e09540928c950fbe0f5c0f785f302b500764fe89d30612000450f802b148614dc5258899161e33344518773114221d45a288e9009a1b8c0c782b705560e14104807b03f22684049801d0b32067c3e980a7073a0c6200ec8991692235400e80698612228c3b98897154622645878b4905ba0b6c03480e103ca02ca049c10103c2057448b407b941e1a7c1028093130a00f419f839100f5024e4508b45112e2a8c0d080dd021d022615b88a30ee62264587853700f20e6c3e981a105d62e32040c1eb05760f5203dc72d070a0aac257824d15520b3a03cc2af070a0222033c06701e6078c544402f982200ba034c7950c65016e03d83850aa6) (ReplayFast.packedGroup 5 0x5c28f806b09f1005e1fa8b491b362d344748001079201ac27c8d350aca283c25e8403002e054c0a540139376292c52a86810006062c0c6889916922a84023830f161e290c47489850a8a006450f8aa7169230446188b4d045601dc40c8012803326ec001818b008e0c3c1fa827500d6021c27f8cd704b201242558ae0802f12f43408295192e0b540e7824705790056000833b117e1b44126816c802318a434d814f04b207d46f681390a69003e00081411159002e10f828500162a0c07b8064800b00041bf806104b1000e00084df000a000c50f853f130a14ec50780a100020dfc0d7876b047e027c16582a10daa130c1308042800b000426f8de5149629543408015001e00043b580051376005c008870e802f011418d81e9130900565258a550d02000c50f8001000a011c4dd870f11322d245a6818915420b445f4823f1695004e00083c9015207f415f824906e9003e0078de48023295400088991692366c4f489a1065a0342007c005001e29545258681137600043b580110e1e0bec06889e8802322645a48d9b13d2006c4d0400f94aa001402380030bde23a450f8a2d149626ec340870f11322d245878b4d03122a846088c3100260242002c23f05660002001c0010ed616bc49b827504fe137c108825d1622132c13c82328003002400680010056022c0028003001e004400a89e8801f0284007800300322944516802b148627f4474804d000a1b240c7801d02e226ec3868899112e22844518b0f169a2e1443a8773154e009c00f8523141e005c4d086e10042099c4b182a7041e09b407f40219d0620940fd40178d561b2400b814f102a050404d84c509561bdc024829b0495007e3868897170a009c44c8b4d161e2a9c47485bd0b82005c4d0867d0dc2099c12b879312c60a9c10782a501fe208c20081e7037e00e4580401d809a1b2401a8873008226842ca8253049a19f458d804f00bd0066002805d0141005615780f502820054010823d076a330200ac0310e560a1a008c1910509000e0078005009a00ac0c789fd1486274c0bf8899161e004400a89bb154e0064050850314a2274c0bf889715460c240f98899169a23a400e801f134204645528963073e1b7c1338257054a0a9c3df80e90006039a00fc031043e1b2402986ad047a050400f873704ee094c126870102a1007e1b7872b12260164676401d8b7a005c4d0811902ee12840b3401994a2274c521817f112e2a8c1848b85113e2b3c4748a2d004e0284018801902c610ac161839b013205041b6836700e21cac010401994a2274c2de8017134207b433e81190a0a197200bc14f00a500560158a4313fa)))) (q (q (ReplayFast.packedGroup 4 0xb046aa8207054a0b6c0ba82de800b37940008017068a004c314869b0022080406d824b029e00cc4f4808d09560012008c0130d3618a402389bb0006062c00d808b0e1a225c5c28899161e287c00b89d314862954507868d003a28b407c8eb300220a04326824b037a2fec39b4011808e1c344508875020200041e486d30106092c36d8011034616f40e2401d8d1a1a6c0a78629050a2a6c04e81bd03ae082c125836f0e6e012436880f08037000400b801300d6379405c875d072606ac09c82ec802f274c00989bb0006290c52a88e9031600041e489851a96226444f8b0f169a224400b89a113d204dc34786d714a20c7450784bd00aa36241fa801b143e23ac05f8cfa803700041bf806b04ea00a439b84ff0eba335c0af819d06d1005e0018a431376062c4c28d4b11322d34587854513a6004c00b8a1f0a8606f46f289851376287c057869b17720fd407740179bca004c036827500d6000c00080b90eba005c088806f02ad005e00980010da61d743098393011e107409a8c6e8027000c00c80170026292c4dd80031486062c0008a591342006c5078541000d006e0678149000d005e0018a43130a1514003401394aa292c34089bb0006062c4e98047031a226444b88a1154621d41878013002e00660458006802f292c1fa8a4304ea) (ReplayFast.packedGroup 3 0x11c00b8005134227a43478d8b06fe22645878b4d0dae29443148337143e022c00886990036028c00e864d013223bc066401d806200041bf875d0e4e06ac09d816a803700041e482c115a606f40e480bf00fa2ee2008c0030026005c00289e914aa26844e9818b008e26ec6c5889f0dae294419b808b143e228443a889715462e5c4488899169a2c3c000837f0d1e040452188e90792283c25e86db1b12004439b859517b6181402b801b07ea10040e88155037a02c4160401b8896139c24e80b1034500466c5889f11221a3c25e8d890db6225c5518899169a00c4000837f0eba1c9c14a8147035604ec36c816b0146)) (q (ReplayFast.packedGroup 2 0x2e1444c8b0f143e001452188e9130a00fc0058a2d01f204f40e980dd02de16fc619841f0026283c34c846d00e601d45ef40138d1e1c2444f8b97097a051414a4011800e00040028c8913d1003e00380250009001e0028003003201ac0658006800b001400789e8800b004c4dd800314862954474818b0002) (q (ReplayFast.packedGroup 1 0xe004800d001200140038003029e2fb46f2400394aa36d40018007000a002c00a89e88017001c00889a113a6003c001808b031629543478709112e) (ReplayFast.packedGroup 0 0xc000876904fe1b3c2a9824b1765)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2156351 : (runProg 6 (evenMask 217) (s2156351,get4 s2156351 0) p2156351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h21 h37 h49 h53 h54 h81 h97 h122 h123 h126 h181
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u55 := (R (R (R u53 (R (R (R Z2723 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u61 := (R (R (R u53 (R (R (R Z2725 u21 21) u37 37) u49 49) 53) u54 54) u181 181)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2156351 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z947 u81 81),Z4103,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1704,Z2459⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3782,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,(R u70 Z1938 70),Z2658⟩,⟨⟨Z527,(R Z3952 u29 29),Z527,Z527⟩,Z1378,(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2306,Z3328⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,⟨Z986,(R Z4123 u45 45),Z986,Z986⟩,Z1748,Z2484⟩,⟨⟨Z417,Z3863,Z417,Z417⟩,Z1212,(R u55 (R u7 Z1978 7) 55),Z2680⟩,⟨⟨Z569,Z3971,Z569,Z569⟩,Z1394,Z2224,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z758,(R Z4047 u63 63),Z758,Z758⟩,(R (R Z1558 u29 29) u63 63),(R u126 Z2358 126),Z3380⟩⟩,⟨⟨⟨Z189,Z3656,Z189,Z189⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),Z4144,(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R (R Z1055 u69 69) u81 81) u117 117)⟩,(R Z1798 u97 97),Z2573⟩,⟨⟨Z457,Z3910,Z457,Z457⟩,(R (R Z1293 u25 25) u58 58),Z2038,Z2696⟩,⟨⟨Z625,Z3991,Z625,Z625⟩,Z1416,Z2240,(R (R Z3261 u119 119) u125 125)⟩,⟨⟨Z849,Z4065,Z849,Z849⟩,Z1579,Z2389,Z3427⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3743,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,Z1837,Z2624⟩,⟨⟨Z490,Z3931,Z490,Z490⟩,(R Z1347 u59 59),Z2117,(R u55 (R u53 Z2819 53) 55)⟩,⟨⟨(R u70 Z673 70),Z4009,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2262,(R u126 Z3301 126)⟩,⟨⟨(R Z896 u81 81),(R Z4083 u29 29),(R Z896 u81 81),(R Z896 u81 81)⟩,Z1626,Z2424,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4107,Z954,Z954⟩,Z1715,Z2464⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3789,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1178,(R u70 Z1946 70),Z2662⟩,⟨⟨Z534,Z3957,Z534,Z534⟩,Z1382,(R (R Z2193 u41 41) u59 59),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R u71 Z727 71),Z4033,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u126 Z1517 126),Z2317,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3623,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z993,Z4128,Z993,Z993⟩,Z1757,(R u121 Z2516 121)⟩,⟨⟨Z431,Z3875,Z431,Z431⟩,(R u121 Z1246 121),(R u71 Z1997 71),Z2684⟩,⟨⟨Z577,(R Z3977 u63 63),Z577,Z577⟩,Z1404,Z2228,(R u126 Z3199 126)⟩,⟨⟨Z772,Z4051,Z772,Z772⟩,Z1564,(R u126 Z2363 126),Z3386⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3707,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z4150,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1812,Z2586⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,Z1307,Z2049,(R u126 Z2790 126)⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,Z2250,Z3282⟩,⟨⟨Z856,Z4069,Z856,Z856⟩,Z1587,Z2410,Z3437⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3756,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1127 7),Z1847,(R Z2644 u123 123)⟩,⟨⟨Z500,(R Z3937 u63 63),Z500,Z500⟩,Z1353,(R (R Z2140 u41 41) u58 58),Z2896⟩,⟨⟨(R u70 Z679 70),Z4015,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2266,(R u126 Z3305 126)⟩,⟨⟨Z903,(R (R Z4089 u29 29) u63 63),Z903,Z903⟩,Z1636,Z2432,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3578,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z970,Z4113,Z970,Z970⟩,Z1733,Z2469⟩,⟨⟨(R u65 Z396 65),Z3829,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,(R u70 Z1951 70),Z2666⟩,⟨⟨Z553,(R Z3961 u45 45),Z553,Z553⟩,Z1386,Z2201,(R Z3078 u58 58)⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,(R u126 Z1522 126),(R Z2327 u125 125),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3635,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,(R Z4133 u45 45),Z998,Z998⟩,Z1769,(R (R (R Z2562 u49 49) u54 54) u58 58)⟩,⟨⟨Z440,Z3898,Z440,Z440⟩,(R u121 Z1258 121),Z2011,Z2688⟩,⟨⟨Z581,Z3982,Z581,Z581⟩,Z1408,Z2232,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z786,Z4055,Z786,Z786⟩,Z1569,Z2368,Z3410⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3713,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1093 70),(R Z4157 u63 63),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1824,(R Z2592 u122 122)⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,(R Z1319 u122 122),Z2062,(R u126 Z2796 126)⟩,⟨⟨(R u6 Z651 6),Z3999,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1424,Z2254,(R u126 Z3292 126)⟩,⟨⟨Z866,Z4074,Z866,Z866⟩,Z1601,Z2414,Z3460⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3760,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1142 71),Z1851,Z2648⟩,⟨⟨Z507,Z3942,Z507,Z507⟩,(R Z1370 u123 123),Z2154,Z2903⟩,⟨⟨(R u7 Z694 7),Z4019,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2270,Z3317⟩,⟨⟨Z913,(R Z4093 u45 45),Z913,Z913⟩,(R u1 Z1644 1),Z2437,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3602,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z4117,Z977,Z977⟩,(R Z1743 u97 97),Z2477⟩,⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R u7 Z1967 7),Z2676⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,Z1390,(R Z2220 u123 123),Z3098⟩,⟨⟨Z749,Z4041,Z749,Z749⟩,Z1528,Z2342,Z3373⟩⟩,⟨⟨⟨Z163,Z3645,Z163,Z163⟩,⟨Z1002,(R (R Z4139 u45 45) u63 63),Z1002,Z1002⟩,Z1780,(R (R (R Z2566 u49 49) u54 54) u58 58)⟩,⟨⟨Z448,Z3904,Z448,Z448⟩,Z1286,Z2023,Z2692⟩,⟨⟨Z613,(R Z3987 u29 29),Z613,Z613⟩,Z1412,Z2236,Z3247⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,(R u126 Z2374 126),Z3420⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),Z1829,(R u55 Z2601 55)⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,Z1339,(R u121 Z2102 121),(R u55 (R u53 Z2809 53) 55)⟩,⟨⟨(R u70 Z664 70),Z4003,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2258,Z3296⟩,⟨⟨Z886,(R Z4079 u29 29),Z886,Z886⟩,Z1613,Z2419,Z3472⟩⟩,⟨⟨⟨Z315,Z3775,Z315,Z315⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2652⟩,⟨⟨Z521,Z3948,Z521,Z521⟩,(R Z1374 u123 123),(R Z2164 u122 122),(R Z2909 u119 119)⟩,⟨⟨(R u7 Z706 7),(R Z4023 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1508,Z2274,Z3321⟩,⟨⟨Z931,Z4098,Z931,Z931⟩,Z1696,Z2450,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z950 u81 81),(R Z4104 u45 45),(R Z950 u81 81),(R Z950 u81 81)⟩,Z1705,Z2460⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3783,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,(R u70 Z1940 70),Z2659⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,Z1379,Z2170,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2307,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3618,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z988,Z4124,Z988,Z988⟩,Z1749,Z2485⟩,⟨⟨Z421,Z3864,Z421,Z421⟩,Z1213,(R u71 Z1988 71),Z2681⟩,⟨⟨Z574,Z3972,Z574,Z574⟩,Z1395,Z2225,(R Z3103 u123 123)⟩,⟨⟨Z760,Z4048,Z760,Z760⟩,Z1561,Z2360,Z3382⟩⟩,⟨⟨⟨Z190,Z3658,Z190,Z190⟩,⟨Z1057,(R Z4146 u63 63),Z1057,Z1057⟩,Z1799,Z2577⟩,⟨⟨Z459,(R Z3911 u29 29),Z459,Z459⟩,(R (R Z1294 u25 25) u58 58),Z2042,Z2697⟩,⟨⟨(R Z627 u69 69),Z3992,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2241,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨⟨Z850,Z4066,Z850,Z850⟩,Z1581,(R (R Z2406 u45 45) u63 63),Z3432⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3746,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),Z1839,Z2630⟩,⟨⟨Z493,Z3932,Z493,Z493⟩,(R (R Z1348 u25 25) u59 59),Z2135,Z2859⟩,⟨⟨(R u70 Z674 70),Z4010,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2263,(R u126 Z3302 126)⟩,⟨⟨Z898,(R Z4084 u29 29),Z898,Z898⟩,Z1631,Z2425,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z957,Z4109,Z957,Z957⟩,Z1716,Z2465⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,Z1181,(R u70 Z1947 70),Z2663⟩,⟨⟨Z550,Z3958,Z550,Z550⟩,Z1383,(R (R Z2194 u41 41) u59 59),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u71 Z729 71),(R Z4034 u29 29),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,(R Z2323 u125 125),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3629,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z995,Z4129,Z995,Z995⟩,Z1760,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z433,Z3881,Z433,Z433⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2685⟩,⟨⟨Z578,(R Z3978 u63 63),Z578,Z578⟩,Z1405,Z2229,(R u126 Z3200 126)⟩,⟨⟨Z777,Z4052,Z777,Z777⟩,Z1565,(R u126 Z2365 126),Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3708,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1086 70),(R Z4152 u63 63),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1820,(R Z2588 u122 122)⟩,⟨⟨Z468,Z3916,Z468,Z468⟩,Z1312,Z2054,Z2792⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2251,Z3283⟩,⟨⟨Z858,Z4070,Z858,Z858⟩,Z1589,Z2411,Z3439⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3757,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u55 (R u7 Z1129 7) 55),Z1848,(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z501,(R Z3938 u63 63),Z501,Z501⟩,Z1354,(R (R Z2141 u41 41) u58 58),Z2899⟩,⟨⟨Z682,Z4016,Z682,Z682⟩,(R Z1479 u125 125),Z2267,(R u126 Z3306 126)⟩,⟨⟨Z905,Z4090,Z905,Z905⟩,Z1637,Z2433,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3579,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,(R Z4114 u45 45),Z973,Z973⟩,Z1736,Z2470⟩,⟨⟨(R u65 Z399 65),Z3830,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1191,Z1952,Z2667⟩,⟨⟨Z555,(R Z3962 u45 45),Z555,Z555⟩,Z1387,Z2214,Z3095⟩,⟨⟨Z743,Z4038,Z743,Z743⟩,(R u126 Z1523 126),(R Z2328 u125 125),Z3353⟩⟩,⟨⟨⟨Z141,Z3641,Z141,Z141⟩,⟨Z999,(R Z4134 u45 45),Z999,Z999⟩,Z1772,(R (R (R Z2563 u49 49) u54 54) u58 58)⟩,⟨⟨Z442,Z3900,Z442,Z442⟩,(R u121 Z1261 121),Z2016,Z2689⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z3983,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1409,Z2233,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z787,Z4056,Z787,Z787⟩,Z1570,(R u126 Z2369 126),Z3412⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3715,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1095 70),Z4162,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1825,(R Z2593 u122 122)⟩,⟨⟨Z474,(R Z3921 u45 45),Z474,Z474⟩,(R Z1320 u122 122),(R u121 Z2093 121),(R u126 Z2797 126)⟩,⟨⟨(R u6 Z653 6),Z4000,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1425,Z2255,(R u126 Z3293 126)⟩,⟨⟨Z868,(R Z4076 u63 63),Z868,Z868⟩,Z1609,Z2415,Z3469⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3761,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1144 71),Z1880,Z2649⟩,⟨⟨Z510,Z3944,Z510,Z510⟩,(R Z1371 u123 123),Z2156,(R Z2906 u119 119)⟩,⟨⟨(R u7 Z695 7),Z4020,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2271,Z3318⟩,⟨⟨Z916,Z4094,Z916,Z916⟩,(R (R (R Z1661 u37 37) u41 41) u49 49),Z2439,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3610,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z980,Z4119,Z980,Z980⟩,(R Z1744 u97 97),Z2480⟩,⟨⟨(R u65 Z408 65),Z3860,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1202,(R u55 (R u7 Z1968 7) 55),Z2677⟩,⟨⟨Z565,Z3966,Z565,Z565⟩,Z1391,(R Z2221 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z751,Z4042,Z751,Z751⟩,Z1534,(R (R Z2353 u45 45) u62 62),Z3375⟩⟩,⟨⟨⟨Z164,Z3647,Z164,Z164⟩,⟨Z1003,Z4140,Z1003,Z1003⟩,Z1789,Z2568⟩,⟨⟨Z450,Z3905,Z450,Z450⟩,(R Z1290 u25 25),Z2025,Z2693⟩,⟨⟨Z616,(R Z3988 u29 29),Z616,Z616⟩,Z1413,Z2237,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨⟨(R (R (R Z814 u21 21) u25 25) u49 49),(R Z4062 u63 63),(R (R (R Z814 u21 21) u25 25) u49 49),(R (R (R Z814 u21 21) u25 25) u49 49)⟩,Z1575,Z2377,Z3422⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3721,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1830,(R u55 Z2613 55)⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2106 121),(R u55 (R u53 Z2810 53) 55)⟩,⟨⟨(R u70 Z667 70),Z4004,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2259,Z3297⟩,⟨⟨Z889,(R Z4080 u29 29),Z889,Z889⟩,Z1617,Z2420,Z3477⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3776,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1158 u119 119),(R u6 Z1920 6),Z2655⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,Z1375,(R Z2166 u122 122),(R Z2910 u119 119)⟩,⟨⟨Z709,Z4024,Z709,Z709⟩,Z1509,Z2275,Z3322⟩,⟨⟨Z933,Z4099,Z933,Z933⟩,Z1698,Z2456,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3569,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4105,Z951,Z951⟩,Z1707,Z2461⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3784,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,(R u70 Z1941 70),Z2660⟩,⟨⟨Z530,Z3955,Z530,Z530⟩,Z1380,Z2188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4031 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u126 Z1514 126),Z2309,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4125,Z990,Z990⟩,Z1751,Z2486⟩,⟨⟨Z424,Z3866,Z424,Z424⟩,Z1214,(R u71 Z1991 71),Z2682⟩,⟨⟨Z575,Z3973,Z575,Z575⟩,Z1402,Z2226,(R Z3104 u122 122)⟩,⟨⟨Z761,(R Z4049 u29 29),Z761,Z761⟩,Z1562,(R u126 Z2361 126),Z3384⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3690,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1800,Z2579⟩,⟨⟨Z460,(R Z3912 u29 29),Z460,Z460⟩,Z1296,Z2043,Z2698⟩,⟨⟨(R Z628 u69 69),Z3993,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1418,Z2242,Z3264⟩,⟨⟨Z852,Z4067,Z852,Z852⟩,Z1584,(R (R Z2408 u45 45) u63 63),Z3433⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3749,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1841,(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z495,Z3933,Z495,Z495⟩,Z1349,(R (R Z2138 u41 41) u58 58),(R u55 Z2869 55)⟩,⟨⟨(R u70 Z676 70),(R Z4013 u63 63),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),Z2264,(R u126 Z3303 126)⟩,⟨⟨Z900,(R Z4086 u29 29),Z900,Z900⟩,Z1634,Z2427,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3575,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z958,Z4110,Z958,Z958⟩,Z1730,Z2467⟩,⟨⟨(R u1 Z370 1),Z3827,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1184,(R u70 Z1949 70),Z2664⟩,⟨⟨Z551,Z3959,Z551,Z551⟩,Z1384,(R Z2195 u59 59),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨(R u71 Z730 71),Z4035,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,(R Z2325 u125 125),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3632,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z996,(R Z4131 u63 63),Z996,Z996⟩,Z1763,Z2541⟩,⟨⟨Z434,Z3896,Z434,Z434⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2686⟩,⟨⟨Z579,Z3980,Z579,Z579⟩,Z1406,Z2230,(R u126 Z3204 126)⟩,⟨⟨Z778,Z4053,Z778,Z778⟩,Z1566,Z2366,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3710,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1089 70),Z4154,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1821,(R Z2589 u122 122)⟩,⟨⟨Z469,Z3917,Z469,Z469⟩,(R Z1317 u122 122),Z2059,(R u126 Z2793 126)⟩,⟨⟨(R u6 Z648 6),(R Z3997 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1422,Z2252,Z3284⟩,⟨⟨Z860,Z4071,Z860,Z860⟩,Z1590,Z2412,Z3443⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3758,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u55 (R u7 Z1130 7) 55),Z1849,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z503,Z3940,Z503,Z503⟩,Z1359,Z2147,Z2900⟩,⟨⟨Z686,Z4017,Z686,Z686⟩,(R Z1480 u125 125),Z2268,Z3309⟩,⟨⟨Z907,Z4091,Z907,Z907⟩,Z1638,Z2434,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3598,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z975,Z4115,Z975,Z975⟩,(R Z1741 u97 97),Z2471⟩,⟨⟨(R u65 Z402 65),Z3854,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1194,Z1958,Z2674⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,Z1388,(R Z2217 u123 123),Z3096⟩,⟨⟨Z745,(R Z4039 u45 45),Z745,Z745⟩,(R u126 Z1525 126),Z2329,Z3355⟩⟩,⟨⟨⟨Z161,Z3642,Z161,Z161⟩,⟨Z1000,(R Z4136 u45 45),Z1000,Z1000⟩,Z1777,(R (R Z2564 u49 49) u54 54)⟩,⟨⟨Z443,Z3901,Z443,Z443⟩,(R Z1263 u81 81),Z2019,Z2690⟩,⟨⟨Z607,Z3984,Z607,Z607⟩,Z1410,Z2234,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z789,Z4057,Z789,Z789⟩,Z1571,(R u126 Z2371 126),Z3413⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3716,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1097 70),(R Z4164 u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1827,Z2594⟩,⟨⟨Z477,(R Z3922 u45 45),Z477,Z477⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R Z2802 u117 117)⟩,⟨⟨Z656,Z4001,Z656,Z656⟩,Z1426,Z2256,(R u126 Z3294 126)⟩,⟨⟨Z882,(R Z4077 u29 29),Z882,Z882⟩,Z1610,Z2416,Z3470⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3762,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2650⟩,⟨⟨Z516,Z3946,Z516,Z516⟩,(R Z1372 u123 123),Z2158,(R Z2907 u119 119)⟩,⟨⟨(R u7 Z703 7),Z4021,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1505 u29 29) u62 62),Z2272,Z3319⟩,⟨⟨Z921,Z4095,Z921,Z921⟩,Z1693,Z2443,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z984,Z4120,Z984,Z984⟩,Z1745,Z2482⟩,⟨⟨(R u65 Z411 65),Z3861,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1207,(R u7 Z1976 7),Z2678⟩,⟨⟨Z567,Z3967,Z567,Z567⟩,Z1392,(R Z2222 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z752,Z4044,Z752,Z752⟩,Z1539,(R (R Z2354 u45 45) u62 62),Z3376⟩⟩,⟨⟨⟨Z187,Z3651,Z187,Z187⟩,⟨Z1032,Z4141,Z1032,Z1032⟩,(R Z1794 u97 97),Z2570⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,(R (R Z1291 u25 25) u58 58),Z2028,Z2694⟩,⟨⟨Z618,Z3989,Z618,Z618⟩,Z1414,Z2238,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨⟨Z845,(R Z4063 u29 29),Z845,Z845⟩,Z1576,Z2382,Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3722,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),Z1832,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2109 121),(R u55 Z2813 55)⟩,⟨⟨(R u70 Z668 70),Z4007,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1460,Z2260,Z3298⟩,⟨⟨(R Z892 u81 81),(R (R Z4081 u29 29) u45 45),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1618,Z2421,Z3479⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3778,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,(R u6 Z1923 6),Z2656⟩,⟨⟨Z525,Z3950,Z525,Z525⟩,Z1376,(R Z2167 u122 122),Z2911⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2303,Z3324⟩,⟨⟨Z942,(R Z4101 u63 63),Z942,Z942⟩,Z1699,Z2457,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4106,Z952,Z952⟩,Z1710,Z2462⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3786,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1176,(R u70 Z1944 70),Z2661⟩,⟨⟨Z532,Z3956,Z532,Z532⟩,Z1381,(R (R Z2191 u41 41) u59 59),Z3052⟩,⟨⟨(R u71 Z726 71),Z4032,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u126 Z1516 126),Z2311,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4126,Z992,Z992⟩,Z1754,Z2487⟩,⟨⟨Z425,Z3868,Z425,Z425⟩,Z1215,(R u71 Z1993 71),Z2683⟩,⟨⟨Z576,Z3974,Z576,Z576⟩,Z1403,Z2227,(R u126 Z3198 126)⟩,⟨⟨Z768,Z4050,Z768,Z768⟩,Z1563,Z2362,Z3385⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3696,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1071 6),Z4149,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1803,Z2583⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,Z1301,Z2048,Z2699⟩,⟨⟨Z633,Z3994,Z633,Z633⟩,Z1419,Z2243,Z3281⟩,⟨⟨Z854,(R Z4068 u45 45),Z854,Z854⟩,Z1585,Z2409,Z3434⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3754,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u55 (R u7 Z1120 7) 55),Z1846,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z496,Z3934,Z496,Z496⟩,Z1350,(R Z2139 u41 41),(R Z2885 u54 54)⟩,⟨⟨(R u70 Z677 70),(R Z4014 u63 63),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),Z2265,(R u126 Z3304 126)⟩,⟨⟨Z902,(R Z4087 u29 29),Z902,Z902⟩,Z1635,Z2430,Z3498⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z963,(R Z4112 u63 63),Z963,Z963⟩,Z1731,Z2468⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3828,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1186,(R u70 Z1950 70),Z2665⟩,⟨⟨Z552,Z3960,Z552,Z552⟩,Z1385,(R (R Z2196 u41 41) u59 59),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u71 Z732 71),Z4036,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u126 Z1520 126),(R Z2326 u125 125),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3633,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z997,(R Z4132 u45 45),Z997,Z997⟩,Z1768,Z2557⟩,⟨⟨Z437,Z3897,Z437,Z437⟩,(R u121 Z1255 121),(R Z2005 u119 119),Z2687⟩,⟨⟨Z580,Z3981,Z580,Z580⟩,Z1407,Z2231,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z784,(R Z4054 u45 45),Z784,Z784⟩,Z1567,(R u126 Z2367 126),Z3408⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3712,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1091 70),Z4155,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1823,(R Z2591 u122 122)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,(R Z1318 u122 122),Z2061,(R u126 Z2794 126)⟩,⟨⟨(R u6 Z650 6),(R Z3998 u45 45),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1423,Z2253,(R u126 Z3291 126)⟩,⟨⟨Z863,Z4073,Z863,Z863⟩,Z1595,Z2413,Z3456⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3759,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1139 71),Z1850,Z2647⟩,⟨⟨Z504,Z3941,Z504,Z504⟩,Z1365,Z2148,Z2902⟩,⟨⟨(R u7 Z691 7),(R Z4018 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2269,Z3315⟩,⟨⟨Z909,Z4092,Z909,Z909⟩,Z1639,Z2435,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3599,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z4116,Z976,Z976⟩,(R Z1742 u97 97),Z2474⟩,⟨⟨(R u65 Z403 65),Z3858,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1196,(R u7 Z1965 7),Z2675⟩,⟨⟨Z557,Z3964,Z557,Z557⟩,Z1389,(R Z2219 u123 123),Z3097⟩,⟨⟨Z746,Z4040,Z746,Z746⟩,(R u126 Z1526 126),Z2340,Z3372⟩⟩,⟨⟨⟨Z162,Z3644,Z162,Z162⟩,⟨Z1001,(R Z4137 u45 45),Z1001,Z1001⟩,Z1778,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z446,Z3902,Z446,Z446⟩,Z1269,Z2022,Z2691⟩,⟨⟨Z610,Z3986,Z610,Z610⟩,Z1411,Z2235,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z790,Z4059,Z790,Z790⟩,Z1572,(R u126 Z2372 126),Z3415⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3718,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1099 70),(R Z4166 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,(R u55 Z2600 55)⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,Z1322,(R u121 Z2100 121),(R u55 (R u53 Z2807 53) 55)⟩,⟨⟨(R u70 Z661 70),Z4002,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1427,Z2257,Z3295⟩,⟨⟨Z884,(R Z4078 u29 29),Z884,Z884⟩,Z1612,Z2418,Z3471⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3763,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),Z1905,Z2651⟩,⟨⟨Z519,Z3947,Z519,Z519⟩,(R Z1373 u123 123),Z2161,(R Z2908 u119 119)⟩,⟨⟨(R u7 Z704 7),Z4022,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1506 u29 29) u62 62),Z2273,Z3320⟩,⟨⟨Z929,Z4096,Z929,Z929⟩,Z1695,Z2444,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3615,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z985,(R Z4122 u63 63),Z985,Z985⟩,Z1746,Z2483⟩,⟨⟨(R u65 Z412 65),Z3862,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1210,(R u55 (R u7 Z1977 7) 55),Z2679⟩,⟨⟨Z568,Z3968,Z568,Z568⟩,Z1393,Z2223,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z755,Z4045,Z755,Z755⟩,Z1540,Z2356,Z3378⟩⟩,⟨⟨⟨Z188,Z3653,Z188,Z188⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z4143,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,(R Z1795 u97 97),Z2571⟩,⟨⟨Z454,Z3908,Z454,Z454⟩,(R (R Z1292 u25 25) u58 58),Z2034,Z2695⟩,⟨⟨Z622,Z3990,Z622,Z622⟩,Z1415,Z2239,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z847,Z4064,Z847,Z847⟩,Z1578,Z2387,Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3724,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,Z1836,Z2623⟩,⟨⟨Z487,Z3928,Z487,Z487⟩,(R (R Z1346 u25 25) u59 59),(R Z2112 u97 97),(R u55 (R u53 Z2818 53) 55)⟩,⟨⟨(R u70 Z670 70),Z4008,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2261,Z3299⟩,⟨⟨(R Z894 u81 81),(R Z4082 u29 29),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1620,Z2422,Z3486⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3780,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1168,(R u70 Z1935 70),Z2657⟩,⟨⟨Z526,(R Z3951 u29 29),Z526,Z526⟩,Z1377,(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u126 Z1511 126),Z2304,Z3327⟩,⟨⟨(R Z945 u81 81),Z4102,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1701,Z2458,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2156351 ok2156351)
