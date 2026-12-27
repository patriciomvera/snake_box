import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1835083 : Store4 := (node (node (node (node (node (lf 548883) (lf 12416639129) (lf 15101321375) (lf 3440993)) (node (lf 1253401) (lf 6644359235) (lf 1630363545496207434) (lf 117659824472116)) (node (lf 93469629776035) (lf 14832771277) (lf 1711438234930479196) (lf 93469629776035)) (node (lf 35737416622121) (lf 122060287959190) (lf 3490073) (lf 35737416622121))) (node (node (lf 1433759) (lf 4094074909) (lf 123710025113761) (lf 3408241)) (node (lf 1286173) (lf 1630279) (lf 16175194343) (lf 123158187999296)) (node (lf 100617059377319) (lf 16040714439) (lf 2105473) (lf 100617059377319)) (node (lf 3557187619) (lf 119311441764553) (lf 3359031) (lf 3557187619))) (node (node (lf 29139004497941) (lf 4362592287) (lf 108203214782563847118798886) (lf 3391869)) (node (lf 2214846487) (lf 963883583378350274) (lf 9445818464107210014928) (lf 1753174)) (node (lf 128104447402149) (lf 1080987069898670284) (lf 3195139) (lf 128104447402149)) (node (lf 1499191) (lf 6376104011) (lf 3522881) (lf 1499191))) (node (node (lf 47832447000599) (lf 96718788228421268019740704) (lf 57731273269289) (lf 126454038577176)) (node (lf 35736342732825) (lf 8560262138234951729288) (lf 958517) (lf 35736342732825)) (node (lf 7315365933) (lf 120960776315028) (lf 3162383) (lf 7315365933)) (node (lf 31339772813353) (lf 6510321693) (lf 3391829) (lf 31339772813353)))) (node (node (node (lf 1597603) (lf 12416622745) (lf 1843297) (lf 3539297)) (node (lf 84628054252200188107210760) (lf 1613893) (lf 7584194637) (lf 131953475846196)) (node (lf 1315075283132653602) (lf 1695823) (lf 1711431637323710524) (lf 1315075283132653602)) (node (lf 62126769446957) (lf 1777753) (lf 3375401) (lf 62126769446957))) (node (node (lf 1543675923) (lf 35738221977645) (lf 9445746397716005191840) (lf 3506545)) (node (lf 4093911069) (lf 56630687948871) (lf 16175194287) (lf 116561655005256)) (node (lf 127005338427555) (lf 53331750412361) (lf 70926084087873) (lf 127005338427555)) (node (lf 3691405331) (lf 15101272279) (lf 3506487) (lf 3691405331))) (node (node (lf 10182836931263069331474) (lf 106115691372719) (lf 131407277777095) (lf 3506557)) (node (lf 6375596059) (lf 44535120453701) (lf 9445818464106941382832) (lf 126458870415456)) (node (lf 128104447385737) (lf 5704933395) (lf 3350935) (lf 128104447385737)) (node (lf 93696104703966975552176150) (lf 1558296054108602394) (lf 3342661) (lf 93696104703966975552176150))) (node (node (lf 10256777044239291965458) (lf 106115691389089) (lf 132506789404841) (lf 105564391079976)) (node (lf 10625612834976808796184) (lf 630859) (lf 7986667575) (lf 10625612834976808796184)) (node (lf 12684992677) (lf 1761367) (lf 3326223) (lf 12684992677)) (node (lf 31339772715033) (lf 123160135106716) (lf 3539285) (lf 31339772715033)))) (node (node (node (lf 13423018121) (lf 7084382990303170461848) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 119307280507029) (lf 46734412161093) (lf 7584194605) (lf 117659958689846)) (node (lf 98967590576290) (lf 5302214727) (lf 2105535) (lf 98967590576290)) (node (lf 132504104607919) (lf 53332287348809) (lf 3506473) (lf 132504104607919))) (node (node (lf 82814444134824463330082835) (lf 4362575901) (lf 843875) (lf 3473779)) (node (lf 10805813397) (lf 127007083520195) (lf 1974385) (lf 126457259802696)) (node (lf 1035923583082487970) (lf 12396716473473078771788) (lf 17248952545) (lf 1035923583082487970)) (node (lf 33538661834773) (lf 15101272277) (lf 3440955) (lf 33538661834773))) (node (node (lf 117110136316053) (lf 12953575583) (lf 130857454854342) (lf 98966247473176)) (node (lf 12819112095) (lf 128106595147973) (lf 958547) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 679955) (lf 3514795) (lf 8560118009301034123400)) (node (lf 105015642742935) (lf 6510321693) (lf 3375433) (lf 105015642742935))) (node (node (lf 118208171548823) (lf 141300197728417) (lf 16175145161) (lf 123156577386536)) (node (lf 864779649745649816) (lf 5167996997) (lf 17181769912) (lf 864779649745649816)) (node (lf 11879702695) (lf 103367511432038939215151126) (lf 3227925) (lf 11879702695)) (node (lf 35737953443865) (lf 6510338127) (lf 3473751) (lf 35737953443865)))) (node (node (node (lf 1679517) (lf 4362575925) (lf 123710025212065) (lf 3391851)) (node (lf 7969822190145161560200) (lf 112163609419970) (lf 7584210991) (lf 131953610063926)) (node (lf 56628540153895) (lf 14027448523) (lf 1958111) (lf 56628540153895)) (node (lf 1080961229026328744) (lf 53332287332377) (lf 3375413) (lf 1080961229026328744))) (node (node (lf 1220629) (lf 105565801250972) (lf 811043) (lf 3449251)) (node (lf 14832345237) (lf 118211393151171) (lf 111225898279994892218925104) (lf 1736788)) (node (lf 89464347826474012186542088) (lf 132506252353741) (lf 17248821441) (lf 89464347826474012186542088)) (node (lf 93091568025196665124454420) (lf 15101272265) (lf 3408193) (lf 93091568025196665124454420))) (node (node (lf 954862087519248530) (lf 1581121) (lf 130857387475110) (lf 116558433779736)) (node (lf 14966841503) (lf 128106595147913) (lf 811059) (lf 14966841503)) (node (lf 385067) (lf 102762974726246480931749908) (lf 3195149) (lf 385067)) (node (lf 855785096552431766) (lf 761933) (lf 3490121) (lf 855785096552431766))) (node (node (lf 118209782210711) (lf 9445602263833815416992) (lf 7449976907) (lf 100067638165556)) (node (lf 2885984291) (lf 100344827939109294114947140) (lf 140753059381432) (lf 2885984291)) (node (lf 16040452263) (lf 122610110881943) (lf 3277079) (lf 16040452263)) (node (lf 12416639157) (lf 123710025162959) (lf 3391835) (lf 12416639157))))) (node (node (node (node (lf 141841429446674) (lf 12953526453) (lf 14967038159) (lf 3473761)) (node (lf 18143619768341) (lf 13356277955) (lf 1630363545496207402) (lf 123157382692916)) (node (lf 1351717) (lf 15906513101) (lf 1711438234930479164) (lf 1351717)) (node (lf 62125695688745) (lf 118761685827734) (lf 3522841) (lf 62125695688745))) (node (node (lf 1695903) (lf 499765) (lf 141302345474209) (lf 3441009)) (node (lf 2214830107) (lf 56629748359235) (lf 132507192058063) (lf 1572928)) (node (lf 127005338443943) (lf 16040845519) (lf 8657969249) (lf 127005338443943)) (node (lf 3557187603) (lf 14564384981) (lf 3408183) (lf 3557187603))) (node (node (lf 46731190542357) (lf 35738356211743) (lf 108203214755541699262988326) (lf 3416479)) (node (lf 4228128799) (lf 1035941177416278210) (lf 9445818464107210014896) (lf 126458199326806)) (node (lf 101716705222823) (lf 5839167571) (lf 3219847) (lf 101716705222823)) (node (lf 93694038668630720082395158) (lf 6241804363) (lf 3547567) (lf 93694038668630720082395158))) (node (node (lf 47832446984211) (lf 96718788228420168508112928) (lf 62129453998121) (lf 131951596797976)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 7852433461) (lf 53328528777241)) (node (lf 12684992683) (lf 118761551593620) (lf 3211535) (lf 12684992683)) (node (lf 31339772813337) (lf 6241820749) (lf 3424597) (lf 31339772813337)))) (node (node (node (lf 13020446866) (lf 12953526441) (lf 53332690018337) (lf 3359079)) (node (lf 84628054252200188107194376) (lf 42336097181763) (lf 893005) (lf 105565330604086)) (node (lf 99517145063587) (lf 5436465227) (lf 14020102020550485573692) (lf 99517145063587)) (node (lf 62126769446953) (lf 53332287348821) (lf 3408169) (lf 62126769446953))) (node (node (lf 1812111379) (lf 35738221977629) (lf 9445746397716005126304) (lf 3359091)) (node (lf 4093878293) (lf 12027736546106405347394) (lf 16040911055) (lf 117661166649416)) (node (lf 127005875298467) (lf 62128917192783) (lf 2105585) (lf 127005875298467)) (node (lf 417827) (lf 14564384969) (lf 3522871) (lf 417827))) (node (node (lf 10182981046451145187346) (lf 106115691372703) (lf 131407277777063) (lf 3539325)) (node (lf 6375596055) (lf 99135754527523827993837576) (lf 9445818463007429755056) (lf 131956428636256)) (node (lf 101716705222793) (lf 712787) (lf 3416479) (lf 101716705222793)) (node (lf 93696104730989123407757334) (lf 1810525) (lf 3162439) (lf 93696104730989123407757334))) (node (node (lf 100615582834835) (lf 141300197744825) (lf 15638257865) (lf 109962437656616)) (node (lf 106113677910173) (lf 647243) (lf 17248886969) (lf 106113677910173)) (node (lf 15906218149) (lf 52232641372183) (lf 3490067) (lf 15906218149)) (node (lf 35737953542185) (lf 123160135041180) (lf 3359063) (lf 35737953542185)))) (node (node (node (lf 13423149193) (lf 1414164371881738282) (lf 106390194929471084095537184) (lf 3506535)) (node (lf 119307280507017) (lf 1459208065542299714) (lf 1957999) (lf 123157516910646)) (node (lf 1368103) (lf 7449731147) (lf 17248936159) (lf 1368103)) (node (lf 132504104607917) (lf 53332287348761) (lf 3522857) (lf 132504104607917))) (node (node (lf 10134659219) (lf 4094074909) (lf 6913024067) (lf 3506547)) (node (lf 12684894365) (lf 118211393167559) (lf 111225898279995991999184976) (lf 131954818023496)) (node (lf 1384489) (lf 123709085573325) (lf 17248952513) (lf 1384489)) (node (lf 93091568025198314593337380) (lf 14564368585) (lf 3522875) (lf 93091568025198314593337380))) (node (node (lf 117110136348821) (lf 12819292335) (lf 130857454854310) (lf 100065759117336)) (node (lf 14966595743) (lf 110514274869385) (lf 958515) (lf 14966595743)) (node (lf 8560118009301034107016) (lf 1744981) (lf 3547567) (lf 8560118009301034107016)) (node (lf 104465954168998) (lf 6241820749) (lf 3408201) (lf 104465954168998))) (node (node (lf 118209782161559) (lf 9445602264933595545776) (lf 16175145129) (lf 1376296)) (node (lf 1008894837821505688) (lf 5436448837) (lf 17181638840) (lf 1008894837821505688)) (node (lf 12819243183) (lf 103367511405016791359471638) (lf 3277077) (lf 12819243183)) (node (lf 106115288719541) (lf 6510338079) (lf 3490135) (lf 106115288719541)))) (node (node (node (lf 1679533) (lf 4362575917) (lf 123710025179345) (lf 3457387)) (node (lf 237595) (lf 116561655931074) (lf 62129856897103) (lf 109964048269376)) (node (lf 56628540137507) (lf 14027448519) (lf 1958079) (lf 56628540137507)) (node (lf 1080969475564880044) (lf 48933972287513) (lf 3391797) (lf 1080969475564880044))) (node (node (lf 29138736029715) (lf 1564735) (lf 1892455) (lf 3187075)) (node (lf 14832607389) (lf 127007486173379) (lf 132507192074449) (lf 126458065109076)) (node (lf 89464347826477860678582280) (lf 132506252353737) (lf 141303419248833) (lf 89464347826477860678582280)) (node (lf 103366442524836) (lf 15101272217) (lf 3440961) (lf 103366442524836))) (node (node (lf 1237015) (lf 35738356162593) (lf 1908841) (lf 117657945423896)) (node (lf 1318945) (lf 128106595131529) (lf 679987) (lf 1318945)) (node (lf 352291) (lf 121510599237781) (lf 3244301) (lf 352291)) (node (lf 104465886920854) (lf 6510321749) (lf 3457357) (lf 104465886920854))) (node (node (lf 819742003801809042) (lf 4765294659) (lf 7315677259) (lf 105565196386356)) (node (lf 3422871587) (lf 14027432139) (lf 8658002029) (lf 3422871587)) (node (lf 16040583343) (lf 119311441649815) (lf 3375385) (lf 16040583343)) (node (lf 106115288719529) (lf 15101321431) (lf 3440987) (lf 106115288719529))))) (node (node (node (node (lf 1335443) (lf 101716973658265) (lf 14967038111) (lf 3490145)) (node (lf 13745439023113) (lf 13624713411) (lf 1941613) (lf 1474612)) (node (lf 29139809902627) (lf 14832738501) (lf 1711438234930348092) (lf 29139809902627)) (node (lf 62126769446959) (lf 999917878962077846) (lf 3178785) (lf 62126769446959))) (node (node (lf 1695919) (lf 499757) (lf 123709622460577) (lf 3457393)) (node (lf 1946378261) (lf 56630151028807) (lf 132507192058031) (lf 126456722931776)) (node (lf 127005875314855) (lf 8781650092566125297862) (lf 8657969217) (lf 127005875314855)) (node (lf 450611) (lf 119311441764505) (lf 3424567) (lf 450611))) (node (node (lf 46732801155093) (lf 4228309039) (lf 108203214782563847118569510) (lf 3441021)) (node (lf 6375612447) (lf 1035945575865442498) (lf 8892402629997261095088) (lf 131955757547606)) (node (lf 128104984289447) (lf 696403) (lf 3227907) (lf 128104984289447)) (node (lf 93696104730989123407855654) (lf 1558297154291384394) (lf 3178821) (lf 93696104730989123407855654))) (node (node (lf 10256632915856673923090) (lf 106115691421857) (lf 16175145191) (lf 98967321215016)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 7986798679) (lf 53330676293661)) (node (lf 11879686309) (lf 120960574849172) (lf 3244303) (lf 11879686309)) (node (lf 35737953558569) (lf 123709890928845) (lf 3473749) (lf 35737953558569)))) (node (node (node (lf 40134926082057) (lf 12953526425) (lf 70925010329681) (lf 3408231)) (node (lf 88520954929301) (lf 46734143692867) (lf 892973) (lf 109963377180726)) (node (lf 99517413499043) (lf 5436465223) (lf 2105583) (lf 99517413499043)) (node (lf 11216124835161333678124) (lf 48934106603593) (lf 3424553) (lf 11216124835161333678124))) (node (node (lf 3422724115) (lf 4362575925) (lf 9445746397715736690848) (lf 3391859)) (node (lf 10537361557) (lf 12027736550504854511682) (lf 16040911023) (lf 123158724870216)) (node (lf 127005875364007) (lf 62128917192781) (lf 2105569) (lf 127005875364007)) (node (lf 417811) (lf 119311441666201) (lf 3359035) (lf 417811))) (node (node (lf 117110136283283) (lf 12953575607) (lf 128108608413863) (lf 3383707)) (node (lf 6375858207) (lf 99135754527527676485877768) (lf 974965) (lf 1884262)) (node (lf 8560081976655523119240) (lf 5839151171) (lf 3449251) (lf 8560081976655523119240)) (node (lf 105015777091751) (lf 6510321749) (lf 3227975) (lf 105015777091751))) (node (node (lf 118207768879251) (lf 141300197744817) (lf 15638257833) (lf 116559507521576)) (node (lf 123708011454623) (lf 614467) (lf 15638143161) (lf 123708011454623)) (node (lf 7449485359) (lf 103367511432038939215151174) (lf 3178773) (lf 7449485359)) (node (lf 35737953542169) (lf 1826911) (lf 3408215) (lf 35737953542169)))) (node (node (node (lf 147339658756124) (lf 1414164371881738266) (lf 106390194929471083827036192) (lf 3539303)) (node (lf 7969822186296669536392) (lf 117111478853827) (lf 7584211047) (lf 1490998)) (node (lf 56627600613411) (lf 7449731143) (lf 17248936127) (lf 56627600613411)) (node (lf 132504104607913) (lf 48934106505241) (lf 3457327) (lf 132504104607913))) (node (node (lf 10403094675) (lf 106115557138605) (lf 6913024035) (lf 3539315)) (node (lf 14832378013) (lf 127007486189767) (lf 111225898279995991999184944) (lf 117661971955796)) (node (lf 26940786663461) (lf 132505178595529) (lf 17248952545) (lf 26940786663461)) (node (lf 93091568025198314593337364) (lf 119311307448473) (lf 3350935) (lf 93091568025198314593337364))) (node (node (lf 810733705035423890) (lf 12819292319) (lf 127558852591782) (lf 105563317338136)) (node (lf 12819095703) (lf 119311039013063) (lf 974899) (lf 12819095703)) (node (lf 3154485291) (lf 102762974726248130400632900) (lf 3383707) (lf 3154485291)) (node (lf 104465954168982) (lf 761941) (lf 3424585) (lf 104465954168982))) (node (node (lf 100615985488019) (lf 9445602264933595545760) (lf 15638012073) (lf 126455112319016)) (node (lf 1008911880453079196) (lf 6241755205) (lf 15571026104) (lf 1008911880453079196)) (node (lf 16040468655) (lf 103367511432038939215052822) (lf 3211543) (lf 16040468655)) (node (lf 101717107974313) (lf 6376054863) (lf 3539287) (lf 101717107974313)))) (node (node (node (lf 13691617436) (lf 532541) (lf 123710025179297) (lf 3285391)) (node (lf 253979) (lf 116561924366530) (lf 62129856897071) (lf 116561118134336)) (node (lf 56628540203047) (lf 14966989007) (lf 1827007) (lf 56628540203047)) (node (lf 3691421747) (lf 53332287234073) (lf 3424565) (lf 3691421747))) (node (node (lf 46730922074131) (lf 4362592311) (lf 61029808136231) (lf 3219847)) (node (lf 1302559) (lf 127008023044291) (lf 132507192074417) (lf 131955623329876)) (node (lf 89464347826477860678565896) (lf 1008921229322191048) (lf 3162371) (lf 89464347826477860678565896)) (node (lf 103366442524820) (lf 14564270233) (lf 3473729) (lf 103366442524820))) (node (node (lf 47830433718291) (lf 96718788228421268288241712) (lf 62129454243913) (lf 123155503644696)) (node (lf 53328528793625) (lf 8560262142083443769540) (lf 13651122103079349665842) (lf 53328528793625)) (node (lf 3020251173) (lf 119311307415701) (lf 3260685) (lf 3020251173)) (node (lf 1515577) (lf 53332555767837) (lf 3342673) (lf 1515577))) (node (node (lf 963857191877664914) (lf 5033730115) (lf 7449894987) (lf 109963242962996)) (node (lf 3422904355) (lf 13758980293) (lf 8657936477) (lf 3422904355)) (node (lf 1450033) (lf 122609976533143) (lf 3408153) (lf 1450033)) (node (lf 12953526455) (lf 123710025162911) (lf 3375457) (lf 12953526455))))) (node (node (node (node (lf 1597587) (lf 12416622761) (lf 1008928926440472734) (lf 3514795)) (node (lf 84628054252196339615170568) (lf 111063963566275) (lf 925805) (lf 126455917625396)) (node (lf 29140078370853) (lf 8707854109071898132676) (lf 1711438234393477180) (lf 29140078370853)) (node (lf 62125695672361) (lf 122060220711062) (lf 3227941) (lf 62125695672361))) (node (node (lf 13825851550) (lf 499741) (lf 9445746397716005191888) (lf 3482023)) (node (lf 2214830101) (lf 56630687899719) (lf 16175194319) (lf 131954281152576)) (node (lf 100617059360931) (lf 1712209) (lf 8657838145) (lf 100617059360931)) (node (lf 3691405347) (lf 123709622509769) (lf 3473719) (lf 3691405347))) (node (node (lf 46732801187861) (lf 4228309023) (lf 108203214782563297027211302) (lf 3473789)) (node (lf 4228112411) (lf 1646665) (lf 9445818464107209818288) (lf 1835104)) (node (lf 128105521160359) (lf 5704933443) (lf 3326211) (lf 128105521160359)) (node (lf 93696104730989123407855638) (lf 1558297154291384346) (lf 3227973) (lf 93696104730989123407855638))) (node (node (lf 10256777031044749778962) (lf 141300197744829) (lf 132506789404873) (lf 100066832859176)) (node (lf 53330676293657) (lf 1663051) (lf 7986798647) (lf 53330676293657)) (node (lf 15906250925) (lf 990910679573102740) (lf 3260687) (lf 15906250925)) (node (lf 35737953558553) (lf 123160135106764) (lf 3490133) (lf 35737953558553)))) (node (node (node (lf 11275534473) (lf 12416524441) (lf 70925010329633) (lf 3424615)) (node (lf 101715094462613) (lf 46734412128323) (lf 7584194637) (lf 116560447045686)) (node (lf 94569275629730) (lf 6376005711) (lf 2105567) (lf 94569275629730)) (node (lf 132503030849705) (lf 48934106603545) (lf 3457321) (lf 132503030849705))) (node (node (lf 3422773267) (lf 4362575917) (lf 9445746396616225063072) (lf 3424627)) (node (lf 12684861595) (lf 118210990497987) (lf 1080995317645164718) (lf 1638472)) (node (lf 819750800968704162) (lf 62128917192777) (lf 2105537) (lf 819750800968704162)) (node (lf 1482805) (lf 14564384921) (lf 3391803) (lf 1482805))) (node (node (lf 117108525703317) (lf 12953575599) (lf 131407143297191) (lf 92369177608216)) (node (lf 10805829783) (lf 99135754527527676485861384) (lf 958563) (lf 1966192)) (node (lf 8560118005452542083208) (lf 680003) (lf 3482023) (lf 8560118005452542083208)) (node (lf 101717107859607) (lf 794717) (lf 3342663) (lf 101717107859607))) (node (node (lf 100615985504407) (lf 141300197728441) (lf 128108608430249) (lf 117659019165736)) (node (lf 123708011454621) (lf 13826089154) (lf 17181769944) (lf 123708011454621)) (node (lf 91277957943850287122169894) (lf 103366625961301253300994070) (lf 3195157) (lf 91277957943850287122169894)) (node (lf 31339638497305) (lf 6510338135) (lf 3424599) (lf 31339638497305)))) (node (node (node (lf 1417373) (lf 1548349) (lf 106390194929469984315408416) (lf 3359083)) (node (lf 7969822190145161576584) (lf 117111747322053) (lf 7584211023) (lf 126456051843126)) (node (lf 56628003282983) (lf 7449862223) (lf 17248805055) (lf 56628003282983)) (node (lf 864788446912544936) (lf 53332287332425) (lf 3178801) (lf 864788446912544936))) (node (node (lf 84672462880915) (lf 106115557138589) (lf 811075) (lf 3252619)) (node (lf 12684861589) (lf 127008023060679) (lf 111225898279995991730552880) (lf 123159530176596)) (node (lf 89464347826477860678582308) (lf 132506252353743) (lf 17248952513) (lf 89464347826477860678582308)) (node (lf 93091568007182266614972436) (lf 14564368537) (lf 3375425) (lf 93091568007182266614972436))) (node (node (lf 954848893111279762) (lf 864796144030826654) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 14966579351) (lf 114912455614601) (lf 811091) (lf 14966579351)) (node (lf 368683) (lf 102762974726248130400632852) (lf 3178765) (lf 368683)) (node (lf 101167352037526) (lf 6241820701) (lf 3457353) (lf 101167352037526))) (node (node (lf 118209782145171) (lf 9445602264933327044768) (lf 1080992019110232232) (lf 131952670539816)) (node (lf 1335331) (lf 7315497029) (lf 140753059381432) (lf 1335331)) (node (lf 12819226791) (lf 122610110881991) (lf 3227927) (lf 12819226791)) (node (lf 101717107974297) (lf 6376054815) (lf 3359067) (lf 101717107974297)))) (node (node (node (lf 148439304618014) (lf 4094074925) (lf 141302345490641) (lf 3375473)) (node (lf 221203) (lf 116561924391109) (lf 7449927727) (lf 117660629778496)) (node (lf 127004935774371) (lf 14966972615) (lf 140753462083774) (lf 127004935774371)) (node (lf 434227) (lf 123709622509781) (lf 3506485) (lf 434227))) (node (node (lf 46732801122323) (lf 4362592303) (lf 108203214782563847118798918) (lf 3375485)) (node (lf 2214846491) (lf 127008023109831) (lf 132507191877809) (lf 123159664394326)) (node (lf 97318121824421) (lf 1080978823360118984) (lf 3187075) (lf 97318121824421)) (node (lf 101167217803412) (lf 8265118743802991411352) (lf 3506497) (lf 101167217803412))) (node (node (lf 47830836387863) (lf 96718788228421268288241696) (lf 62129454243881) (lf 1245208)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 958549) (lf 53330676293663)) (node (lf 7315234853) (lf 120960776315076) (lf 3326221) (lf 7315234853)) (node (lf 35737953558581) (lf 6510321741) (lf 3375445) (lf 35737953558581))) (node (node (lf 963870386419851410) (lf 5033746499) (lf 7449698347) (lf 116560312827956)) (node (lf 11208532131) (lf 14027432133) (lf 7852630077) (lf 11208532131)) (node (lf 62125695688749) (lf 122060287959238) (lf 3424537) (lf 62125695688749)) (node (lf 12416639145) (lf 15101321423) (lf 3408225) (lf 12416639145))))))
set_option maxRecDepth 524288 in
private def p1835083 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8f410e825c8ff70cb419585588ff3014c11b81bc8fef04a422c47f58cc619843ed86568e9f1254240464d890e1b3a321c0d700f918f63c681c88c7318e433381e70c9d18e60f881e50ca518de1e786c681730d8c05c835e8c6b01dc0ea462d800a18b2319c7ad0d0918c60ee820903f2198c34c80e70e9d18be34a82010cbd18b6026862b837e06f40b4810e8c4f0ecc30ec46b09e9181e11e81e504b916d627385b48bf3039c0f882628b6b069411e81e5023207142db825c802b16d400a40038b6a000a2a3c61d0a8d151631b85448b0f18dc2c345778c6e15da2b8c6370ae115be31e856e8ad718e42b545f78c8618b22f9c6430bf116be32185ae8abf19342af45c38c9a17da2d9c5c30b65160e2e185828063181c01845db8c0e17ca17cc62705f105be313816e89bb18d426e45958c6613722b5c62f09b9157e31584dc8abb18c426e42f98bb60be20b7c59502dd00c62b58030802b157c00a455b8ab600522a3c55d0029000e2a380028a8b151400142a989ca0aa23f9c4e104651f6e29187da84df13a413747ad89c21eb237dc4e10df51fc607381ed04bd186e15f84588c33189c30d459d8c7216722b0c6430c31007e2b0801e8467010411981b48fdf121c2814425884a132a312c6250c4e180a1bac19d09d201840f181c90f1a0dd23f6c7210bd915062a080028b8f18dc2e347eb877a13e23d4c3cf0a010abe157837e8c1712cc3d4860a8fd309dc13987e7816603ca3f2c4b50a0618ee390862086d70dac0e445cb8c76172a3f1c12503a51f8609581da8fbf035406c86f284df01841ca837284cf09bc13381d28fbb14ac27747db865e125422e848709651f661c5877e816f06fc0dd80b700ad0c0e181833c8faf149c3db47d583ca1f4e0d2823d03891f46239877c8c5b18b426e47cf87561cb23e6c405004d02be057801c8f970e8c1b0478b849e009a3b8c4e90af31dc43c587848ac318ec2b0456789ba1e2c1b64065803e01942b3861d0af11f260cf81b28f7713943dd47c7833a1b9a3e2c18b09711f0e280873b06a9178e31c85e28aff18e42bf47c18a5e13ca3dfc5370e651ef629b872e8bab18e42ea45ab8b8616aa3ddc36d087e1ee630885f08b7b1c3c2de478f87221e3a3dbc22d09c21412387c6270c49179e2f3870f036915962b2801e8c0b181c3024745890e1402320c7450c811ed607387850f671eac20947b183fa09da3d7c2170a091eb611185048f5717ac2fe47a98c9a187a3d3c05101311e9620985050f471c842ff47a18402025a3cfc495086210fa3cec19d036515462a886048ea301cc3a8479b875e1d222e6c5cd003d1e661d584f48f2f0e643cac0e7082506de02281b68f2704642204791872e1e3e19784108a97046426e84410a9618b22d2c6390b49183e31c860e8aa31dd42a886288f1b17cc30385a88f1717b4321862c8e871d0c2e0478589d21e123c4c18b02751e1e27187688f0b01841b84783831612d23c0c5230a011dfe1a183548efb081c27845c186860d5a2a9c5530b811dee197852309711de60d281c68eef0cbc25947758a520cbc25c477383e609e22d0c23d038d0d961e5828906c915ee2d0864d0af51dc60d284dc8a8318f42a045598ab2007a3b7c06103911db60ce81c68ed7037c12182608aaf155c00a4769868614fe02283568a7b14fc29e4767854e0db23b2c04503690bf60ab815b078e0f1404d809f05da0ba436f4285850a0bf414e476381fe073c0df4761824a05423afc1fb03a51d2e15f874a8ebb0ea4360475b860a0a723acc6cf0d5e118c3394757894a13223aac2b508a11d4e25084508ea30e941c146f1894a1bc23a7c23d04bd1d3626581750981175e31385d68e97128c2284749841213ca3a3c20909e11d16321858a8bdf18e42f746ed88861bb409c47438ac60db22f5c64d0bd504f60c5813c8ad30a9c21f4549803e15242b445d18c1619342e845e18bc2190c2ff474185060b0a39fc1f909e9164e2a985928b1b18e42c6473d8a9a141238ac24d0e2915362a6859c8e7715342f14739824a114a39bc2b708a11cd60bb80268e671194277473183f213ca397c20309e5166e321859a8dbb1b742c445818c0e1602396c47109dd16de2d0864d0b6d1cae23a870a8e5307e40ea458f843a14122a7c54f0b1d1c9e26e85990c9a18aa392c46d0e47082c27847218c86190238fc3a90e3b14e4277471b874613d238cc3a309e51c5e10184f08a97152c306471583e607521cfc39f07f60e02389c5510bcd1c462f3870f8c0e167a386c6430bc11c2e10384f48e130f3c28245ad83fa13c22aac5550b591c1e0fe84f28bb3164418bc5510bb10aa6154836d062e10fa382c2030a6e13c22e6c5650c6e1732381c4e506960fd4154836c8e03095412980268dff0e841c146fd83f2075a37dc19f044606ca37cc52d077613ca37bc04d06c11bd611a801c8de70e8c1c0417b864205ea378c4a3004d1bbe31f86178c9a185a0bdc17b004d1bb6305864d0b111bae2d386118c4e184236bc6d700051ba601c83568dcf01840e346e5823207122b1c5630bd51b8e2a585e106ad158e2aa85de8ab3158c2a1c0150a861562370c495088114f629e80028dbf000c00a853d0c76155a36ec64d0b411b6e15b837e8db3139421f46d7803e150431e85628dab158c00f454d8a9a1912369c0730705) (ReplayFast.packedGroup 6 0xd222a5c45f0a95072e1ca81ca87d3078c3e343e787ce00641f44281899e0a021a4c4d90691152e273854a9197149446541cb83ca072a41ac38f1069205e24a88168e23067c388457b89c615ea12dc39504b5158e271856281d3149c07449138a4a244a482c525120906de27181b68f8f13a43e3476983da1da2285c4e10a1508a60f582288a7f138c29f45cf84fe173a36cc45d0db1230626f88c0908b138c422422189c6088248fc4e50d991d563aa8026923b069436d491b842e00e40de491989c21e7611681df0f39245e05b88ff000a233245bc223116d245602281e30369244e10e8606840b014410281be922313841118502921f22d430a490d8a5e13ba485c53709f124262978808920f001402c4779847a1de22dac21d0b69239e0ce81c88dbb072436e813887c703fc087429189be0f8c1488354830b061447349058922062425a413d801a07c409e4903820604e2480c21d0a05205e22e8431102d23fe0df8033016d051e0ed814703a91f0e24384df0f8523f6464825e91f70f6c3a248f989be1f6c1ed86210e421d12373c5f70b461b9a172c05106c10b1617182c505c923de23988f583fe13c2466c1d7119a0752479c5250ff923c6236870a8f0f0e3c3c348ef8a4a1f9240bc395102d20ae1d1835e869f0d3c41540eb8a6e23bc13a80eb003923be29b819304e51c96297872491db114c22882b10256002a1a4c349034e1512475c19d03be0712474c0e507ba104a43ac6c309ce21d2473c1890ab10d3613d834c91cb171414940cd861e0332471c70f0ee9142e116850a91c311c41dc84ee91bf0ee440548dd877222e246dc47309ed222629c88888a9b153437d446988d21ce246cc34b07de0db2151c00d0545235e03c81da91ab05c413b48d3819e09da151c2a3059523461d8852d09e5233e1a583ef06e11dfe1ed877e8f731ee41b948cd82ee04c2465c4e1031608b43f248c98e4216e21a4c1a9069217da463c28d0dbd23161c787849187137c1ea850491830d141ea8356917f14d439948bd831612de19784b6845308a408381b29093041c424407f819e01fa45dc46d09e91da611684e1008a0f6c0da859d0c8a1f5a2f3c473042115ee022838f0bce1da2043c0870af6072245cc53708e213da45bc4e110d2140a45ac5ab03911c461a28710916709a421448b1841a1be2419c2a704dd1c4602287108a971254218854a84830904419426187de1e3a054c2610152097244fc3ef113d22be1d4872f8a721cba456c3af041e13ca303c18b0c0d1b6615384310db122ae27486e69153026404a80cf01e9229e1a187670f561e422f0c5e10825229623a84f49147157c31f456387160d0c3c285630a7d2286437825e913f14a43c7476789ca1d9a36cc4950db12276104889b80a206f22e8c4e506e6153e3dc844284b713941538461001a110c2e882cc8397046403084e5054e1184006826f0be217d42a785830b5604ec044825b0395226623882e4912f16ac26e42c585060b1244ac21d059108c611880e104c5224e06980f0912307e40e9471189c6088c1ea81b50e220d5a447c52f0f91033606686d4834700ec0d181b48dc310c4370488d8706222e18f874091130ec438348878a721c1a442c63f0b860f12441c5b30c95220638985948ecb07b43b2487f83ba13ca1fcc3fd07f2009a43ec345033e00fc04f80308db710c42fb43a7874e1b6a43dc46509e9089e1f082270a0921e611284910a0520d62f785e3106a020c2e0487783e2039c130487582322002439c7a3082d21c642787ac90df154c304486d87420d7a435c7210b4515362a687ac90d315340da434d869a0db20c3c187092212d2433c7ad0f461042432c78f0d5d218e1a1836c90c311ac39b461d877a18723d0c073075e1e8242fc3ab0db521760f78233043e150a40ac2191029216e14182d10531215e1e8885690b308643f8485781360f1a42ac12703a508ce0cf823290a7184422240e9843a039c12f40a7803e029c0744851876e13ca427c6490c0a104a426c3a3076e196a425c1fd0d45212608286de908f0c6c2604845869200fc1ab48438c221572147c01f051e1b52420c043011520fe0738650907b119c39b428f8aae0a3c2a0483b8492009a41cc3af101d0d1e15f8026851f0d1c1478354906f0eac4054831841a07f432947c9841a20c210fc21f020e1f223fdc3bd1015060e25a84b303061fea41ac34306e120ce10c80df04bd08860cf8221008e06d2167c00d059d15c62b8856490630ebc279482f865e0e74208453f873214fa416c3ed00b61bca415c3510a8920a61d184ee904f0e94412c0730701208e21b8821869e17da36bc117022a1b5a40fc18b04b9207603981d48b63062c2fc42fd8b6217ec17e821290371eac3c7481990321adc1c686ac90330e2c1c886a8902f0a9c3dd4815831607ac12e44f9841a13e2409c46509e120461db880f840213ca406c09f0dbd20261db8808901711ac27748058d8e0fbc360430d87161b02164c18b0b69000e14980030b910a06140830d06ae0d5401f82c905e62012404c20d09e5185e2e1861705fa120a403c20109e1201614985c50b9614f421a82aa8aef15dc2b245cf86220aac00185ce90070fbc34045858d6e0fbc35a40e98b0a03a2400c1a503891ffe1b1828307051f3620187cc863b0c7418f82e28ffb)) (q (ReplayFast.packedGroup 6 0x14940c4493d89ce24f2495c3cd125522de0cf88b68b4306742d048f98a4623e24e6c38d13991f5627387d4929b0e444a64a15825a0d1a4f0c53313c1264618f89909147067c27183db11461eb206fc0df0825126e24d86d4893f127c08e898a9427228c4e349bf937e1a5a508c6b50d3a196413c868e941f024446649fd93fa1a22506ca0d08c2117433b4a0d8d66117c3354a0b8a5e13c2504c7ad0e761e1a4f2c3bb0b6f083c27b44f98caa08f432944258b6e09e219fc539077613e216ec1f909e109e60d281e713c90656150832705b9054e1d484ee822306540a8815301fe0cfc088827902d61092503c6cd09ca1b02502c5270d4502be35185270d8d02b61d784f480af0ef427a4035806a06f40df8239015d00d601a80ad00ad280e1d78a01841e13d2374c4db0dd206f24ffc4610ce527f633d85290d0501de03b88cc93f70ef4407488191020d524f9c1e103de194a421c48713e515a6421856893f3080c3e049f7826222424fac9a10c55240629289009287250c28049f38cda0abc34e49f181da009a03fc05104120edc03f49ef87761d224f6c3bb101d27ae003807a93d308743c1863b0a0d24a61ed89288567069410e8901047a0aca4f3c6a70d321f5433b49a580462692057c169015d279611e88aa895f008c01084ae8e9f10c43a749e381a2035404b49e18952093c28f49d78faa1bac49e476f8d76275c3b749df8d5e1b3435c89cd0d81095e0118025094e095c28f49dd863226aa036c06d001502ce05880b303790ed61da82e48fdb067c2af45dd8bbe1e1a2a4c5a303890b2e0ce85f6855f0874157406b80d6002a065c5490bba0b2a062c0cb01890cc6111819f04250316062808885970b2c16682f30661165e3f687d6831b007c2cb818c93b7080c31549d98d6e0cbc35449d78cda046434749d58e4226aa4e9c66b0d621a343ea869a93a30a9c35749cf8d5e1ae41cd865e8edf1a3c3b786588f770a9c1c687ba939b0d0c3b344c7895214cc26349cb845a1fba4e4c6cf0a461b1a4cbc6a5047a1a5a40cc8190d56265c35a47d582321f524e3c9930a0901be0378026938b1404243858f0d4d270e18f82c29383121c34449bf8d861e1433049bd8cb219b42d8869c90eb1a4434f823d10e926ee34687670d2d24fe35d86b50d6e24fc35449b98d4e08f434c49b7936e1a3a4c7c98f0ce526de11e869c925b2444341462d833e24b203fc0990c5a01fc04a44c78322131a4dac23d0d4526ce23882989363121c34c49ad932626b43d6426b8f5a1d1434441f583ea06fa134c26904d610b24d7c6bd0d6e14a434e41f783ee06fa4d6c883042500de01b800a9357163c35143a1833e0e82459c26b116521d634888750cdd26a634f869b0d4a1b6435349a7833e086410a49a5804a095a4d1c1f30c552686019800a933f14dc383404d809a002a4ccc2d11331267603b800a933722dc344499985060b023ddc3430f75265e1cb86be932b046437045038c9a140a11cc019003608e214dc2d105060a6a4c9c6a3045a1a124c8c3770581263e0c586a293032604367498d8d0e1a0436c867c80b3025404b80b100b1262e218844093131b24352868710b219824c3c4310d75261611b81f30375260e21886cc9303149429186a092ff137c35c497d92fa25fc32c83930d6d25fe1c5838f0cb925f635f86b50732196a4bdc97b09d2139c361497b8d22139434b497988ca1d4a4bbc245048e1b524bac0dd0826032c0444973822e127c220442f85fe0c14217479f88621e7a4b8c24904ed24d61a283549083042c49a480d86fe0e0415f8071004d0e9602883a485bf026c4064285850a0b7a40ac8c910291fde20284030a3a1464013812d03b621041be87f68743088c48882b39106085205cc3a1056501561b180b900a925be3e6812103b1253e255894e92db0af4005493b80f2258a420c96b1276258c420800a92d7095446b4841857a116241dc2e7050d038607088408497092c41d4167899213040b38196889f101403c844f070d25a625085330a3d186e0fa87e2855f062c477419b8256009c255861a82cb02cc0784069805201a2074c21d01d216e43908708824f009c03b8127055e002a0a7c151029e05940cd40b7816e015c00b810e92cf05940cc496586360b024b1c4ab095a009a4b0c12503ad1bd61ea83c8846f08dc37a495f87460dfa4aec475076607fc27a4893885e224c213495b876611c43ee495984a6255e09681d291a3080c468495585d215624a9c4e10d09254623384a3129f0ad422b494d86960fbc3b343a5874a0d8a214c0b311350cfe0b48110860310a42168301067d252e0b48949817608e24a3c8c91201251623582df05ba0ef4007492183ae11544908452928718ec2594941806601ea194c2a506520b3249fc3910ecd15d62b78574927b0464230844291b7082c29b88da927701dc0ed4939800e01f2159c2b306fd0626117818904b90d261a485f68297052c0074937867e109a49ac11f029d24ce1d4837e926304b4229492f863e1cd2496c1a50cf124ae1c583ef082116860ef85a092530d0c493c8a30a01249633d86790ca2248e0f3823d01d10c661e783d50d6d0bee18c82fb06811e7e421879e8bc30e6407385e10a7d1e2e128878a924303540bd47c782f2009a3c0c079070113561e787808503135c140434989aa) (ReplayFast.packedGroup 6 0x35c51c41b184121e8440e80d1148506864a387fc82c30b14011831d0157109c21680b501e10006390870d068a230c280835502c202ac17b85570a8e00542b985c9087a000402481b1034210dc2fb400180020a4a21ec70d068a0d542f9828d03420124016802b0bee11ec37a41a18e1a21140d0853c874b062c22e832f001a039c20b86010c0616342ea870f0f120b3421e84b6867b0edc21483a505ca0b5618283ea82f7054c3638a8307da295c10381f902a61194382852b0fba128428f8979134a05ec010816705aa13240cbc33d0036065a541c4650e0a1ebc5418a8513552a1e41486c0950b1f741c486490c0a104c07386a29507295c104865e802f005c1f54a818e5a197a109c159042529fe351865f109e26aa53ec8910e5229ee07f803294f313441b8865f00c21a5252cca59082529de350869304f219723d7c7af14eb07e452b4a71854211424b2c3cf0d7d00ce3158033016d1ebe0a984650e0a259452b852b12b6082441483cf0d421a4c32e86ad0d7e0d2c3d7826f054225e24b2c153063105de2ea82ce82a7119429a82dd0efa054c004853508ca1284229812f02ee1d5c20f851e82a7119429a84ef07721df40a9870512f20b061608965004a29c2539c34b068a1ad2538c4a302cd1e5632d86bf0f2a1a7a3abca3b0ead278e10e850682a714d40a947ff88e61c2a3a0c88d0e82008c4a0400786c20d8c1828299000e0a0c3ff807b01ae0dfa4b7c96f1281270e06b8940911b0e8c44686f292df008c06b874112bd01561b180550066001c37989c307051cb603084e90726233a1e8c5370e59038e1e880e284cf0bfc356839b0cb9081628b896e8343068421c85f6829311b42784099840222744088051076e081427a81410292074c13389e301312486236892093c7278c5214a6f81ae101a536c34506320d5a535c3190a0929a60c0823f10ed1fe610187f88853014c10483b708520262533c1ed045a0f542bd4a65854209ba061c9110cf1030606180c1038d298e35182af0ce5210e42186bc8a931b6c2a44a618e1e0c9c3e24a5f891612342ad41098432088408449b58712202c40c499788da1df24c4c4e90d191eb62ed83728edb1db434746d58f5a1a1a054c0a90da91da64cb898884371da436440a98152086a09bc103026d24a64da8694923b039c32b454389d224a217dc7210b1e2474345428585f60a1210dc1850a86086c12e4a5d8e761dfa52dc1f912b1048e237812290f3168c47346ef824a253a22bc6cf0d8e197c339898f0bf21a8a17ac4810dde140a169c2230d110536169814c85e70bd4179841087d31a544da83e8831321e4464818884bf1a0c34487750cf9048e091845681cb039412f4a5981ce197a52bc52b1025291e52386a6829f04940a74a5583d6193a519c22d1465294e4a989930fd1294607a80b1016a0d82527c3b30e55291e33186990d961b14212c4251245136e52384db0395293635286550d3e1a6c3348a470d15292e36485270d4921a627088689493291c15384d704dd286e1268a1a948f0a9c272811903d20184487893c924304940ff89210fc502de05b862a918b231434e4a4584121872521c0b301e9290635b89bd0d7928fe29b85ac947b0c7c1918450947705d40b88452883f106c20f84ee8e6b1a141f4c6c10d2a0fa432f417b94721cd40bd8452947311543e384508df3082437c4a378a6a11cc4f24a358862120a462c69f0d1619541a188c493ff27fc35741118a6a11cc08889e5002127fe4ff86cc837306740dc4a33833a077c43447e98c9a21cc36742498a6e07f40a8802703af064412487e8836f078c0db418f875622920a8c0730402075c40e4121831e04840a847698d421a4c3ea8670868311cc50142e38d461a5432f82e30d090bfe17f86a90732195a17fc397073a1962171c19d0ed10b8617182e105fe0d02518c6a30d2a1f543394a2f841202b2516c69d0cb2079c347476d8d3a1db433f4a2b83fe2292506ca0d0da219d423186b08edb077c3b641d78e6a075a514c70f0f0521a64348504944f14dc2398722944b13bc10683be91df14ac3e848738d9a1a8c339845f03161254477474386861d0a374c4df0dd112de22e84b68a1708b42d844b390e6142a1efc48f0a520cb41ef84b30c76142a071c0e3082528061de888788ea280202bc47100ad092e1018539110e092c0e9841d11aa009a31ec11903d2018431e4a23840e11d42784a218cbe1a543c287af8f1a09e2374c70d0e4217dc3d786e8869b0e2c1ed834309be163c32286490bc617bc2b586050efe17041a681ad035623a4209853d01ce15b4024484f81ce213a50fc20b08ea13da50ec4730b6d0446105811111b51d3629a847106761d323b2c6a30eca197a264c4c906070c0c2614a1b83fa075250cc20d077a22e248ac2c90ce523d623a88f48b0f11c41de87dc89c71a7429386b68373138c48a410989c6155c2ad853d0b0e00fc0da81b903d604221eec4e3008e0f741ab412780f2049a4d6c1af135901de0028076939714944e5499588be26523bfc38b0efd285e25689308deb0d1437a41118a7604422b4c4e50ad127a629289e89253137c49440e98a4e03a2374c4d30dd126b60cf89ac914f0e5c45349d789ce275a151c46105451d9627187648f27139c3c9499589ce26523bfc4df0efd25ce21889728313))) (q (q (ReplayFast.packedGroup 6 0x741388238948307e40958a4094d707c43c44a4183a61bf406a807c92ef118c3e2480b8766202a485c97300bd01661d7805892070edc48547b3879e032a1b9c52b11ed032e1f787b31299017e1ca82a7069613942e985ed06e61c0c02f80ca91070edc27a430387561cac007846b056e0c0c54141fb849a07ec13940018e1a000446045659222220c19844838872120a109c1a50a8a15042b2897704251f1e15083ed06fd1b5e4bf863f0a1100f61a2800d073a191432485e30afe163430288c106aa25d401c803d051a06fc36b89028213067c084432392f60c8a02cc15100b103864c087c68087010c070493f92fe24fa37bc2590ded28ce4bf8a6a8a93139c2a4434d8a4e0d3209eca0d02791cde1b48736836713840d944d789ca135a3dac5290f6912262948488874b14a41d249cb935e2902259c527096502ee1a980ba831314940c448fb89c228ca26ac97f09a91b9627386e483c3139c0f0484389be23ea20ac5290829127e273849e80f713844e54005800a01ea03ec00500f904f633a86610d621b4409e86a489b725fc35d84db1085297624382ae874b07c41d249bf87aa19b206fc3cd01bd26ee1e7826093731a7c52e87a892db1f341bf477b8c761dea465c52f0e0d1e0e3bb87830d35225633888cb0d411dae35686570d1a1a6c1e7873d87261daa39bc97b137e26ec1b8876700c2195a36fc23d01d118e631c86550cd207a434546358d96198c35389b901d1172e34886c30cde225434f433d92fe196434e80e90d6d0aae1ea86ba80ef172c155405980e6080400980770362016203fc01300fe0cf43cd41f780a207da211c20d0f8102961e383c5014a09f436f4385877a11ac27b416b88d605aa19ec209075e0b9419e84230f4d06ce39e81b286fb11ac1c2873682a308041d788250da6054431a837c82a30ebc36982bf104a03640a840b783f224844488635025602da3f0c44d11210df64b6837d0fc129664b1864a923b14b448e4a5580a222a230dc3a30ffd09b63b0826d0c3527de34983ef0d21261e1db820f117505ae0b5873692e307fc45d49638aa6115a4aac2bd08a124ee1078148926f0c64371c9f70f6d14fe29f865e87af1acc331868901a30e6c38840b5816a034418040e181c20f5c371857c81e303c432a8a550ca103c607881ef03da19a2078c67b03e2199205ac301016a03c244bc69d0caa1a6c1cd86f480470b0c18d80230155179e27785e709e51f1e18c867f14b2264c3d188c28f3b1a74350853f0ca91c4e17f86c68deb1a7432a87110cf5190e388865e8b231c4c2c845798ca61e74328454f85d6255226bc2a70a9e1d9a25fc1d503a612fc32144c780fa05e425fc0050261099e11e82668843260c2fb441d8d820d2c26b4419868a1ae203ac19f0cc9002e03a800a874f1bd4366432392fe1ad434789870af105ae1d5846b056e217c191816a870b0eac41b846b056e144c27a83851276258c038821084bf062c258867d08c6097a05ac301003202d449b41d78042075a087c24d03a6043c200851f12d2129c3e3813101da03fc13b8985122e12fc1f2842a821f093438a89e1112e21541fd8421083a106426383a7021e23fa0c8c191049e09da44bc19112e115462a88a488f6b039c0f388968ed70fbc3da4489913e189420a40a9847a169c2d2870f0b761dd43b5848901512a260ad82de950b0ea43b24a8385c20dfa48ec3a909e522f648e869a8f6b14a43da440187fe100220ac46311790f0652480e707821052501c3af0d6922862368a02912f228452444018802009a3d6c7ad0b292216442850090031bac3c94267834a225c40040bb84ce1f3c4be404f809e02ec1b0481b903625323dcc36912f61b3c35786cd0cbe1a5415386d900c21ee253fc6010bfe178c39088c11236230a3d5c6a90d6e1ad45398819113e1eac3b34a6d8c4a1042524c5291491296634486510d0627f433d867d14930cbc0d141b7833a06da49fc5ef0bc629cc40c8a6d127d27de39d88c0918f07e4466802101aa27da059c0b301e5208626f8345073623041aa8291008600f446342c5879e22143d44265886620820b2c26502c905ae1c182c506fd043e0b5810e947328f451c492d877622fa135c64d04d60f3c4964a438d4a1a5c13c8660928f14bc2d6450b92ca196c340866f0fae232428548ed88b61ce44a3875911da1cdc3aa825500ea075439481fd04021a8c524851f11be0fb4277898112a60ecc363865f14e60c6435c8a430bc21a02524c6a30a4214b44a986c70d82290e32f83cf07260fbc4e386490c0a2962510c6c7100a29fa4a3c45b142d0a5e2018405056e048c013405386be0d8414b8053003920f6250883c8a6314c41fd851e825f03fc09746ef84a60954377802691b3139446c481d865e148c1e789428f1b0d2c2b447658a5a13ba37bc2190eca1ae237ac5a51461136e24a86bc89af1b0451086a2896f07e40de44a587261ed218ec39306961ed2170c31d05c1068e073839d082d017600680ca8063067c1a5809f00ba00ec0d180310b3d036e2c085db01120dc406d83ed0601072e26d84d703951156146854514bd078608c81e1033a0184524878d11cd0f461d983d0887b081c52b43f986c60c143e543a781ae1bdc03e4303856e114422a83a702f20fe20cbc4c9032e059a17bc7571476129418142c586fa) (ReplayFast.packedGroup 6 0x4944a884670fc6258406a80270de205cc090812305ae131201dc03b03461ae201dc0cd0d4600ec484865e80771384040834f008e067c326811108e21abc1ce8673001a119422d80cd0d4606bc0f586c1074601544cf888d0d2a016c27086cd0916046427386dd11ce021c2d180410076208c42441a38c9a044423284710d5e0d3c02383970e22057e000865e8223193406686a30a6e0d3c02381af0812042432f811102e207cc36086af10520e7438886b88213083450540cd869e011c3398223033e1384204864d0a4e0f3c38481b30c8a18fc0af81050b3a170c24580cd03460dd435c841902120bb41e28805075e1f721bac1a3019a19341db87dc834710241a782230a4e138438486450b3a03340d181af0222197a0d1c047033e06bc32680010dee14ac0b88a86819b0d3c33982230a4e0f3c24584e10e1219142ce825913aa17fc2dc864d08e2119435780010cbe039c42c81a3073a29a442e80cd10e10d3e326834f0a4e0dd21a7c64d069e0dd651386a2869f1934111819f069e1b041f584e906e61a521a7c375069e07b432f43eb89c21c2431f85c30c8a0f3c1a583ef0ad611ec1e2434f8c9a11cc1a786af06ea197c1ce87110d720e361d187dc86eb0d04326434f879e088c0cf83ab03e61a8c2938869069e1ae402288870cbd0d3e4ad864c83e7193450c83d10cbe1ae41cc871082e31b1c1e786850446067c4a9864d069605c40f586af14320f4432f857b0d7107ae0cf834b0d9a253427286db0bd905c64c189530d8e1a8c293891f14250446326852b0d8e0f3c3428223033e011c242846509421304261845108a605c4150831b0226009c08886c10af60e4c1f783750d721a544ad8193947e065a088c4a1107a1f340c98196821f020434a821102a61b1c21286a281df19340778465022103be32689830d9a000432f810f12fe1ae420c83d503d61a1402280ef0d2a18b4273855f0bbe23041ac8389139e0a2446d833b001e2262077c10f01dd07ae08784190d7225fc000865f0d9a260c326848d115e080c36088dd09ca1abc15381eb01de1a520f5c38f07aa018413787ad0bda069c09fc70d1041043e32683b111b619cc44486950002197c36688d112b61d9434286af03c21b041fd893300aa1d0442d83e50f9503be00081fd0d72197c3268537090a03bc513891d03d61a12077c24d0e2a07cc07781d311fe043c19c813f0282132a1a1c5e30ad6069c410433f8c9a05ec00040a18a6e204a000c64d068602841c68000814308042db40018ce61b3432686950232161c2ac83430d9a0204326833f0b3600040ee820d041e080431782090d46264c33989530d0a18b448c81b50db6041401c852b08320d2c1a786c114be13bc1b1836101420c1442d83eb04e30fec1bf4001867e15641a186cd0c9a09c44bf84190db6000436085ad0a761ffc31645ad84e20d0c32680730682004c46687a1012a02c448385ad0f35156636680810c9a139c34a862f06e6156219fc33f0b6f0d0c3268559071b14ac50e433f8b461b34106820f040228c2000c6af06861b344c1864d09ca0a9c000860d0886116c4ff852b0b6d000636684e51306000435c8271040208244a9833e80031c3435786cd054e13941a189830102193426f838d0bee0f5446080010072148450e801313fe174402d80950e92080431643438d9a260c245848d07120eec1d783b7077a1b1c18c86c112fe1ae4357880509ca0d0c153877311521d0c2f685f1005a1c342f986110efe0f14052847901f6111a2acc64d0a56156422d87eb13fd156613886b907aa106436689830ab20e241dd83af077a20143b986c10d5e17b43dd85f308f20f122acc64d0a5613ca29dc27108321b344c186730c9a1a5408c852b09e60e241dd83af077a201436086af13fe135a19fc62d0bed09c6326852b10a1044638f864d0a760cfc138865f0222237c35741118d7219340a98685058e04440f5c0470d820e3c388419384a225a2038c38306fe01c451c4091891a1562023c04703d6064c0ee864d143214dc52b87c91306024434a807f12f627bc52b81a511532064539897f0b2a176c3b9409194ae267c454871501221d8c4c2c24d112122a650789da808f07ac0ee864d0a6e204c0c981eb0c9a19cc342853703ba214435c8a190d5e1f244a989ff14e60f54360838d1162011c2ef85eb0ee720144ef404791820d544228291008e0a343608805091a156c2a284390d9a045426b41eb8326077432686730d4607940f586950d0a295c02b89830d9a004c35781ef0d7210641ea85ad09e61e6c4f783890d82201436384e50ece149c37485ec8b5b14ac32641ef80a20edc40884290a6a22a20c9c6730cbe07c43518a8b0d2a197c33981ef0d0a0774326824d0b5a03ae00d823501d6064a2d6c6730cbe19340f78a8b0d2a14dc2d684710d5e077440986cd0d0a0934394805b1122044c4c1899f0712116c1f1891707462a3436041938a6e295c00d8235032626143b9810d016623344448032951b0a9c1a585d0951719cc0f4865e81df14ec11b827504e603bc0c9801c9177100428f433588ce0cd426047a7845a230a30ec2010c391cf602289368a730eac41b82b70a722a0c007820b11751c761d888be84e30ec438e4239948a01fa0fbc34b0e7905a60fc8627130e0edc40881f7113a004c0b484290f4e)) (q (ReplayFast.packedGroup 6 0x197c339800d00321a5400e86a303ce03ac27380411306122c4bf86b9068a0f541cd8043091a297c2ab8023051a00f41a4860c807b1ae41ea80eb00321a54273897f068a000432f848b0ce6003400e86a303ce0e6c0218041130612341a185fb058e27fc49e879312e60a9423c8091078a03241e440238736139c4408355034e06a42f2853d0bae0a8a00cc03b0d820b1c020803d012a0064412888b0da5006600e803d00761b0416380950082193402386c70a6a006414f83fb0045006600c8339060a224a011c95f0506008a023c03d010e035201ec03b0d820b1c00e86a301d60104326838907460ebc1d4897f0d72197c36383190a4e039c39e868503f229fc20983f111de19cc02389ff007a277204ac03b0d820b1c00e864d01320d04412820100e6004c04b809501a602c407a853509e50266043868500761b04163801d0d46010432f805503da034435c40878c9a017e295873080bb0e8c10081f900a900ee01d869501d60074351804100ba19cc0e5815e80bb0174363834b00761a5407582a709ca01044c1864d146e197c13785ed11de254c165868480bb00ec34a80eb054e139400e86a30082260c326839107de236408885f10d0a184449e88ef0ce500ee07582a709ca0b1c00e86a30082260c326813900761a140fc805d0d8e149c1a588d9079e1ecc2f680e70dd2197c35c81ef0132004a02ec03b0d0a07e409c80eb054e13941b482c7003a1a8c02089830916193429a89ef11ee1cc432f8673008e27fc1d8800d12fe1ae453989170206010c02e83f507ee024408b86ec80bb0f54020898301d6273426b85ed022a123409f403b8c9a017401d86c70a6a23da02ec4e1027203ac27282c70082260c32684b10ce627fc02e81170002197c00680870696017c0cf85f6810f007435180eb0a4e039c3d9405d808204e4043815f00820b1c4ff80470ce603ac15384e51306110c30a85930c260c5c2c0860d0e420074351848b0c9a12c4006825b018a04ec1878181012201741f087d6827304e432640878c9a021c09cc391072a1b1c32f853513d9021e02082c713fe03ac4c1834b09ad007600e81390d0a05cc1d8808682e7068c35781390d0a254c00e864d0a6e03ac02089830916236c3838673008e27fc34a811909ce06740b986c10f92197c02a800d111a016c47386dd0b46166c2fb82650fe60d4442441738c9a14dc383869511b619cc0d186af02721a14075804103c2057a09cc01d0c9a080c09c86af076622e209cc64d003a03dc36082c702e2197c1ca8203027217c43088a0b0c9a007407580f70d820a9c27280411306116c23984430ce6044c08c89850d2905c629b8811120611cc03f41398c9a007407b86c102e203ac1a5876681ef0e8c3de401d82e2193429b801d01d60104245897f0d720f540b9820301de1b1c0d186af072e0cfc32f87050fa2116c3398047001a03dc2be858b0ba617fc30689750652038c0488117093e04e434a8103122d03de0b9864d0a6e1f444bf801d03461abc19f865f091a03bc36386b9072e080c020834507aa03ac4c1870d0dd2230441084e7007203dc4d18694834705cc326853708e21c5a0b9c0d502e5064e3de805482e305c407786c707de00ec360868503230e8c4fc417182e205ce07786c682e31ae41ea897f0c9a14dc000865f003a03ac020848b07e20fcc1f7803b07321b0434287cf040623bc3578673008e27fc006803d0e12089c10b8091037606f408b8103007204e42c888c08003010400040eb80821b3200ec0ef032205cc29080410c9a12145138047032607f44cf81d707461b040b8899f0746289c50d824d147e07f407588910ff212fc098801d0a3e00243b184a709760bbc1ad835d060d064e0c8865f0d8e19340b9895b0d5e0e7427d804113061a5401d868513f20e8c360834b07de1dc20c8c1730a4220220b9c041000203bc32f81930d0a19340b984730ce611c435786b909fa010436381a3032217a20d1c1930d0a1ae4326817308e21abc1cd8473068a13f427d83570072276c24680f7104106462d585830a4211c44fc83bf001a0e6c239804708b6177c2f285c30bae06441f6840d081e0b3404482a100b60e1a0c8c3e708e6011c1a28485078a0b9c0c8823b049a1a540d286e50d99064623889f9077e080c0d180b3032209dc01384bd0806147a0d1c203080a147c25d84bd04e609dc11b80cf060e0a6c1c341938c9a05cc23886af08e61ae41cd80470e2105ce29080ef0d8e1c5c06a412389ce067439381b8821f0edc39940418c9a119429581230d8e00ec3428a570e8e197c0ee864d08ca010434a803b0d0a1c1421e86a3021e08f407486c1105225fa091c64d08ca14ac020871d02a62a1435c86850c5a1b041ea8223125a204c32f81dd0af504461c880cc80830444326848500820954129802708ca14ac42389788083044402082c70c9a121409184650a5625e426084c3063e107c51d84690325048e088864d0a56147a090c1d108b10446250864c8083193402084a30d5e1214295833480831abc326846700820ac43a940418d5e187435780410d8e193453a80d580761a12066c34b079e165c1b640418082003c3268485067603343a683b90a6a1c74013889901a610bc14e40cd8c9a0104007833b077214d438e88990eb6109a043c03b0d8d0106242864d03fe) (ReplayFast.packedGroup 6 0x954013852d049a08ec1d483b114e60ee41dd840901a201142588337094e059c22d86b90cbe1abc4bf86cd0ce613940318018808b29cc50684db12fe02f439080c509ca03ac10e804500ca018c33140eb8d36018c32a40bd8b7218344d4821d01d6149405e86610cea07c440f40bd817a11dc16e40eb941a1b4433186b30cee139400c40d186e6034432686cf01ab1c844bf89010d45031606286d081a3183436686af0db21b3a032c3d500c903261d4897b076229cc4bf83b907761abc36686950cbe0a9c0d2826f084217b2062c97f05561a94032c5250e89011635985250fdd010e3ae83a9076229cc1dc83bb0086019402286cd017b25fc27280bd131a19fc32880c50cf902f64bf84e5033e088c05e86a90862121c1ea855f0dad02f64bf84e5017a0a9c3cf40c580c6183205ec45d0d99011603283b107760e2429680450132052403a8673016327cc32881e90cf102661c481dd00e9021e332866d0e22193a03ac6b90c861a12022c06500861d741d8897f07720eec1c4852d00ea077427681fd112e01140438493012e118c52e40978cfa1aa43888656810f24c445d40758a5a13c40e98959010d01963ae807509d2010c1d883bb075214b42438065132e1a540fc8729148200ca032c07500ca010c25883b112fe0ee41dd83a90a5a0aac4bd889105ba07e439488ff0206050407f88c7026224e401281791342147c0de824b042e04f4320850880eb0ec402180750bda0e24390870d0d7225fc24389010d460f5446082031236142203ac0b10e4214b41d883bb012e0194021897f090e240403a869701321a2a03ac043090e02c4390870d07520ec4539806512fe0ee41dd81a50bee10e405e80750d6102f61d88043016225fc390848712020264351407592fe1aec33082ab00ea089428440998a5a1c5c1dd80990cbd02c61dd865f0b4614b41d883bb0eba025c03286cd01321c5c34a82790d450266296838907620eec1d48a730eba025c04c851f07da1e1434a409989da116c29689970086121c25883b112fe124c25684ab004e298c076827504ee08d40cc409791220b740fc872911fe050453d4087889622ea032c04309621d741d483b114e60ee41dd8389087601943dc407587aa2082032c75d09ca10ec02183a9076229cc1dd83890a5a224416e81f90e52044c22d805b11fe050407f813102f2147c1f683710be21844370404380861b3a031c3d50e1a1c8436d81ab1042089424685088087010c366852d094222ec28f846508361d5a021c75d07520ec4539897f07720eec1c4852d081210ec27284310086070403a806303ba07e40fe86f5010e067c3f682190b3206d40328461012d01964bf8065012f1aa4533865680cb10c4272855d0c2225cc2ca85db055217dc153876700321eb41fb802900c9021e272897f0cfe194433e83d51326118400c870d0e421b6c28481ab091a2082031c43b0eba139421884090a5a0ea41d883bb0772010c03a813314e6021c22d809700c61a1204bc43109ca25fc0cf85f70cbe025600c86ae810f14b427840758eba0eec1d483b114e60e24022837312fe19b432789bf00ea1fb42ee40758cca018e53e8916808b07740fc81fd03fe1bd433280750cda299c32740438862139421d8a7312fe0e2402180870abe165426e80450bbe16642ed85ab0b660774276873707da147c25484a7004e02f404a80630c9e20cc335406389ca25fc513877d14221bd4133823d04f21de408e811b0ca215e4031833104420f54381815d051d0256329868f0cce1c443be8678810f18b40d288ef0ccd0116272843b0b2a176c39b83ed0a3e124c278845b08e615a433540438862139421d8a7312fe010c34a8119034a16542ae85db0c221cdc1f6851f092613c422d898a808704cc21884e5087629cc4bf81dd0086080c316855f0b2a157426e85df0bb618442d587370ede0fb428f8493010e19e441880451181021e272811906d6111a021c133086210ec021868b034a2932021c43109ca25fc10e80870d1a194c3478461001a00641ea80430e1a1c8436d89350a1206b40d58454810f0464133404788da1ce201ec3cf06960b1423e89268077119429b81fd03ae093450d81d3097e04c428f807d097a234a00cc00d003100761d887dd12b61c7429a839f07f6095c4af82c313d61f7c0678531097610b200cc60d1215000600c80010cbd006600c86af0c9a11c400e895b0d720e641c786c7150a1b0200ec0190d5e193400e895b0d71007604080190d5e1934238801d0d460104242852b0076149c363833b07722a1426584f70296058201dc3d5003a1a8c01d80450dc500ee326852b068a0f5400c86af08e20074351868505ba1f3c47086950d821b1c1f784a480470ff43c04019858e0074326803b0d8200640008023007a0d1435c83a30a56179a01ec6950d0a067400e86a3045a254c32f80eb09ce01044c1864d024615ac35c86450746021c3db85210bcd008e01d86c10c9a00f41d188ef004500f632687ff008e0b1c01d86c10032000401180870079024647e8504810f01041e583cf0f9620ac3638741111a270c49940478002197c339804100321a5400e86a303ce00ec36080eb1306134411e89d701d20a8413886c6807b010433980190d2a00ec360801d0d4603ac4c189290faa08740d289d70b4a1f1c17e40238002)))) (q (q (q (ReplayFast.packedGroup 6 0x1a8434d8669090e118c05e40f581ea19ac3388667043a0f3c11e87b481eb062c07a89b10d261a341e784630aa103d60c5823d034a070c2d285bb11e502a632e86550cae194c32784f9034a062c23180a90385036e1d1807500fa124c4aa88610f960d8c18282988187121c077407b859a17643c44043892601d4430820f04121b3c00c898100861a8434d8669090e118c06d404380321b1c367848700322604104820f092601d44308151092e07744c980c3008619ac3338665079e0cbc270807b135a0e8404881a10c8e18fc23f815b017e027c04d81850aaa084c14582f88087121c0c5804304ba16f412f40c3847a199c061868d0316191c23188e281df244c46489e281db0fbc18e40d18406282a053c70f12ed01f603a846d0ce601f435780d1003201d432680ed0d9e125c24c86c704b2148c19783cf0cbe242426a86b90c8a19241cb85e30c0a104420b88c107e6029a076c6cf092e12640778081003203b4266897f12a6272436389f9079e0e8c36088050f1e18042f788cf14f2016c38a40ef80320e7436340ed803210ec22d80c58d8e0034291832f079e1d1432286490baa181416682cf04c220bc13d80c50559034600c898100ea1934236807d08b61b3c06886c701d719cc06dc3cf0d46254c0c586af01ab1dec3a240d180ea01f4236845b0d8e0326339864d017b0f3c05e86a2818b0fcc2e640bd831602f432f85510d5d02f60c58013016a1354323870f0eea1aba05ac209076e10a452a40ab873a0e9203ac0750d9d02660c6813a80fb01f436740958032232c0fe824d0a5e0eac28f84bf03aa0094537407d88d601d624a86cc80cb00644c0406385ee065a020c6eb0dc900c64a089eb05320d8a011c8c91225007624e849a80330064296801d0d0a008c020806300ca147c1f683fb12a6067c11186c101de13cc45888cb06960774105865f0d2a19cc030803109d201d445f88df0d5e00341ca877101b610dc21c86490b3e1514284821f04660f642ad40758d9a108408c887880cb008c296801909e6082c33988cb0d2a0074316876508b6124c03186850a32254c077822300ca22fc46f84ad13e20c02032c6cd1306139c3c9860d0e42158436d850907861202031c0410046007434280190a5a00941ff88bb094e0c8425586cf12661b3427988cb12a6067c360820b0d2a0d2c2a586728083008c020824f08020944013824d0476007434280190a5a254c326822309e622c413488b306360f2c1bf850910d61cd2020c24f04a2009c2008019066e09a43e04023803a1a1400c852d0d460104011823b04a60954200802709e627b40ff867300861b3c19b80aa8087149440a807a80471a8c00e86850082086429680190046009445d84a709561b3c32684f312a607fc43940238d46007434280410432067c29681c10032102401188bb0a3e0fec4a986c100021d94279834b08b607fc3178673008604b4366898310e61fa427288e10bee0252021c52d0046147c1fd86c10d4600743428041033e070400c84f30c5e299c35c81ff13da1d9445d802103b624e403e89a106c20d8c1f28999136611640214023892600743428041033e14b435180190eca13cc4a9845b03fe000433982af0d9e12a425088e1004e1b344c186af00461e343604043803a294a020c929003a01044c989530d0a1a8c34a862d00321d9445f84730d9a19cc2738a310b461c842cd85af04ca24641148331134e03e416f83d909161422020c6cf003a1a14351869503be14b44c989530a4a24a402180410a060684322898f0b4a11b454289e507d1010e00e89530d0a1a5436681df0d9e062429280011306125417a856505660bb41748a88803b006439786a3003a1b3c29280430a5a13cc10386730e621a5437c865f134a087448982c90b761b342d288df04f202d41fd86c0803b010c11d852d003213cc103867303ba1cc434a86f90cbe1cbc35188bf11c21b34357811903961b0400e897f083206942a440438a5a006427982070ce61d9422d87310d2a1cbc00080430a3e124c02286cf117e1b344c188011461011633986a3131e149448985bd0969010e296801909e6081c33987310d2a1be432f872f0d461d941f683fb0d82107413c83950b4a1abc2dd847112261b3a00cc3b10d7214b400c804300ca093c2008251004e12ac0318203049a054c326875d0772265c1d483b114e625fc1dd8075007206f40df821702ca08dc097833308b210ac15083cb0a12191402285ef0d5e09bc34a4075876225fc1d48a73071200641dc852d00c6265c46085e30c8a177c2f5804300ca093c12880270956080c12681530c9a1d741ea80450a12085c0dd812f08b21abc532869480cb00640318153077214b44cb83a907620eec1c4807503f22904019862b0dfa00e408986a30c9a1d644bf80650d52196435e866d001a03542c58a6a80cb23042f1864500ca1b3a03ac52d07620eec021823b0032018c0a989970c721a8c326821d0d9e149406a86730b72207a031c01900860eec1d8838900c609341298255004e12ac02380f100e9018e3168019008608ec1d483b114e614b40318149008a1a5404c81e903c6199204cc6c100c225fc45580990b4616a434284370e1a166c35c86730f0e08cc0db887d07a6212204cc4e90dcd018e1d883bb013101161dd865e80331d7402180c904a6) (ReplayFast.packedGroup 6 0x1b0432f84e1017a03b629080ec82cb01d434a89530ce6059410182090cbe05d4367875900ca117c36683030d820064076c63701d905d64a9816500ea116c4bf817312b627fa0b9c2090cbe080c351869512fe1ebc38e86c70a4e03b41c686c081db1b1c07686a282cb116c4bf84f5076627fc52b875880eb254c22d897f0e7e0ecc03a89ff14ea1d6203ac97f08b61cfc1d986af01b6004416e81f911de1b3c22e86cd04da01d20b0c6610d2e0f3c076415f8d36118c353415d800214020adc533049a147a036c06d0701052e52186c281cb08ac072413f8d0219f4328806188c20a9c08c8061072a07a413785d10bea136445a413d8d420fbc34f40af803202ba09dc70103a5023604681bc80e311bc15b83ad00e104e61068384825f0834050412d921e110a091c4670ead02c634480b107ad047e4018682823b0fbc130898906d9046e1b685ef0d8e1804432411789d21a5208ac7cd1019034e1db88270f42034c528404f841e014444d82e506c6013c16a40f98e42088c27080f901bd044600c86c681f3006431b40eb8e42000448840df8002142206bc6c90a461b42058c1af0162199c0f1864e81ab0cac1f88410819309f414940c787e6037a037c95700de0752054c7d907160a24208819510c5023e047888c8113039c0f88088814f035c4a083f880f70e8c3df819280630e8c4af838301ae00c203ac0470ec205d40a7404381ea18a2005c01900861b04363800b00f6010c03a86cf00fa1c9401e80a7041e081c4a980a90d16194c1e780c6815301d403d800b014e081c4a9820f0d9e1b1c29182c7087602a41c9864d06960352054c4e90a46194424383ef0191029e03e807500f6002c36380430d9e189c053807d00ea01ec005803d0e4a1b3c3638523058e10ec32680eb0d15029e313831914e625fc01e82c7087628044be80a9014d00f637781ff0fc5002e03d804300ea01f4005864d007a1a84338852f01a2251c40589b50ff61a0c05886b70e22197201ec07d0d9e01d4021807b001600f407c8a7312fe148c4a383cf09aa18741f7869d0c8a192432a897d1372178c2f78605051217044958413064e020c4a282a106dd03e64258626807b1b3c291800b00f601d403e83cf007a1a2c29780d1101613c433c868f141220c201ec03d101614bc351403d87de13a4291897f034a00f2075c97f069603e434e400b801619ca064c19d0079002e363864d0086002c064807500f62914367852501d503e61c580d481d7254c402862d0d2a13a401e40c980161b3c36383cf0cbe07dc34a40c78726029a054c525090e0352053c52513ee194c427874480171b3c292825900f601d403e84930c3a003c005825304aa009c15a894f11da19340e6862709e225fc4ee82850a2e191c5308324801701d403d849300fa1874367852508a2114c4988755056204ac005821d0e52254c135864b0aa61b1c2d8865e80f7010c36086c7018e029c05486cf00ea010c03d898108760324346848709d20fbc07c803d01aa0674075881881f325fc27080eb930e01fc33e40d587de13a43d4803d058a19140d481a70bde173c1b640c989261b3c03a80a900f601f44c080a70d460f3c44f80c90bfe1334274872113621ea2064c39107de0f3c44f86010bde29c41b640c78d9e02a403d8981014e1dac06386c707220fbc1e789bb0e8a180426685ef14f1031e32286490b4a18144dd8a76814f02a43678075008626042688a7306961aac35f89650d3e0cbc24387450c8e1924387860512ee292433789870cb501ee2498075008602a403d804714e61b3c4c086c7063225fc053869f0d360fbc3c787a30e89029e18c8819014e0c644bf80c70cda19bc42187a3113d031e0c58463090e0352053c97f0d521aac24c84970f860fbc2438843110a192417682e90c0a037c00f88e480f702a402180750d9e01f424980db008e260403d86ad0d36195c355866b09320e4c073818b03e20fbc1a58487079e104c2ff86090e4217cc2a98507078e0f1443b8231045e031c2a7407b8d8e02a4249807d00ea260406d804700861b3c19780c900f6193c32d89bb090e029c30140c98152260436780a90cd2118c064864d01d501ee2498075008e19cc367839d065e01d403e8493001a07c403d40f583e2003423180e7073a0cbc2c083170c0a022c1678a4900720d9203dc46308a2114c150811300f5036e1008882815301f402180a9018b14bc5128a0a815301d4392807d0152083444140a98cbe1abc339807d015202f6068868481531d6403a843b0d9e06bc363839d0932125c4a980c4808701f402180a90a5e20a2054c01900ea010c054820d00fa14e410587590406077421d86cf12fe1c4c04380970932125c062865e815301f4505804380fa010c38d80ad09e2148427a83a90756193436786c7063225fc35185010c9218143578a490cbd010e05e801901520c644bf804300ea1b3c249864d01b603d434280ff0d8e03e41a2853e81ff26042f186450a0103e638986590d3a276407384b281eb0a5c42f40db808600644c080bd0c9a01d4367807d0926003c10888ed0d8e03ac15b83ab05c2217a05ec2070032010c367807506061b1c3ac80c8815301f441480a90a1e1bca054c07500fa124c4aa84530226218400c898100861b3c24b849903ba016c0e780db1342047c10880a901ea)) (q (ReplayFast.packedGroup 6 0x1b3c3878605043a0bd43fa80b90d5d00261d58073001200cc4a3824d08ee051c3af8079028a07ec3f387b0806701cc1d58001001202b400586c709be0d4c07086cf05ba116c018c81d0d5d00261d5838900e60da40e086c706e60024201840506f214741248729010d00261b983ab071201cc1b481c10d8e00244f082530066021a004c3ab06e60e24039836903821b1c1ed84df00120c24253815b010e07e4057815d14fe1914325857f0aa61a8c063865f0d5e00c4339408786a603c404340098e02009c46b807902620e1c00482c2815b0d1436383db09be0d4c0d7853f0bc6191428484d505a501ce1d7842300e608041a98839015a01641028824815b20e429586cf040202b41d78423140214ac290845b0d8e0f6c26f800b02ba00040c08646814b121c40e4087912e149c1a98087012e225c4c9834507b6137c4e386450c92192c2f1857f0c0a154c01f83550522031c1f8828d006219442a6884507ba212201fc3db09be00fc41f87a4807f067c1a283db09be0d4c3d3822d0bc224dc322863f0366193c32b803f0bc6170c0838105052202941aa402b868a191431f86490bc6170c3028357078e1e5c474802b00910106353868b0d4a19a40d2804080f70e8c29b807b034613ba04ac3b3114901d604a824d0a5e006403a4089928e14ac00c84a112f224c40cb82bb058100360068088806720e40fc87290e3221540194005800a27ac4fa40dd8a56006423284a114ae1d2c22982f70992050c0cb40d98a561284399851f06ee25e2053c1a300a5028638c8829041611da04dc09b0cca19ec3418199055d026e07c862100d22252049c6630d961b1434c868901171cb407c85ec808f11b429581ff142e04944b8803d029e004404980470a2a076203ec46514ae05cc0bd4031801a29a42bb803080eb27ec0fe894711ea00ec0e981d5095e131a034c7830eee19aa02fc4670942048c0b340539056017c3e54025841e220a010c0250042101a026c0fb01fa05ba022c1e90dc900c607381f1011201a4045401b813602740ac81570a9d005e4bf80310766254c4fc803100fa11c44bf8953149e01d400c800b008a07e400d83b5113a005c4a440458c9a0114367401b803600c44bf8953149e0ecc2798511009a014c4a481bb07c62244076404d92fe00c403e847100160064032846b0d9a254c52783b300ea133c266801706be0d8414a804d021a06ec10b81630202044c22089630c29006e018807d08e225fc3678953149e0ecc03a801b001619340508045808a1a52050c73101b21c042878127112101f6018897f12a6293c1d984ef0e7e13d40ee820300fa05ac05382a10a1e0dfa03ec97f0062254c1d984f504060824277873f01d900c64a98019006201d403e8389014223bc36381ab0d5d028601886c1014207e44bf807d076e0e2400c803101ba295c29582dd00761b1c357865f0d9a032e31b86a30a4e039c06540e38d9e148c1e781a081bb002c00c807d12fe0edc06e86c700fa0e24367800b003200c403a81a881bb0e2403a84d1099e195c356818d0cd61acc1e78523090e185c2fe861f0826038c0c380dd030502863578695032a05dc101897f00fa0edc1c48019006201d426884cd0d8e19cc32f80610d9a02840d5c00b0d9e06a63268523100a18dc0b241a1890e05920bbc97f00fa0edc00c803102ed01fe34686570d561ab4212869a80fb0064018897f13f201f403f817681871a4434f866f12ca030a0bbc6c70d821abc1c88805083901f600c873f0e6214ac2868177008e01f20bbc1f90e6214440ea88910a56002c290873f13f20064018897f002602d403a82e708ee1b1c36086cf0d5e19cc326865f0256113419783910f0627d41438623051205da03fc3b7009e01fa0cac0310d8105d60ca87370722195a018c03112a5017e4b7888c806325fc0d58719006205d40d481a100be0e8c03a89f902f106ae0ba81a9034201d410186cf00ca03d2018c05f034200c4150897f02ea06a423b871b03ba080c05341a9834205d402f897f074601d426784cd12a623c4103870b00621b3438c82a10a4206a43a0835f079627e4326800b087e183439089e30d4506a64bf83a30f96068c1b141a192fe0e8c00c81a1009e254a0d0c05f034225fa0bac05f12fe05d41a081a180fe254a0bac97f02ea186c4a941758342017c4bf83a30c72254c01882a1014e21ec2328174814f19cc34a807509a6133c26686cd0232110c30a85ab12520712018c97f07460e0c01880a706fd069e270867c80bf254c4bf805f00321b3c1d180d900e61cc4290873f00ea01f449088cb01e901f635786cf0d8e0cbc290895300ea133436685110c9a2244089807c80bf25fc1d1805f12a503661c086fd0e520e0c06c892e80fb01f4305898a83470c1442d8030834325fc07b8952833313841e789c113d219ea0cac3930e6d064e4ae86ae808301044ca418d87de1ab205cc32f0781006e20180b8802f006c00b41898d5e1a8c29486070b7a1052085c10b03e906063398a290d4503d635786a30ce6197c4bf801901e905e6367852112fe197c33986a301da0c0c00c86af01eb1b1c07a832f0c5216fc3e284ff08ad03b634a865f0d82006407641758e7e05ca0b2c32f14da1dda0afca810d2902f60af866880eb116c4bf895300ea1a540b282070efa1c2c38d88830762) (ReplayFast.packedGroup 6 0x27442b3402f804214ac3cd80bb11de12c40028009068a1b1c1ed84df13fe260c0008695034a1b34273856b0abe197c21089270c8a177c2c485a30c1a149c2848357044a19cc27381a5023207a40228793088607241228247062a021404c402b8c9e1b7c3344027800a1b32010c0050d0a260c004819f00421a5427386cc80430d1436383db09be15ac322822301bd00460af86c0800b00440108005100a002436383db0d821a5432f85630d090046002802106a6004406889f908d60efa008c6c709be0044502817a802300841a9800512fa201400486c707b6137c032815d0c8a19242f7860502be1e52002c02100120d141a986c707b6137c002846d0002003c17f8011004e0af439280dd01fe0b8c1ab820711e2210401c837b006a00da013c00508da008400486c7004e0b8c2978722804f009c002850d132d009e002846d08a1003e41b83ab056e0dfc2898296800b0024010802f00d214bc007802b06a600fc38b8203000a12ac25684490f9a009c128838711fe033c4b38276800b080c4fc852f001e00ac03680050f9a1014127845901662352002c2030a5e147c1c38251000901b615f82bd13221e2c28f406981b20944127834712f100fe00086c706a60bfc00484df001602c43ac8695103a195c33e81e3012d00c634d80bd014900be010800f00560374363800b00ca0f6c26f80010eb2057432386cf0e1e01a2015c46b106e0eac15b852b150500860108a45005e00ac038837c805f14bc09c402b900a1b1c010846b077a1f74367852300120f6c26f86c102ba191432485e30bde181408b80a8804300bc1a9802b0d9e14ac250846501b224ec062851f147a00840cb402b80121b1c1ed84df007e20140188109005500fe29184b1075e223c08a8063095a13bc22989550a1e04a403640318962002c36384df08b600c2015c3531032148c21d834507b6137c000815d00ea1a8c01f82c50c9200ac188827f0c0a15b43c88076807f0f6c26f86c10d2a045c0ce800102ba150c32286490bc617bc302803e805f1444017407586a6206434a86c109d2046a018c001006101ae35784150ce5018e236800b02ba18ec035402f80121b1c1ed83530ff624ec01786cf0016148c031820d111e282c40289b508b600040b286ae80c71b1c00487fb127600bc367852300160d141ed84df1356191432386490bde1c3c302806280d7148c03540638a4624ec3fd851b00c601ae22d807280c724ec3fd84ef08a20e241d782a1023a030a017c4a108ca04bc4d2806280130024287806a8013002401782010d8e137c1c2814914ae002c3ac800100df00c4367406b801200bc100806b09561c04037406b805e080400484df00d6093403a8921100e295c005800108b6298c36740758a2201aa039c00100d101ae004802f02a2201410083450d8e0f6c26f83530a3e148429789ab0c3a01bc0ea81d30c8a18fc40c812b0bc6170c1aa806b078a0a2415d883a805f002401787f700be01cc01e852f0a3d01ce1a98009005e0134490836903821b1c02f886105fe021a02fc4ab095a009c227896a809b296c3e680b70e0212ac01ec701057e04841c3402f80121b1c1ed84df06a600f4017804d138a05ec4e3404d807a25f4293806514ea295c0ee86f4805f0d4c004803d068a1b1c1ed86450bc600bc29380650f3a29d433d402f86a60024017803d83fa232c1df846b141500be36383db06a625f440286490c0a10441938009005e1b3c29584650fba0dcc02f83be805f1b1c1ed86490c0a0d4c4be88050f2a10441938413068a137c32285e306ae0d5414485ef00120cbc32f80e701061a6c1b782a108d600f44a240098d8e0f6c26f835300122014017838900e601d41df804d011a148405686450c9218142098795106a197a056c02f011a1484004807506a60efc02686c701470f6c26f89aa811b02340fc802f03ba002403a8353077e01341c486c707b6137c37a852714410236004807506a600bc1df804d09be23d42788471015901d601783bd0d5e00bc1de83890012201436383db09be0d4c03a89df0bda1c8406f4075805e0ef400488050d8e0f6c1a9821700ea1484295852f0d9e1e44300893f007212dc4c94075842e0804111821d0d461a141268715011a09d2039c009140d013629788f500e900be004804d140e00ba026c8cb00670874351402f80661b3c4c18009100a0d14363803311960194461863f09be157c039830d068a0f6c03288c30c7e170c1e3802f078a192430286450bc6191c26f87a506aa035417980a3017e09f4351802b030a15b400f853d093208fc0264073801220141a286c707b600cc46580651186192430286450bde178c45186c1007f0e2c4318281125500ce4cf80090a561cc44c988050d8e0d4c1b987dd101e03c4238897d112e149c01f400983821b1c1b480730012232c01983730a561f7423880bb0e62021a019c0091196137c0198a2b015900ce00488cb00ca01cc1a286c707b60d4c17f86a3006602e4342853f0e761e9a05cc1ff09ea0d1436383db09be087446186450bc60d5c01c81f50216050437e8891133a1c0412982b912d900ce00488cb00ca01cc23b873f006502b6351821d0fd100ce34283450d8e0f6c29f85e90aa6264c22b4009801214bc295852107560e2403986c707b6137c4c1800102ba002c32386490d46))) (q (q (ReplayFast.packedGroup 6 0x4441e7807b08da116c0258065008e008c01586a701ea018a011c07b08da18e403583a308b6012c02384f302f2008c018407b80060444517807d00f6081c38d897f0d3a19644db8a2d01d101f651781f90e36013203dca2f0096011c31c806b10521c6c015807b00631a9c088800b006101ee023804b017a05e2015c63900d604441e7869500ca087401184cd09a2005c01589230c9e244c318402b8b7616e42d285f30ef220b41e2402382220f3c31c869500ca006431a802b0046163a035c003003226dc19e404b81ba011e522846b008e20dc18187990a4201aa023ca450006010c35a8627101607e40764043822200641b4804312fe0c64001804b0d3a1af44d7821d006e1914324864b0b4a18142a982610d5229144e580471421010e021806d82d2261c11c40438222010c1c9865e80870444036892103f229d4313800b00861954367864f0cae0f3c24440438016044435186730d9e1abc021841480db04441f783690839007e0d2821d090e0f3c00f850680d707e403e405d92b60374006405988ca0222023c1ff008e0522029c6cd00a61a04355865b073a039c00c8965100a149c438405387de13940298391054e0164066865080b3039c1c885270f65014e1f7867d0cae08641c980e7034e0f3c29387a480531b3400980190052034c02986650d0619f432883cf015500a6006801900b200a2029c00d003203ac310800b00d61b1a016c013003206c40fc800d005211dc38d4021831608742fc400d80061ae43668021001a0da40fc801b0d29003605783690032264c4a9800d0d061a1c00d852b0e121a5438c8645040201742bf888d00b600b2006c00d004314ac38c400d86d2003434a801b0d99003607c857d0d460064100805d111a016c36386730cbe0034357401b804200640d281c10d8201b4005807b0cd61ab43598523079e121c029852f0d3608f410e89e30c8e18fc30c85550e9e28d400d821480a70e8c38c8829115a081c02981a300a901ee036807b0a5e0282029c3a306c220ac047805280f701b400c80650d461b1c1e7800b0c9a01ec22e86ce80f7278c323870f0eee1b3a036c3a30fba11cc3394021803200841f6807b0a5e201408c84e7034a0e8c379895f105221fc02d82a108b6072403685a70016214a03dc02107da0464099801909ce070440283a30de6257c02d82a100da002c50684450c2a183c2d5862313ce086c3ed89d280db046409984e7034a14ac43f898313fe04b2010c1110d820e8c09981c100da01ec29580210d4501ee23b890d0d4501b63ea852700da168a03bc69f027a1a9435386550d360d2c40b40758bda2532038c1610d8500863e4802080531c4c18c800300521aea036c001005d01a605e869b0d4e19541ce81a080cf193c396866e800f0e8c00340618822104c19788bc808b17fc022404b92fe05ec0a984e2800b1a7433f81df0eda039400287f1009615d403340498182090c048401180221b1a022c6a30d82227c357403f87121b1c32f86c10d9a032c3574035819e03ca017c7210be60f3c3d484d1002e0f12016c67b0cca194433e800d873a0032014c69d0cda1af435b86a9074a1962013c3cd0d7100160168004804301ec029401f8c8a18fc2aa85c3078e0f1404e809f002e0bb4175856b0872084a00ac6b900070064001400980c21b32002c029038d000e00180270d9d000e00286cd0d8e000c47c86ae800700bc01083ab13f21a8c26f86c707b60d14291821d0a0a19142f1864b0aa61634010802f075627e4001872b004e0014004801506ae00e422b86cd0d2a263c339820908be079408c8137037d005629183db09be1414325855308161a544c7867303ca098a001c6c70a4600840d783db09be00541c48397073227e40018491091e26ac1a286450c7e178c2e183c5078e215c04f85470ab615cc2e3804901920d62001c021002a0e244fc86c70732148c00483db06a6000c17f86530caa1cac077864e80070d1436383db06a6135431f85c3078e027404f88570c8e1c3c32285e30a46137c162801507320e5c1c4802f004206bc517845b003e000c26f83db0a46007c178832d06b2250c25c804902da15c200fc30b0626250a001c021005e28bc22d86c706a6135432386190c8a178c4fc8523035e0014004834507b6137c0018359009215b42b9856f003e151c0bf82250fca00d400e86b0806b221c35186cd0d2a16d433940158d8e148c017802700420014004834507b6137c00a80d113f2002c22d83ab03421a3435881a509ce121c2188926802b1b1c291834507b6137c01a879108220354196803f0c8a191c31f85e30c32170c1aa83c5078e215c04f809d000709f414980030b8a172400f8015093205542488482807f1b1c29180a2806b137c4ea85fe805f009c36386cf0a4600d43638009000a0084402897b035e1a8c366802f0d8100d636380050042009c40286cf07b627e401a83bd0d821b3445386ae806b00844fc852f0d8e0024002897b06a60efc51186c10d2a1b340d2865f0ce618f40af4027804214ac01387cf100a11c406883530b0e25f447781af000a00241a286c707b6137c01a8645006e1a7c34586550ee210c435240378a4e163a01ac63912f60d4c2d285ef029621d4462802f88620d32013c353005e2064004800512f6201401389830d2a0d1426f86c1034a) (ReplayFast.packedGroup 6 0x761d1800d058e00142978909119620a40538054802f14bc002400d801a0052009c00503fa075401a87b0801b003435786c1000a0f4436783b3000a14bc50f867307660014465869507a227e4316852f10161f040ee86cd09ce260c00584ef08b600643c981190c1a185439085ab0d8e072402d86ff05a221b41e585230c6500360888005001a1abc1d988ca801b00344848004801b1abc1d9800507a210241b489f9079e024c29186330c8a17bc0af40058d460034002400f80361b0a006c0170d2a13a41a5811107de00343678529003d0016360800d00ca007400780170d2a139c1b480130222006418c8003132628cc4db867f0d3a191432581df11f616942a982410009003e366800d0d9e008c007800d0eb20074007800d00420442011c01d002e2284030401d8d46003c1b480170d2a007421d801a803b00b40118673022200c429480170d2a003c1e788fb007200740034023801a1b3c00b86950432003c006811100160622007c16b0d9a003400786cf0d46005c34a81110a52004c4c98914801f009c1b48013002e18b434a800d0222003c032800313260f3c38486450c9616742d28553004626dc35d867f0d3a139c0ef81b500920012011c111004e0034032801313261c2432585530c8a16942ce8475001e0eac00b862d0d2a006404a802503ba1da449286fb09ce1a8c0da8103047a23ac2d087fd0072044c02d817d06c6053437f40178006005c0068013022200640148031006e19fc4d7869d0d76067c10c8151124226f401185ba806f005c01b87f700be257c379803d0a3e0afc15e8079133a066c50a813b09d6285a01bc6cd00530034367802908ba004c0068033822219340058953103900a635c8193002610ec4a98993001a019408880190e12192c2a9802908ae005c00c80db01a60b643a84029802e0034009869b00521aca018c00d0d9d005e00b80148047167437b40178026005c4ae8023006219f4009800d0d02006408f89fd008d00c600686cf002e257408883cf01f20112017c0191009008e00b89210d9900764c386cc802f005c01180db0d461b3400c8805001a1b3c01386c102220f3c01b863f0b86191c387864508b60d2c2728857078e027404f802d033e15ac21984350a8a150400e83df120a156a016c0130d09009e009895280471a8c00986850ce6003432f86cf0222086401180f90b71005e00680130222006400b861d101614844c983cf14b218ca00bc01708b6009a015c02b007e196a013c00d0016004c00c86cf00ca193404d4017801a004c088801901b6009c29086cf100a0f3c005801700d2142c015c3910099009e06d84ef0712005a011c5290b61005e006800b022200643678065100a0f3c015400d801a119429580170046003423287dd0006009c34a806109d2280a011c00d14ae077408883cf0006004c00c80230cfe138c34e80f90a9a168c2dc80270d2a01843e987fd041e04d43364027801a295c08883cf040201440b580dc804700342958465002f256c414801706e6016200bc019001a11942958829100a043c3ee83890839003600a895b001a0e8c1db80130222014c351400d82220f3c295801512b6004c4c987dd12a611cc0068017000214241d38644802f004c08886a31022014a009c1110032008c00b8209004e015c009800309c625fc18c86bb0d521a742c786450bde253435a83410019009e00b802700860052013c1110026009c0118013002e1b3c00c802d145e000c018402d88b61b3c0888013004325fc005864d000620743544013802e006405a83b7009e004a00bc023022200cc0108207005a00bc0058983002a1c6c032864d08b61a8c1e789e30c8e1864240801700dd00be4778020805b00b401080330046044400c88ef00ee20141e7864d005e17fc31087f501ce104c1c9803f873a1aaa016c0210a421f4403240218066008c0888019004200340168695034a00fc02080710d49010600c8111004600cc010800d005a1a540d2803f12f60f3c028880500360d2c02581750bf617b41e2801705f500fe2938a4b08622932016c021004600cc00c800d0a5600fc398402180461b3401180030066283426d80410d9e04441e7803300460064010802d00ee1aac33780ab0cb5008608883cf00ca00cc1b483ef0042206c026c3930cad010608883cf00ca006434a801b06d20fbc03f881b148d00ce01186cd0006044400c8041009a1ae41d987310e7e1484238864d079e00cc52c8506809b293c35c4041804600640208207149e1cac0c78659071229cc2c28322808319cc020897f12b61a540118983001601343c9845f0d9d013630a85ab1461010649486390d2a069401181110dca168c390806b009a0f3c02e8037008101860358003145901464bf80190006138c34e858f0c921814088865901ce25f44028412809b044400c880512b60f3c0328a470b960d2c02585fb0c8a0f1400b89aa80971a5408885a50bde052c033872d0faa1952010c111079e006440280470d66195c34d866b00c221bc010404782220f3c40d86ce808701441db82091106006405a82db113606fc4a5836680631aec34e85850f5500ae015862500c100ae3ac80728047010c3608047003201ec2368013004607e40d8804d0fee0e8c38c837f0a221f82011c04700f611b400980030032008c05a86b88047)) (q (ReplayFast.packedGroup 4 0x14000801511a2080c297890913f21c6432e884d100a148c1e7881a800f020421d8005000200544688203001a0b1c003852f01a2006c38c86950cde261412681450ff2004a003c111079e0014000801511a20da44028003001a1b3c4e4881a80070014000820314ae005400682c702e214dc3e8870501ee234401d869512f6000c1a5865f001219ca001c005002a0034163800102e203dc46887050a6e1f4401d86950406295c0074001802a000c00287250d0a001c001800508ca28fc29b810f0e3a000407c85ed0021001e367800d058e1d640194001801a0b1c002800307461efc00c895312121c9446587c1000e000400587590c5a077401c89c9001a22dc4cd881d0d05000e00186b9000a242400e81110812007c01080270d2a008c34386c301161982011c01d022210240028909003e0084013897b0d2a289c00682c700360d2c4a685ed01f204fc33240218222148c204802101ad007e08883cf003a1024402800d058e0014484802b004a009c00f8021065e206c0114027800a251c1b9803a804b007400682c70d2a003c00e897b0d2a04441e78409100a0014484800d058e0d2c0ba85ed0bde1c8407c86010daa098409f8093144e1992011c8670d01008600686890d8a03e403a401f82220f3c00686870d861b4407c85ff04c1) (q (ReplayFast.packedGroup 1 0x1d640714007800e1b32002c0050002064400a4009802a00140008191005d001e001800d058e10ec003813308ee00140688000800f001c00680030d9e) (ReplayFast.packedGroup 0 0x1c0008017132e000400a800700da001400682c7022200ac001800b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835083 : (runProg 6 (evenMask 217) (s1835083,get4 s1835083 0) p1835083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h50 h60 h63 h114 h122 h123 h125
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u127 := (R (R (R Z4152 u50 50) u63 63) u114 114)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4083 u50 50) u93 93) u114 114)
  have u45 := (R (R (R Z4133 u50 50) u109 109) u114 114)
  have u53 := (R (R (R Z4148 u50 50) u114 114) u117 117)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s1835083 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u124 Z1411 124),(R u127 Z2418 127),Z3760⟩,⟨Z527,(R u1 Z1656 1),(R (R u53 Z2721 53) u61 61),Z4053⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1946 70),(R u62 (R Z3179 u61 61) 62),(R (R Z840 u89 89) u113 113)⟩,⟨Z1168,(R (R Z2219 u105 105) u123 123),Z3437,Z1168⟩⟩,⟨⟨(R u71 Z311 71),(R u29 Z1487 29),Z2470,Z3827⟩,⟨Z633,Z1746,(R u127 Z2837 127),Z4094⟩,⟨Z929,(R u71 Z2003 71),Z3264,Z929⟩,⟨(R u57 Z1225 57),Z2251,Z3572,(R u57 Z1225 57)⟩⟩,⟨⟨Z433,(R u29 Z1537 29),Z2616,Z3874⟩,⟨(R u7 Z691 7),(R Z1794 u67 67),Z2906,(R (R Z4125 u50 50) u114 114)⟩,⟨Z981,(R Z2061 u72 72),Z3319,Z981⟩,⟨Z1322,(R u45 Z2278 45),Z3619,Z1322⟩⟩,⟨⟨Z484,Z1612,Z2657,Z4026⟩,⟨Z751,Z1849,(R u62 (R u57 Z2953 57) 62),Z751⟩,⟨(R u6 Z1077 6),(R (R Z2166 u105 105) u122 122),Z3382,(R u6 Z1077 6)⟩,⟨Z1377,(R u62 Z2345 62),Z3708,Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z1417 124),Z2435,Z3764⟩,⟨Z552,Z1693,(R u53 Z2756 53),Z4059⟩,⟨(R (R Z868 u2 2) u50 50),Z1958,(R u62 (R Z3183 u61 61) 62),(R (R Z868 u2 2) u50 50)⟩,⟨Z1178,Z2223,Z3508,Z1178⟩⟩,⟨⟨(R u1 Z370 1),Z1492,Z2484,Z3831⟩,⟨(R u6 Z647 6),Z1763,(R u127 Z2841 127),Z4102⟩,⟨Z937,Z2016,Z3284,Z937⟩,⟨(R u57 Z1232 57),(R u124 Z2255 124),Z3578,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z442 u2 2),Z1565,Z2626,Z3878⟩,⟨(R u7 Z701 7),Z1800,Z2910,Z4141⟩,⟨Z993,(R u57 Z2074 57),Z3328,Z993⟩,⟨Z1346,(R (R u45 Z2301 45) u61 61),Z3641,Z1346⟩⟩,⟨⟨(R Z500 u3 3),Z1619,Z2680,Z4035⟩,⟨(R Z760 u8 8),(R u53 (R u45 Z1860 45) 53),(R u57 Z3015 57),(R Z760 u8 8)⟩,⟨(R u70 Z1100 70),Z2170,Z3390,(R u70 Z1100 70)⟩,⟨Z1383,(R (R Z2378 u109 109) u126 126),Z3715,Z1383⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1422,Z2456,Z3789⟩,⟨Z557,Z1704,(R u62 Z2768 62),Z4067⟩,⟨(R (R Z896 u66 66) u114 114),(R u7 Z1971 7),(R u127 (R u125 Z3241 125) 127),(R (R Z896 u66 66) u114 114)⟩,⟨Z1198,Z2228,Z3514,Z1198⟩⟩,⟨⟨Z391,(R u62 Z1497 62),(R u57 (R u53 Z2499 53) 57),Z3839⟩,⟨(R u70 Z670 70),Z1775,Z2859,Z4107⟩,⟨(R Z947 u67 67),(R Z2035 u8 8),(R u127 Z3298 127),(R Z947 u67 67)⟩,⟨Z1275,(R u124 Z2261 124),Z3593,Z1275⟩⟩,⟨⟨Z463,(R u127 Z1570 127),(R (R Z2641 u113 113) u123 123),Z4016⟩,⟨(R u71 Z720 71),Z1828,(R u57 Z2917 57),Z4154⟩,⟨Z1002,(R u57 (R u45 Z2083 45) 57),Z3337,Z1002⟩,⟨Z1365,(R u45 Z2333 45),Z3652,Z1365⟩⟩,⟨⟨Z507,Z1629,(R u124 Z2690 124),Z4040⟩,⟨(R Z786 u72 72),(R u6 Z1912 6),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z786 u72 72)⟩,⟨(R u71 Z1142 71),Z2193,Z3415,(R u71 Z1142 71)⟩,⟨Z1392,(R u45 Z2384 45),Z3721,Z1392⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u29 Z1482 29),Z2465,Z3803⟩,⟨Z579,(R (R Z1742 u66 66) u114 114),(R u53 Z2810 53),Z4073⟩,⟨Z907,(R u71 Z1988 71),(R u127 (R u125 Z3251 125) 127),Z907⟩,⟨(R Z1212 u72 72),Z2236,Z3563,(R Z1212 u72 72)⟩⟩,⟨⟨Z421,(R (R Z1531 u93 93) u126 126),(R u57 (R u53 Z2506 53) 57),Z3861⟩,⟨(R u70 Z677 70),Z1783,Z2885,(R (R Z4116 u50 50) u114 114)⟩,⟨Z975,Z2051,(R u124 Z3309 124),Z975⟩,⟨Z1294,(R u124 Z2266 124),Z3615,Z1294⟩⟩,⟨⟨(R Z472 u66 66),Z1587,(R (R Z2646 u113 113) u123 123),Z4021⟩,⟨(R u71 Z732 71),Z1835,(R u57 Z2927 57),(R u71 Z732 71)⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2142,Z3373,(R u53 (R u29 Z1019 29) 53)⟩,⟨(R Z1373 u123 123),(R u62 (R u45 Z2337 45) 62),Z3658,(R Z1373 u123 123)⟩⟩,⟨⟨Z519,Z1639,(R u53 Z2703 53),Z4048⟩,⟨(R u1 Z798 1),Z1926,(R u124 (R Z3104 u122 122) 124),(R u1 Z798 1)⟩,⟨(R u71 Z1155 71),Z2203,Z3427,(R u71 Z1155 71)⟩,⟨(R u124 Z1405 124),Z2413,Z3735,(R u124 Z1405 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u124 Z1414 124),(R u127 Z2425 127),Z3761⟩,⟨Z528,(R u65 Z1670 65),(R (R u53 Z2722 53) u61 61),Z4055⟩,⟨Z845,(R u70 Z1947 70),(R u62 (R Z3180 u61 61) 62),Z845⟩,⟨Z1170,(R (R Z2220 u105 105) u123 123),Z3439,Z1170⟩⟩,⟨⟨(R u71 Z312 71),(R u62 (R u29 Z1488 29) 62),Z2477,Z3828⟩,⟨(R u6 Z635 6),Z1749,Z2838,(R (R Z4095 u50 50) u114 114)⟩,⟨Z931,(R u71 Z2004 71),(R u62 Z3278 62),Z931⟩,⟨(R u57 Z1226 57),(R u124 Z2252 124),Z3574,(R u57 Z1226 57)⟩⟩,⟨⟨Z434,Z1540,Z2618,Z3875⟩,⟨(R u7 Z694 7),(R Z1795 u67 67),Z2907,Z4126⟩,⟨Z982,(R u57 Z2067 57),Z3320,Z982⟩,⟨Z1343,(R u45 Z2281 45),Z3620,Z1343⟩⟩,⟨⟨Z490,Z1613,Z2666,Z4028⟩,⟨Z752,Z1850,(R u57 Z2956 57),Z752⟩,⟨(R u70 Z1091 70),(R (R Z2167 u105 105) u122 122),Z3384,(R u70 Z1091 70)⟩,⟨Z1378,(R u62 Z2346 62),Z3710,Z1378⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u124 Z1419 124),Z2442,Z3784⟩,⟨Z553,Z1694,(R u62 (R u53 Z2761 53) 62),Z4064⟩,⟨Z873,(R u7 Z1962 7),(R u62 Z3184 62),Z873⟩,⟨Z1181,Z2224,Z3509,Z1181⟩⟩,⟨⟨(R u1 Z373 1),Z1493,Z2485,Z3833⟩,⟨(R u6 Z650 6),(R Z1769 u3 3),(R u127 Z2849 127),Z4103⟩,⟨Z939,Z2019,(R u127 (R u124 Z3295 124) 127),Z939⟩,⟨(R u57 (R u29 Z1234 29) 57),(R u124 Z2257 124),Z3579,(R u57 (R u29 Z1234 29) 57)⟩⟩,⟨⟨(R Z443 u2 2),Z1566,Z2627,Z3879⟩,⟨(R u7 Z704 7),Z1823,Z2911,Z4143⟩,⟨Z994,(R u57 (R u45 Z2076 45) 57),Z3331,Z994⟩,⟨Z1347,Z2329,Z3642,Z1347⟩⟩,⟨⟨Z503,Z1620,(R u124 Z2681 124),Z4036⟩,⟨Z768,(R u53 (R u45 Z1866 45) 53),(R u124 Z3096 124),Z768⟩,⟨(R u70 Z1102 70),Z2188,Z3408,(R u70 Z1102 70)⟩,⟨Z1386,(R (R Z2379 u109 109) u126 126),Z3716,Z1386⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R u29 Z1450 29) u61 61),Z2458,Z3791⟩,⟨Z562,(R (R Z1716 u2 2) u50 50),Z2806,Z4069⟩,⟨Z898,(R u7 Z1974 7),(R u127 Z3245 127),Z898⟩,⟨Z1204,Z2230,Z3515,Z1204⟩⟩,⟨⟨(R u65 Z396 65),(R u62 Z1500 62),(R u57 Z2502 57),Z3840⟩,⟨(R u70 Z673 70),Z1777,Z2880,Z4109⟩,⟨Z951,Z2039,(R u127 Z3299 127),Z951⟩,⟨Z1291,(R u124 Z2263 124),Z3596,Z1291⟩⟩,⟨⟨Z466,(R u127 Z1578 127),(R (R Z2642 u113 113) u123 123),Z4017⟩,⟨(R u71 Z721 71),Z1829,(R u57 Z2918 57),(R u71 Z721 71)⟩,⟨Z1003,Z2117,Z3339,Z1003⟩,⟨(R (R Z1370 u89 89) u123 123),(R u45 Z2334 45),Z3653,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z510,Z1635,(R u124 Z2691 124),(R (R Z4041 u50 50) u114 114)⟩,⟨(R Z787 u72 72),(R u6 Z1918 6),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z787 u72 72)⟩,⟨(R u71 Z1144 71),Z2194,Z3417,(R u71 Z1144 71)⟩,⟨Z1402,(R u45 Z2386 45),Z3722,Z1402⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u29 Z1483 29),Z2466,Z3806⟩,⟨(R u45 (R u29 Z590 29) 45),(R (R Z1743 u66 66) u114 114),Z2812,Z4090⟩,⟨Z913,(R u71 Z1991 71),(R u127 (R u125 Z3252 125) 127),Z913⟩,⟨(R Z1213 u72 72),Z2238,Z3564,(R Z1213 u72 72)⟩⟩,⟨⟨Z424,Z1534,Z2594,Z3866⟩,⟨(R u70 Z679 70),Z1784,Z2891,Z4117⟩,⟨Z976,Z2054,Z3310,Z976⟩,⟨(R (R Z1317 u89 89) u122 122),(R u124 Z2268 124),Z3616,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z474,Z1595,Z2647,Z4022⟩,⟨Z739,Z1841,(R u57 Z2928 57),Z739⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2156,Z3375,(R u53 (R u29 Z1022 29) 53)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u62 Z2341 62),Z3675,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R Z521 u67 67),(R u1 Z1644 1),(R u53 Z2706 53),Z4050⟩,⟨(R u1 Z806 1),(R u70 Z1935 70),(R u62 Z3169 62),(R u1 Z806 1)⟩,⟨(R u71 Z1156 71),Z2205,Z3432,(R u71 Z1156 71)⟩,⟨Z1406,(R u127 Z2414 127),Z3737,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1415,(R u127 Z2427 127),Z3762⟩,⟨Z529,(R u65 Z1673 65),Z2753,(R (R Z4056 u50 50) u114 114)⟩,⟨Z847,(R u70 Z1949 70),(R u62 (R Z3181 u61 61) 62),Z847⟩,⟨Z1172,(R Z2221 u123 123),Z3469,Z1172⟩⟩,⟨⟨(R u71 Z313 71),(R u62 (R u29 Z1490 29) 62),Z2479,Z3829⟩,⟨(R u6 Z638 6),Z1752,Z2839,Z4096⟩,⟨Z933,Z2005,(R u62 Z3279 62),Z933⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2253,Z3575,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨Z437,(R u29 Z1545 29),Z2619,Z3876⟩,⟨(R u7 Z695 7),(R Z1798 u67 67),Z2908,Z4128⟩,⟨Z984,(R u57 (R u45 Z2070 45) 57),Z3321,Z984⟩,⟨Z1344,(R (R u45 Z2297 45) u61 61),Z3632,Z1344⟩⟩,⟨⟨(R Z495 u3 3),Z1616,(R u124 Z2678 124),Z4032⟩,⟨Z755,Z1851,(R u57 Z3013 57),Z755⟩,⟨(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),Z3385,(R u70 Z1095 70)⟩,⟨Z1380,Z2366,Z3712,Z1380⟩⟩⟩,⟨⟨⟨Z161,(R u124 Z1420 124),Z2443,Z3786⟩,⟨Z554,Z1695,(R u62 (R u53 Z2762 53) 62),Z4065⟩,⟨Z876,(R u7 Z1965 7),(R u127 (R u125 Z3239 125) 127),Z876⟩,⟨(R Z1187 u8 8),Z2225,Z3510,(R Z1187 u8 8)⟩⟩,⟨⟨(R u1 Z376 1),(R u62 Z1494 62),Z2486,Z3835⟩,⟨(R u70 Z664 70),(R Z1772 u3 3),(R u127 Z2850 127),Z4105⟩,⟨Z942,Z2025,(R u127 (R u124 Z3296 124) 127),Z942⟩,⟨(R u57 (R u29 Z1235 29) 57),Z2258,Z3589,(R u57 (R u29 Z1235 29) 57)⟩⟩,⟨⟨Z457,(R u127 Z1567 127),Z2630,Z3881⟩,⟨(R u7 Z706 7),Z1824,(R u57 Z2914 57),(R (R Z4147 u50 50) u114 114)⟩,⟨Z1000,(R u57 Z2078 57),Z3333,Z1000⟩,⟨Z1353,(R u45 Z2330 45),Z3645,Z1353⟩⟩,⟨⟨Z504,Z1622,(R u124 Z2682 124),Z4037⟩,⟨Z775,(R u53 (R u45 Z1869 45) 53),(R u124 Z3098 124),Z775⟩,⟨(R u7 Z1120 7),Z2191,Z3412,(R u7 Z1120 7)⟩,⟨Z1387,Z2382,Z3718,Z1387⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u29 Z1451 29) u61 61),Z2460,Z3792⟩,⟨Z577,Z1721,(R u53 Z2807 53),(R (R Z4070 u50 50) u114 114)⟩,⟨Z902,(R u7 Z1977 7),(R u127 Z3246 127),Z902⟩,⟨Z1207,Z2232,Z3540,Z1207⟩⟩,⟨⟨(R u65 Z399 65),Z1518,(R u57 Z2503 57),Z3841⟩,⟨(R u70 Z674 70),Z1778,Z2881,Z4113⟩,⟨Z952,Z2043,(R u124 Z3307 124),Z952⟩,⟨Z1292,Z2264,Z3613,Z1292⟩⟩,⟨⟨(R Z468 u66 66),(R u127 Z1579 127),(R (R Z2644 u113 113) u123 123),Z4019⟩,⟨(R u71 Z729 71),Z1830,(R u57 Z2922 57),(R u71 Z729 71)⟩,⟨(R u53 Z1008 53),Z2138,Z3341,(R u53 Z1008 53)⟩,⟨(R (R Z1371 u89 89) u123 123),(R u62 (R u45 Z2335 45) 62),Z3654,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z512,Z1636,(R u124 Z2693 124),Z4042⟩,⟨(R Z789 u72 72),(R u6 Z1923 6),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z789 u72 72)⟩,⟨(R u71 Z1146 71),Z2195,Z3424,(R u71 Z1146 71)⟩,⟨Z1403,(R u45 Z2393 45),Z3724,Z1403⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u62 (R u29 Z1485 29) 62),Z2468,Z3823⟩,⟨(R u45 (R u29 Z596 29) 45),(R (R Z1744 u66 66) u114 114),Z2813,Z4091⟩,⟨Z916,(R u71 Z1993 71),(R u127 (R u125 Z3253 125) 127),Z916⟩,⟨(R u57 Z1220 57),Z2241,Z3566,(R u57 Z1220 57)⟩⟩,⟨⟨Z425,(R u29 Z1535 29),Z2613,Z3868⟩,⟨Z686,Z1786,Z2892,Z4119⟩,⟨Z977,(R Z2059 u72 72),Z3317,Z977⟩,⟨(R (R Z1318 u89 89) u122 122),(R u124 Z2269 124),Z3617,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z478,Z1609,Z2653,Z4024⟩,⟨Z746,Z1846,(R (R u57 Z2929 57) u61 61),Z746⟩,⟨(R u6 Z1063 6),Z2158,Z3376,(R u6 Z1063 6)⟩,⟨Z1375,Z2342,Z3696,Z1375⟩⟩,⟨⟨(R Z522 u67 67),(R u1 Z1647 1),(R u53 Z2712 53),Z4051⟩,⟨(R u1 Z809 1),(R u70 Z1938 70),(R u62 Z3172 62),(R u1 Z809 1)⟩,⟨Z1163,Z2214,Z3433,Z1163⟩,⟨(R u124 Z1408 124),Z2415,Z3758,(R u124 Z1408 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u124 Z1416 124),(R Z2430 u109 109),Z3763⟩,⟨Z551,(R (R Z1687 u105 105) u113 113),(R u62 (R u53 Z2755 53) 62),Z4057⟩,⟨Z856,Z1952,(R u62 (R Z3182 u61 61) 62),Z856⟩,⟨Z1176,(R (R Z2222 u105 105) u123 123),Z3491,Z1176⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u62 (R u29 Z1491 29) 62),Z2482,Z3830⟩,⟨(R u6 Z644 6),Z1754,(R u127 Z2840 127),Z4098⟩,⟨Z935,Z2011,(R u62 Z3280 62),Z935⟩,⟨(R u57 Z1231 57),Z2254,Z3577,(R u57 Z1231 57)⟩⟩,⟨⟨Z440,(R u29 Z1546 29),Z2620,Z3877⟩,⟨(R u7 Z700 7),Z1799,Z2909,(R (R Z4140 u50 50) u114 114)⟩,⟨Z986,(R u57 Z2072 57),Z3327,Z986⟩,⟨Z1345,(R (R u45 Z2299 45) u61 61),Z3635,Z1345⟩⟩,⟨⟨(R Z496 u3 3),Z1617,Z2679,Z4033⟩,⟨Z758,Z1852,(R u57 Z3014 57),Z758⟩,⟨(R u70 Z1099 70),(R Z2169 u122 122),Z3386,(R u70 Z1099 70)⟩,⟨Z1381,(R (R Z2376 u109 109) u126 126),Z3713,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u124 Z1421 124),Z2445,Z3787⟩,⟨Z556,Z1698,(R u62 Z2767 62),Z4066⟩,⟨(R (R Z894 u66 66) u114 114),(R u7 Z1967 7),(R u127 (R u125 Z3240 125) 127),(R (R Z894 u66 66) u114 114)⟩,⟨Z1196,Z2227,Z3512,Z1196⟩⟩,⟨⟨(R u1 Z385 1),(R u62 Z1496 62),Z2487,Z3837⟩,⟨(R u70 Z667 70),Z1774,(R Z2855 u117 117),(R (R Z4106 u50 50) u114 114)⟩,⟨(R Z945 u67 67),Z2028,(R u127 (R u124 Z3297 124) 127),(R Z945 u67 67)⟩,⟨Z1269,(R u124 Z2259 124),Z3591,Z1269⟩⟩,⟨⟨Z460,(R u127 Z1569 127),Z2639,Z4015⟩,⟨(R u71 Z717 71),Z1825,(R u57 Z2916 57),(R (R Z4149 u50 50) u114 114)⟩,⟨Z1001,(R u57 (R u45 Z2081 45) 57),Z3335,Z1001⟩,⟨Z1356,(R u62 (R u45 Z2332 45) 62),Z3651,Z1356⟩⟩,⟨⟨Z506,Z1626,Z2683,Z4038⟩,⟨Z781,(R (R (R Z1904 u69 69) u109 109) u117 117),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z781⟩,⟨Z1132,Z2192,Z3413,Z1132⟩,⟨Z1389,(R u45 Z2383 45),Z3719,Z1389⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1481,Z2461,Z3801⟩,⟨Z578,Z1730,(R u53 Z2809 53),Z4071⟩,⟨Z905,(R u7 Z1978 7),(R u127 Z3247 127),Z905⟩,⟨(R Z1210 u72 72),Z2234,Z3545,(R Z1210 u72 72)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1519,(R u57 (R u53 Z2505 53) 57),Z3854⟩,⟨(R u70 Z676 70),Z1780,Z2884,Z4115⟩,⟨Z973,Z2045,(R u124 Z3308 124),Z973⟩,⟨Z1293,(R u124 Z2265 124),Z3614,Z1293⟩⟩,⟨⟨(R Z469 u66 66),(R Z1581 u93 93),(R Z2645 u123 123),Z4020⟩,⟨(R u71 Z730 71),Z1832,(R u57 Z2926 57),(R u71 Z730 71)⟩,⟨(R u53 (R u29 Z1013 29) 53),Z2140,Z3372,(R u53 (R u29 Z1013 29) 53)⟩,⟨(R (R Z1372 u89 89) u123 123),(R u45 Z2336 45),Z3656,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z516,Z1638,(R Z2696 u114 114),Z4044⟩,⟨Z792,(R u6 Z1924 6),(R u124 (R Z3103 u123 123) 124),Z792⟩,⟨(R u71 Z1153 71),Z2201,Z3425,(R u71 Z1153 71)⟩,⟨Z1404,(R u45 Z2395 45),Z3733,Z1404⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u29 Z1486 29),Z2469,Z3826⟩,⟨(R u45 (R u29 Z599 29) 45),(R (R Z1745 u66 66) u114 114),(R u53 Z2819 53),Z4092⟩,⟨Z928,(R u71 Z2002 71),(R u127 (R Z3262 u123 123) 127),Z928⟩,⟨(R u57 (R u29 Z1223 29) 57),Z2250,Z3569,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨Z431,(R u29 Z1536 29),Z2615,Z3873⟩,⟨(R u7 Z688 7),Z1789,Z2895,Z4124⟩,⟨Z978,(R Z2060 u72 72),Z3318,Z978⟩,⟨(R (R Z1319 u89 89) u122 122),Z2271,Z3618,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z481,Z1610,Z2654,(R (R Z4025 u50 50) u114 114)⟩,⟨Z749,Z1848,(R u62 (R u57 Z2952 57) 62),Z749⟩,⟨(R u6 Z1076 6),(R (R Z2164 u105 105) u122 122),Z3380,(R u6 Z1076 6)⟩,⟨Z1376,(R u62 Z2343 62),Z3707,Z1376⟩⟩,⟨⟨(R Z526 u67 67),(R u1 Z1653 1),(R u53 Z2716 53),Z4052⟩,⟨(R u65 Z821 65),(R u70 Z1944 70),(R u62 Z3176 62),(R u65 Z821 65)⟩,⟨Z1167,(R (R Z2217 u105 105) u123 123),Z3434,Z1167⟩,⟨(R u124 Z1410 124),(R u127 Z2416 127),Z3759,(R u124 Z1410 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835083 ok1835083)
