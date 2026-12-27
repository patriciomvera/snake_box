import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2460099 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080701492) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064422562) (lf 1646665) (lf 66527500509225)) (node (node (lf 663569) (lf 100065759117336) (lf 663569) (lf 663569)) (lf 1499191) (lf 16040714439) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576596) (lf 119859250413626) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637226) (lf 53332287234073) (lf 2089143)) (node (node (lf 95119098552483) (lf 16912449632) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751483038) (lf 140202699612367) (lf 3219847))) (node (node (node (lf 1220741) (lf 15435874311) (lf 1220741) (lf 1220741)) (lf 3288719399) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 83418980732527781374738436) (lf 100066832859176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524279136309) (lf 6107619411) (lf 140203907735759)) (node (node (lf 102815008776339) (lf 128655746220096) (lf 102815008776339) (lf 102815008776339)) (lf 95509714830349899919622172) (lf 1117012018962432152) (lf 8523833451)) (node (node (lf 56627600613411) (lf 139653681234026) (lf 56627600613411) (lf 56627600613411)) (lf 869299194036617376) (lf 57731139018789) (lf 3277079))) (node (node (node (lf 110512261243017) (lf 12080021521) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 30238650343447) (lf 102266661453876) (lf 30238650343447) (lf 30238650343447)) (lf 66524279021593) (lf 120960776315028) (lf 1085498367919587536)) (node (node (lf 12684861589) (lf 117661971955796) (lf 12684861589) (lf 12684861589)) (lf 139100905971869) (lf 68725987057755) (lf 2089087)) (node (lf 1384489) (lf 117111478853827) (lf 1062977070777794724) (lf 1187973))) (node (node (node (lf 385041) (lf 15301640209) (lf 385041) (lf 385041)) (lf 3959873587) (lf 14832738501) (lf 139104127639781)) (node (node (lf 3246879176145877778452) (lf 109963377180726) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 136902151184553) (lf 53332287348821) (lf 8389599349)) (node (node (lf 106113677910173) (lf 136353804124246) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117051) (lf 1135028616763703452) (lf 8523751489)) (node (lf 1400875) (lf 47834058006599) (lf 57731273498665) (lf 15301910628)))) (node (node (node (node (lf 1204359) (lf 12886007872) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 128106595147973) (lf 128108608659625)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 252231819058266134) (lf 53331750412361) (lf 69826572574823)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 104466155389082) (lf 136903762043093) (lf 1144050660230742198)) (node (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260897) (lf 1004422578034032798) (lf 3227913))) (node (node (node (lf 188423) (lf 16107044871) (lf 188423) (lf 188423)) (lf 12819243183) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 99516339626131) (lf 116559507521576) (lf 99516339626131) (lf 99516339626131)) (lf 31339772715033) (lf 48933972254741) (lf 140203773485231)) (node (node (lf 837756402579759250) (lf 139650862661696) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 122610379350219) (lf 8255266875)) (node (node (lf 56628003266595) (lf 138555109113976) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 3984965149814424109092) (lf 3277117))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 106114751766697) (lf 1679437) (lf 68727060930667)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 136901614297269) (lf 1761367) (lf 1085498367650955440)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (lf 9298023808193998979228) (lf 68725987057749) (lf 17114718399)) (node (lf 3837174995301750325256) (lf 125908377182403) (lf 495453140528414758) (lf 12214902838))) (node (node (node (lf 1433745) (lf 15704342545) (lf 1433745) (lf 1433745)) (lf 4279914871868140961828) (lf 1695823) (lf 139104127639725)) (node (node (lf 101715094462613) (lf 12214599734) (lf 101715094462613) (lf 101715094462613)) (lf 9150449853405433594024) (lf 53332287348809) (lf 8389566565)) (node (node (lf 864779649745649808) (lf 125358956118106) (lf 864779649745649808) (lf 864779649745649808)) (lf 140200686117039) (lf 53332690034775) (lf 8389599297)) (node (lf 102816082665643) (lf 56630687948871) (lf 66527500755017) (lf 15704563818)))) (node (node (node (node (lf 1597587) (lf 14362001415) (lf 1597587) (lf 1597587)) (lf 15906218155) (lf 128107132035269) (lf 136904835915977)) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (lf 12819292327) (lf 132505178595529) (lf 69826438291503)) (node (node (lf 50031738707987) (lf 139650460008506) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 136903762043033) (lf 16712016057)) (node (node (lf 125906229502117) (lf 128658296356966) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 6510321745) (lf 3244301))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 120410416455883) (lf 9150634525732254580904)) (node (node (lf 117110136316053) (lf 125355600674856) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 4280040988602572242964) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 13422559304) (lf 6241361941) (lf 6241361941)) (lf 139100906021037) (lf 122060556427466) (lf 8389501021)) (node (lf 100616656707747) (lf 1613893) (lf 130307766132933) (lf 3342663))) (node (node (node (lf 1286289) (lf 13422960712) (lf 1286289) (lf 1286289)) (lf 7084346957107568115856) (lf 7315628109) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 101717107875993) (lf 396364601467912214) (lf 958547)) (node (node (lf 14966595743) (lf 138552693194836) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 139103053766869) (lf 8523849849)) (node (lf 128105521160359) (lf 125908377247941) (lf 15638257831) (lf 13422862408))) (node (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 4279914871868140847124) (lf 14027448523) (lf 139104396091597)) (node (node (lf 88520954912905) (lf 131953610063926) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 48934106505241) (lf 7852564533)) (node (node (lf 93469629776035) (lf 136354072559706) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866551) (lf 53332690001951) (lf 8121098337)) (node (lf 129205167038635) (lf 127007083520195) (lf 62129454227529) (lf 16912449541)))) (node (node (node (node (lf 172037) (lf 786439) (lf 172037) (lf 172037)) (lf 12684992677) (lf 119311039013001) (lf 132506789388489)) (node (node (lf 46732801122323) (lf 136349643374616) (lf 46732801122323) (lf 46732801122323)) (lf 1515577) (lf 5839167571) (lf 132507192090799)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 136903761928345) (lf 8523849851)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7121298999747529801888) (lf 6778806307) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 10200743953) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446953) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 7822230220957683957892) (lf 136350717116456) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524279119897) (lf 121510599237781) (lf 132507192074417)) (node (node (lf 14832345243) (lf 131954818023496) (lf 14832345243) (lf 14832345243)) (lf 139101174472885) (lf 120960977551514) (lf 16980476092)) (node (lf 127005875314855) (lf 55531042054213) (lf 129757943210180) (lf 3252619))) (node (node (node (lf 1679517) (lf 14362484822) (lf 1679517) (lf 1679517)) (lf 3691421747) (lf 15906480331) (lf 132507057873125)) (node (node (lf 7895918115861830975622) (lf 138550545711156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101716973658265) (lf 14564384919) (lf 811091)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 69823216672799) (lf 139103053717709) (lf 8523817073)) (node (lf 8560081976655523119240) (lf 8412670172895966150788) (lf 1908841) (lf 14630821978))) (node (node (node (lf 927837191354318982) (lf 17046683665) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524820) (lf 13893198023) (lf 9298240007368016167116)) (node (node (lf 119309428007061) (lf 105565599039546) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 53332287332377) (lf 2040023)) (node (node (lf 29140078370853) (lf 15435874400) (lf 29140078370853) (lf 29140078370853)) (lf 140200551833759) (lf 69825364418639) (lf 14167666970339222224960)) (node (lf 129205167022243) (lf 118211393151171) (lf 57731139051561) (lf 1187975))))) (node (node (node (node (node (lf 1204357) (lf 12214919222) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 3837319128084159971396) (lf 132506789404901)) (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (lf 31339772698647) (lf 16040845519) (lf 1957999)) (node (node (lf 7969822186296669536392) (lf 12483035194) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637210) (lf 66526963769369) (lf 1892567)) (node (node (lf 99517145063587) (lf 17046683744) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588483047582) (lf 140202699612319) (lf 3227907))) (node (node (node (lf 1351813) (lf 15436144742) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 86321931657363) (lf 102265856147496) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558569) (lf 5839151171) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 131954281152576) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187765) (lf 1794139) (lf 8523833435)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 869298094524989600) (lf 59930162274341) (lf 3277083))) (node (node (node (lf 6198790635083801870468) (lf 12080783412) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 106114751783081) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719541) (lf 118761551593620) (lf 1085498367919587504)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 7084401006900703232156) (lf 53332555816989) (lf 8523735103)) (node (lf 57728185999399) (lf 125907571876035) (lf 1892455) (lf 10201636888))) (node (node (node (lf 647185) (lf 15302008932) (lf 647185) (lf 647185)) (lf 1482805) (lf 15906480325) (lf 130307900350669)) (node (node (lf 3246879172297385738248) (lf 116560447045686) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 136902151184537) (lf 48934106603593) (lf 8121131109)) (node (node (lf 106113677910169) (lf 138552827412566) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372719) (lf 1135028616763637916) (lf 8523620417)) (node (lf 58827831877675) (lf 56630151028807) (lf 66528037642343) (lf 15435874309)))) (node (node (node (node (lf 1335431) (lf 13422362631) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 119311039013063) (lf 136905372803303)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 279253416822489110) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 50029725442067) (lf 131953878499386) (lf 50029725442067) (lf 50029725442067)) (lf 1548349) (lf 119311441764505) (lf 2039929)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421881) (lf 1144036915530023070) (lf 3260681))) (node (node (node (lf 319495) (lf 16107233392) (lf 319495) (lf 319495)) (lf 16040468655) (lf 58829979639883) (lf 9150666052579048063176)) (node (node (lf 117110136283283) (lf 117659019165736) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136297) (lf 4280059004650550607940) (lf 9372026984762366017742)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 122610379350171) (lf 8255135803)) (node (node (lf 56628540137507) (lf 139654620758136) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 4280113054993776934948) (lf 3350935))) (node (node (node (lf 368657) (lf 12885426193) (lf 368657) (lf 368657)) (lf 132503030833321) (lf 5167996997) (lf 68726792478821)) (node (node (lf 84022336846697872777953286) (lf 119858847760436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719529) (lf 47834326425623) (lf 1085497268139327664)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 53332555767837) (lf 17114587327)) (node (lf 3837174995301750308872) (lf 117111747322053) (lf 468430992672604198) (lf 12483338298))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 4279914871868140961812) (lf 5302214727) (lf 139104396091621)) (node (node (lf 119307280507029) (lf 125356540198966) (lf 119307280507029) (lf 119307280507029)) (lf 9150449853405433594008) (lf 66526963769431) (lf 8389566549)) (node (node (lf 3615787041520735256611) (lf 126458467762266) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 140200686117023) (lf 69825498701915) (lf 8389533793)) (node (lf 129204361732267) (lf 98530627489893313900199942) (lf 66527500754985) (lf 16107217008)))) (node (node (node (node (lf 1597603) (lf 14362402902) (lf 1597603) (lf 1597603)) (lf 11879686309) (lf 114912455598217) (lf 136904835915945)) (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 12819292311) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 10404224882845128286226) (lf 109964048269376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860085) (lf 136903762026697) (lf 16711884985)) (node (node (lf 6641602578041397330052) (lf 131956831289446) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691323553) (lf 6913040483) (lf 3260685))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 129206509478091) (lf 9150666052579047833768)) (node (node (lf 117110136348821) (lf 126455112319016) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023605) (lf 4280059003001081724948) (lf 9372022478413690945710)) (node (node (lf 10805813403) (lf 125357748158536) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 999920078253801626) (lf 4612235521360850026556)) (node (lf 127004935774371) (lf 46734143692867) (lf 130307766132901) (lf 3162443))) (node (node (node (lf 1417361) (lf 14227767313) (lf 1417361) (lf 1417361)) (lf 8855234388183685070992) (lf 14027432139) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 106115288703145) (lf 423386749323493398) (lf 958515)) (node (node (lf 10671579287) (lf 139652204838996) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 121510733455517) (lf 8523849841)) (node (lf 128104984289445) (lf 7822338331541218279556) (lf 128108608413863) (lf 14228168788))) (node (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 103916265447573) (lf 14027448519) (lf 139104396091565)) (node (node (lf 101715631349909) (lf 136351656640566) (lf 101715631349909) (lf 101715631349909)) (lf 4501284810151336230954) (lf 66526426882073) (lf 7852433461)) (node (node (lf 1351717) (lf 138553095848026) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 69825498701903) (lf 8121098305)) (node (lf 102816082649251) (lf 118211393167559) (lf 62129454227497) (lf 16912523388)))) (node (node (node (node (lf 303109) (lf 1106016) (lf 303109) (lf 303109)) (lf 15906218149) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 46732801155093) (lf 138548666662936) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558581) (lf 6107603027) (lf 140203907735783)) (node (node (lf 102814874558611) (lf 12885688384) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 1117012018962530504) (lf 8389615723)) (node (node (lf 8412526040113757855876) (lf 131957099724906) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 869299194305118384) (lf 7181492323) (lf 3260687))) (node (node (node (lf 79790579942186610048679940) (lf 10201735192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494649641645491191824) (lf 120410416439491) (lf 130857723322570)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 35737953443865) (lf 119311307415701) (lf 132507057856689)) (node (node (lf 10805813397) (lf 136352864600136) (lf 10805813397) (lf 10805813397)) (lf 139101174472877) (lf 122060489179290) (lf 16980345020)) (node (lf 127005875298467) (lf 55531042086981) (lf 129757943210148) (lf 3187075))) (node (node (node (lf 1679533) (lf 14630920282) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 14027432133) (lf 139104396091627)) (node (node (lf 7896026205551489900678) (lf 139650057355316) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614280873) (lf 14430036119) (lf 811059)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 139103053717661) (lf 8523817057)) (node (lf 8560118005452542083208) (lf 8412670172896167501956) (lf 62129454243941) (lf 786437))) (node (node (node (lf 139273) (lf 17046839422) (lf 139273) (lf 139273)) (lf 101167217803412) (lf 14966972619) (lf 9298240007368016167084)) (node (node (lf 119309428072601) (lf 109963645616186) (lf 119309428072601) (lf 119309428072601)) (lf 105016045559963) (lf 66526426865737) (lf 2039991)) (node (node (lf 55528357437477) (lf 15704342624) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 122610245099727) (lf 3162371)) (node (lf 837765199746654370) (lf 127008023044291) (lf 66528037642313) (lf 10200743943))))) (node (node (node (node (node (lf 1335429) (lf 12483354682) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 3837319128084159971336) (lf 136904835916005)) (node (node (lf 1319057) (lf 105563317338136) (lf 1319057) (lf 1319057)) (lf 279253966913945638) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 7969822190145161576584) (lf 125356808634426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 66526426767385) (lf 1892535)) (node (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3326211))) (node (node (node (lf 1613957) (lf 15704342535) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 8560262142083443753096) (lf 136905372803241)) (node (node (lf 99516071190675) (lf 105564391079976) (lf 99516071190675) (lf 99516071190675)) (lf 35737953558553) (lf 5839151123) (lf 131407411994831)) (node (node (lf 120409073901723) (lf 136352327729216) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187757) (lf 4501428942933745877066) (lf 8523833403)) (node (node (lf 56628003282983) (lf 138554572243056) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 4280131071041755430980) (lf 3178801))) (node (node (node (lf 7379382255801213173892) (lf 12214255633) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030849705) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 47830836371475) (lf 109963242962996) (lf 47830836371475) (lf 47830836371475)) (lf 101717107974313) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 14832607389) (lf 14227865684) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401632412) (lf 68725718605909) (lf 572024230268092478)) (node (lf 3837174995301750325284) (lf 117111747289283) (lf 57731273252903) (lf 11275378728))) (node (node (node (lf 9961593105864873607174) (lf 15435874321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339638464533) (lf 15906611405) (lf 130307900350637)) (node (node (lf 3246879176145877762056) (lf 117659958689846) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 136901614182553) (lf 66526426882133) (lf 8121131093)) (node (node (lf 106113677893785) (lf 139652339056726) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372703) (lf 1135028616360984732) (lf 8389599345)) (node (lf 58827831894059) (lf 56630687899719) (lf 62129454243913) (lf 15436128358)))) (node (node (node (node (lf 1597575) (lf 13422878792) (lf 1597575) (lf 1597575)) (lf 11611234469) (lf 128107668906183) (lf 132506789404873)) (node (node (lf 3025491222364862709779) (lf 119856968712216) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12416639127) (lf 114912858317001) (lf 61030076833839)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026805) (lf 136903762043081) (lf 544999333566283832)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 106115691421873) (lf 1144036915261587614) (lf 3178765))) (node (node (node (lf 581639) (lf 16643981319) (lf 581639) (lf 581639)) (lf 12819226795) (lf 58829979607107) (lf 9150666052579048063144)) (node (node (lf 99516339658901) (lf 119858042454056) (lf 99516339658901) (lf 99516339658901)) (lf 66524279136281) (lf 3394597273064513765396) (lf 9372026984762366017710)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 121510733373595) (lf 2072701)) (node (node (lf 56628540203047) (lf 139654889193596) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 4280131069392286416932) (lf 3342661))) (node (node (node (lf 630801) (lf 12886089792) (lf 630801) (lf 630801)) (lf 132504104607917) (lf 6241755205) (lf 59930565189709)) (node (node (lf 87421443301523) (lf 12080382004) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719513) (lf 423386749323591750) (lf 1007733)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 35738356244535) (lf 105181121531399715726917660) (lf 140203773386943)) (node (lf 97318121824421) (lf 125907840344261) (lf 495453140528185382) (lf 12885991488))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 4279896855820162596884) (lf 6375989319) (lf 132507057823949)) (node (node (lf 119307817394327) (lf 126456051843126) (lf 119307817394327) (lf 119307817394327)) (lf 9150418326558640242840) (lf 53332287348761) (lf 8389566517)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 53332690001999) (lf 8389533761)) (node (lf 102815948431523) (lf 113812943986883) (lf 57731273269289) (lf 16643981317)))) (node (node (node (node (lf 873787397950718084) (lf 14630469639) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 128107668906181) (lf 128108608430249)) (node (node (lf 84672462880915) (lf 128653061865496) (lf 84672462880915) (lf 84672462880915)) (lf 12282290327) (lf 941365585509941392) (lf 140203907735787)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570860077) (lf 119311307448473) (lf 136904835801273)) (node (node (lf 8412490009117514285188) (lf 136354877866086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171377) (lf 7181475939) (lf 3326221))) (node (node (node (lf 1630343) (lf 17046683655) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 120410282221763) (lf 9150666052578913616040)) (node (node (lf 6641530511650192507012) (lf 128654135607336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638497305) (lf 4280059004650550493204) (lf 1974385)) (node (node (lf 10537361557) (lf 126457259802696) (lf 10537361557) (lf 10537361557)) (lf 106115557138605) (lf 122060556427418) (lf 139104127525053)) (node (lf 100617059377319) (lf 55530236715075) (lf 128108474179749) (lf 3342685))) (node (node (node (lf 1679505) (lf 14228267092) (lf 1679505) (lf 1679505)) (lf 8855301943827497320592) (lf 13758980293) (lf 62129722662957)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 423386199232135190) (lf 1007715)) (node (node (lf 12819095707) (lf 119861129461846) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 139103053766861) (lf 8523849825)) (node (lf 6789194545579406164104) (lf 8412634141899923931268) (lf 131407143297191) (lf 14362386518))) (node (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 103915996881045) (lf 14966989007) (lf 139104127590605)) (node (node (lf 119307817394325) (lf 138550679928886) (lf 119307817394325) (lf 119307817394325)) (lf 4501284810151336230938) (lf 53332287332425) (lf 2089209)) (node (node (lf 29139809902627) (lf 139652607492186) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 69825498701855) (lf 8120967233)) (node (lf 129204361715875) (lf 127007486189767) (lf 66527500738633) (lf 17046683653)))) (node (node (node (node (lf 565253) (lf 15301640199) (lf 565253) (lf 565253)) (lf 15906349229) (lf 7969930299079227113608) (lf 136904835899593)) (node (node (lf 46732801187861) (lf 139648178307096) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 5704933443) (lf 132507192058063)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311925) (lf 977398781112287384) (lf 8389615707)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 869299194305118368) (lf 6913024035) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 11274616849) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 97318524526761) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023593) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 12684894365) (lf 138551887888456) (lf 12684894365) (lf 12684894365)) (lf 139101174472861) (lf 1810525) (lf 139104060407996)) (node (lf 8486322024707362447494) (lf 97926090784102505085681668) (lf 127558718357668) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 786449) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 14832771277) (lf 132507057873101)) (node (node (lf 7896026205551422750854) (lf 102266795671606) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614280857) (lf 999917878962077846) (lf 679987)) (node (node (lf 14966841503) (lf 128657222615126) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 1135028616763703500) (lf 8523817025)) (node (lf 8560118009301034123400) (lf 1630279) (lf 66527500755045) (lf 1089632))) (node (node (node (lf 270353) (lf 92369177608216) (lf 270353) (lf 270353)) (lf 103366241058964) (lf 16040714443) (lf 8855504637150434525356)) (node (node (lf 6789122479188201341064) (lf 116560715481146) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 66526426865689) (lf 2089191)) (node (node (lf 55528894308389) (lf 16107044960) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751548590) (lf 140202699612375) (lf 3187075)) (node (lf 1053937981860438178) (lf 8486466154191170060422) (lf 66528037642281) (lf 10201653272))))) (node (node (node (node (node (lf 1597573) (lf 12885426183) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 3837319128084159954952) (lf 128108608659657)) (node (node (lf 1450129) (lf 109961363914776) (lf 1450129) (lf 1450129)) (lf 279253966913945622) (lf 1712209) (lf 69826572574827)) (node (node (lf 7969822190145161560200) (lf 126456320278586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643761306) (lf 119311441764553) (lf 1761463)) (node (node (lf 99517413499043) (lf 128658162139236) (lf 99517413499043) (lf 99517413499043)) (lf 1581121) (lf 140202699579551) (lf 3211529))) (node (node (node (lf 73735) (lf 15704580202) (lf 73735) (lf 73735)) (lf 11879702695) (lf 1663051) (lf 132506789159081)) (node (node (lf 117108257235091) (lf 109962437656616) (lf 117108257235091) (lf 117108257235091)) (lf 66524816023607) (lf 1744981) (lf 140203773485263)) (node (node (lf 120409073868947) (lf 138551351017536) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 4501428942933745877018) (lf 8255266907)) (node (node (lf 56628540153895) (lf 139654083887216) (lf 56628540153895) (lf 56628540153895)) (lf 3615931174303144902723) (lf 4280131071041755430948) (lf 3260721))) (node (node (node (lf 7379454313395251101828) (lf 12215001142) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 132504104607919) (lf 1053962173398221003) (lf 62129722712165)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 101717107974297) (lf 990910679573102740) (lf 1085498367919390896)) (node (node (lf 6375596055) (lf 125358553464916) (lf 6375596055) (lf 6375596055)) (lf 9298010295745849426076) (lf 53332555767885) (lf 17114718431)) (node (lf 3837174991453258285064) (lf 125907840311491) (lf 495453140528414790) (lf 12080685108))) (node (node (node (lf 1302673) (lf 15436226662) (lf 1302673) (lf 1302673)) (lf 2213861519564692815892) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 88520954929301) (lf 119858981978166) (lf 88520954929301) (lf 88520954929301)) (lf 7084382990303170461848) (lf 48934106603545) (lf 8121131061)) (node (node (lf 725166411895472272) (lf 14630518874) (lf 725166411895472272) (lf 725166411895472272)) (lf 140200686117047) (lf 1826911) (lf 8389599329)) (node (lf 58827831861283) (lf 56630687883331) (lf 62129454243881) (lf 15704342533)))) (node (node (node (node (lf 1335443) (lf 14228185172) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 119311039013061) (lf 132506789404841)) (node (node (lf 10134659219) (lf 10201333784) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 132505178595533) (lf 69826438291535)) (node (node (lf 50031738740763) (lf 138550948364346) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 119311441666201) (lf 16712016089)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421857) (lf 6510338141) (lf 3195149))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 12175328519692063703115) (lf 8855486620552901755048)) (node (node (lf 117108525703317) (lf 11275075624) (lf 117108525703317) (lf 117108525703317)) (lf 35737953542185) (lf 4280059004650550607892) (lf 8855513644349823500462)) (node (node (lf 4093878293) (lf 119860189937736) (lf 4093878293) (lf 4093878293)) (lf 139100906021045) (lf 122610245001371) (lf 8389566525)) (node (lf 96218610196643) (lf 111063963566275) (lf 4280131071041755185188) (lf 3211591))) (node (node (node (lf 9887797121271134814212) (lf 13422362641) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607913) (lf 7315497029) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 125356405981236) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184567) (lf 423386749323591702) (lf 958563)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 69823350956091) (lf 121510733455565) (lf 140203706269886)) (node (lf 128104984289447) (lf 125908377215173) (lf 16040927463) (lf 13422362629))) (node (node (node (lf 1433735) (lf 16107315312) (lf 1433735) (lf 1433735)) (lf 4279914870218672078868) (lf 7449862223) (lf 132507057823917)) (node (node (lf 101715094462601) (lf 128655075131446) (lf 101715094462601) (lf 101715094462601)) (lf 9150449853405433495704) (lf 66526426882121) (lf 7852564565)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 69825498701911) (lf 8389402689)) (node (lf 129204227498147) (lf 118210990497987) (lf 66528037642341) (lf 16644087928)))) (node (node (node (node (lf 73733) (lf 14630838362) (lf 73733) (lf 73733)) (lf 15906250925) (lf 128106595131529) (lf 136905372803301)) (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 1080978823360118928) (lf 132507192090831)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860061) (lf 136903762026649) (lf 136904768684216)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557105825) (lf 6778806339) (lf 3162383))) (node (node (node (lf 1122313) (lf 17046757502) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 129206375243971) (lf 1925227)) (node (node (lf 7822122132367603810436) (lf 131952670539816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279119913) (lf 121510599237829) (lf 62129856946225)) (node (node (lf 12684861595) (lf 128656283091016) (lf 12684861595) (lf 12684861595)) (lf 106115557138589) (lf 999920078253801626) (lf 16980476124)) (node (lf 127005338443943) (lf 55531042021443) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 1417373) (lf 14362001425) (lf 1417373) (lf 1417373)) (lf 8855301943827497287824) (lf 14832738507) (lf 68726792429613)) (node (node (lf 118209782161559) (lf 136351522422836) (lf 118209782161559) (lf 118209782161559)) (lf 136902151184565) (lf 14967054551) (lf 1007667)) (node (node (lf 14966579355) (lf 14362083414) (lf 14966579355) (lf 14966579355)) (lf 69823216705591) (lf 139103053766813) (lf 8523849793)) (node (lf 8560118009301034123428) (lf 8412670170696942895236) (lf 15503777959) (lf 14630469637))) (node (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 103366442524836) (lf 16040730831) (lf 139104127590573)) (node (node (lf 101715094446217) (lf 139650191573046) (lf 101715094446217) (lf 101715094446217)) (lf 4501284809600976371738) (lf 66526963769429) (lf 2040039)) (node (node (lf 55528894275619) (lf 15301640288) (lf 55528894275619) (lf 55528894275619)) (lf 140200551833775) (lf 69825364451415) (lf 7584096321)) (node (lf 129205167055019) (lf 127008023060679) (lf 66527500738601) (lf 17046741118)))) (node (node (node (node (lf 1122437) (lf 15301927012) (lf 1122437) (lf 1122437)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 83417800140907063963435012) (lf 98967321215016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339772813337) (lf 5704933395) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 1117012018962530456) (lf 8389615675)) (node (node (lf 30239321546787) (lf 138554169589866) (lf 30239321546787) (lf 30239321546787)) (lf 869299194305052832) (lf 1876069) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 11275477032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751783085) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 100067638165556) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023577) (lf 120960776315076) (lf 132506789224625)) (node (node (lf 14832378013) (lf 139651399532616) (lf 14832378013) (lf 14832378013)) (lf 139100905971885) (lf 53332555817045) (lf 139104060407996)) (node (lf 8486322024707295297670) (lf 112713432342723) (lf 129757741613220) (lf 3211649))) (node (node (node (lf 253969) (lf 1187936) (lf 253969) (lf 253969)) (lf 3557187603) (lf 15906513101) (lf 132507057873069)) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 1777753) (lf 549502932790951986)) (node (node (lf 53330676293657) (lf 131955757547606) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 995415378645057692) (lf 8523751521)) (node (lf 8560118009301034107016) (lf 47833655337027) (lf 57731273498697) (lf 15301640197))) (node (node (node (lf 401425) (lf 98966247473176) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 14966972615) (lf 9298226494919463764140)) (node (node (lf 7969714099905612644488) (lf 117660227125306) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 66526963769417) (lf 2089175)) (node (node (lf 55528894341157) (lf 16643981408) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548574) (lf 122610245099679) (lf 3195139)) (node (lf 1053944579064430763) (lf 8486466157489704943750) (lf 62129453998121) (lf 11275395112))))))
set_option maxRecDepth 524288 in
private def p2460099 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6bc0ed4a818c8a16e253fc21900b929f61a9828494f70f942e54a79831e186c2dd4a778ce60cfc39c4a7587ca171a52ac2d314a9291e1698a4694e70c8c13b4a7186260bd2514c6ed145129be197873c94db19b402e4a6b86721cea534c3cf0b71299e33886ca94cb19c452d4a638d1229862c985c694bf0f942d7c5930b9516a62d486cf0b5d2976118807894b719cc02e4a59879e16f225ac261050912b625686d10969295e194830294ab093c1d04a5384ea16fa528c3d100b9293e24c84b0949b19dc02e4a4b8ab21cda524c36113b5291e12783a2948b1b9c1364a4385c2093c0ee4a418676017251fc01b003209b251ec2d3031e075a51dc6e30e1928e637185aa84e31bcc136426784ce1b4c1384a37879e109251ac6610e7111be1f484cd08de171a519c3dd099928c634d86c8945f0ce41d14a2d86721ce2515c6e70e1928a612d831304d1289e12c829d04d92896230805c94471bbc1dc85aa9443164c2d34a1f866a017250dc49b0dbd286622b8a1a942b16f42dd84630cde0172509c5bd0b76118c1e94a0189022802504c1f90c85280611a807893ff1164108805c8c7318e44bd871b1302284c39d89ff142618e44bd872712ce14d431c897b13fe2854390898305f61d3a4ffc63912f61c9c4b38a09023e1c844c1885f14261c6c4c087dd13fe0cc402e83290e6e246c37a8671140225fa4ffc63912f6284c38d89fe941318e44bd871b13021c844c187dd10be1c9c4b38a13103628241b98a18943b1a144bc4a1986061cdc199833100ba116429c4a158c7225ec39089830e8e285250bc1a70b912856509863912f61c844c1871b13021c9c4b3885f1036285c50a847d0a6e0bec39d4a17942618e44bd872712ce285c23e8530942f284c31c897b0e362604393896710be1f7450c8a17066601742988a1b88b21cda50bc63912f61c9c4b3885f10360c04181822f142d286631c897b0e362604393896710be206c1988301060607a450bc12500f128561ba837300f1284e31c897b0e36260439389670aaa217c3ee855700ba0cc4509830104221ce2509c63912f61c6c4c0872712ce155442f87dd0aae017419885510e42260c366836106e2246c47486ff0dea1bf44d8897f0e720a9c33b8673136e1c32508c6470b49283e06480c713e92836447809b119927d60d581ad13a7274c0004799812e12ba31cca0d130227d43cc863903e2217c3ee8a0f0666017422b8736941f28344c089f50f3218e439c4a0d8f3227d40fb81f903e2217c40d87dd0e321c744c18967088210fc21c801500f20174506812706ea05141814a0d8f3227d40fb81f910be206c3ee87190e3a260c4b3844114120054505c1270a69281e061828693d3069c14249e58186133a3ccc9f503ee07c442f881b0fba27a43cc89830e321c8c4c08967024a047c03c89e100ba18ec2aa84830a611e664f489f503ee07c442f881b0fba27944c0871d12ce049408f8a090f32017429884650c7527964f2873b13d2279442f87dd0272280e4f0873893d3281c501853b12ce1c8c4c1871d1302282c32d89e90e9d282e31d8a079036217c4f28a030a76259c39189830f320dd41814a0393ca27d40fb81f11406259c39189830e960c0a501c85f10361f7429c8a0913061c644c08a030aae01724f2c9f503ee217c40d82fd140e260c4f289810e3a259c29d8a098b06160403c49e5940e260c42f87dd065227f448d89e50d2a18ea4f6c00102fe27b2503c9f505fa07c442f87dd0e321c8c4c0896706660174501c5550a7127de2aa805c93eb27d4183881b10be27dc4c18a030f32190c31e89f50fba27f44c0871d12ce10fc03c8a0586e60c22501c9f7130627d41ba830893fb0ccc4f049fb86660cc402e49f793ea217c3ee8719130227ec183871913020ccc4fb49fb8c822784199830693eb217c40d87dd13f604dc4fa812513f21e644c1871913ee26044f0864093f318f4321821d08b201724fac9fb026e217c3ee896713f21c744fa49fb90be1f744fe81270236259c180871d13f626044f0863c94031dcc4be49fd8fba206c42f830102aa27ec31e864308b227f400a8a01023e10fc02e8079043608c40b84a0192ce04ac38e813913ff1cec4c049fd90be206c220843d12ce01e43918373130527ee0aa885f10361f7411a80790d4e11f44c186410e321c8c4c08967023e27824fcc9670e3a260439189830652246c31e869513cb27944be49f790be1f7438c87231302259c198843900b91e6635486a700f11e3e3cc8781809e1e043c749f593c226024f9c6850b911dee3bd800093e3110432049ef800227b6027877b0f761e324f5c5ef0b4d27a64be8361123627963b989e493cf084418049e58dea25fa4f1c4cd07ba0eba4f0c6690cce01724efc43f13bb160429849db86460c0a4ecc6e704d1275e1dc893093ab0fb421d83ae93a701943bf87bd0f3127463cc8064939f098436f49cd875618ea4e5c0ab098527260c1827a938f02c426149c5831e16f24e1c2b311bd270646f89bf857a22824dec9bd12ae13fc49649bd89d613bc49849bb9372237c15988be93730a8415388c2936f26dc4c589950bb6268a4dbc9b7130a178c4c449b78bba17bc4c949b592b213ac4bb49b1936226cc4a084eb128926ce27b84e512ad26c64a7896109c225fa4d7c021012204d4094806700b9) (ReplayFast.packedGroup 6 0x1c342ec877310de2bd636486cb0d3619ac43385dd10c52b2e42a885915ee21cc27286e515f614f4035806700aa014442f858d0aca1dd44268af510762bf4043808505320ab45654afd8112021c042870d0bb21dc443786c90d961d3439a839e95eb1394372808501062bd257bc85501062bec0428af7020a20ec42c84e70932159c37d89e5108d2bde57d885510b212642b3853d10be138457b88430df60b7442389e510752bde42a84e1010a020c3798af7159f1bcc2708ace95f721542b3885f10b2138405d8af98932133a57bc83b15eb2bd407f4af389ce2bca57ac0970e292bce3798ace95e3022404386950cb61b1a576c3b909552bae1858268958f192c2d349af893212aa1fbc5510a61099e2ca86470b4d057e167884680a7137c04b80531076057c42a86ef04ce144428c8aeb10b1099e42f887310d606e4029883b02be21542ca826710b2143c42885f51445099e439886b00a620ec0af88550dde03e42ca8087010a12643ad877510f621341d0836106ce212456e884682bf03e426f851701621454439885f108621442fa8a2b0eb62b5443d40538372167c0af89af00a6099c43983f710bd1c5624c84ae87ef21dc04380850ede1dac426886f07461c54552426790ee1ba42cf886b0b2a2b1c2d3405381be057c13383f710d61654034805300a21f0439d84b910aa02dc007809103fa0c1c42487290e021bfc42388590f7b09842d6c4990dbd0fde377885509721cea133c15f07ee1cec02a805104cd0fde43585950372037c0af89af00d6019c02a80510f821cec25c8855016e1bbc0088091088a14ec2c683f710e61ef42d649eb8dc627aa1fbc6e30e1626bc06f81b910d61654044808300d6019c02a85a70b5a17642fb85dd0bea0ec441f886710a20fdc20f851f0b1a0fc425c84450a612b5e222853a935f057c322886b0c961ce443b42678972157a0afc86b09be057c4398aed0c9621dc133827504e626bc56b426782be21cc18580970372099a576c15f10e60c2c04b81b915da099e42182b904cd2bb6371886b0b2a09d413989af0b4d2b5e3718339109a0afc38649af810e020c2ec85f703be20fa0afc15f0df221620afc86b0112021c0af86450c8e21bc38786ca82bf217c18589af012e2bb437886ef1086215413a8339097221340af86ef10aa144c42884df15ae2bc441f4ad78b3e01540298ad70cfa1cda576c0df037221ac2ca8aed0bb2169a576c4c90b3e0224041806b0ff2015402887c115da214428980b700220f6437b83ff083d2bb60dc886b0b2a2bb42d34aef8d16171a576c5df15cb1bdc43349af812e21ac2cf84df00aa014c43b867f0dd2217c30988550972192c374871b0112021c042805500a61ccc3b7876b0eaa1504426886f10f6216c36386cb0e2a0e841b0874d135e14d2309c4990a9212ba0dcc86b037221cc5728aed0c252bae57a88508c2716540b98613107e05f4421884d09be2bbc04b8af310b22bac41d85170a32215442886ef15eb12641dc84b095d7213441f8aef012e2bcc42c82bb15d6030c37d884695e7137c286851110be214441d815f15e300e415d80e495df05cc13d4aed83721c4c4394aeb89be03840af885e95cb06e44398ae505c20b5c41f817d10852b9643581730b2a06e44398613107e05f44218a731587021c042806900ce0e8437d86f5070928c613082868c27021c04181d503be06742ec86250c2621bc4f988668373137c0dc884d0eea217a0dcc17310d62b0c572883f0dc616540438085010606e414c82d305961c3442188470bb217742f7825903b2219c437819d14620a1443d8ae986960d5c1cf8329109106e60438085010607540ef819d0bb21c341d1833910860a8456a884710f606e44338ae78d161722572c6e3010e02140be85f710860ce4386829907452b2616183a2958705cc43585950b3e015402988770cfe1b8c561883f1592022404380830e1a0a643b281d503be21bc0ce860f0d8e219c34185c895871b8c04380850bee1c3414c82ab0ea22b0a571c34d050d2b860d385ca95bf165432683bb0b492b7639489ce8f7b14342848851077221523bfc7bd0efd0fde04480830c2a0fdc20f478f8f1e019256dc0c305112b6612c828695af021c04186e30de221cc421862505b6077a56ac087010a0acc1508acb1099293e04d8a4e95a706742e44ad18566096c18689d8946302240438a308f1b1e340274ac98112021c2ec85ef15912b3e24c877d813612ba3bdc77d0ef52b361f284cc95972b044234ac98d9621ba563c5d9010e218c5528ac58bde21ba561c84710f62b061b383a0957f0adc5154abd813609aa55dc64b15730ee42d24ab78c9616923d9c7bb0f652ad61d5845507b1292e5598a410ce2292a559c73b0e72156c5324ab18b2616544ca869313392abe0dc81dc94830cf45204aad88be116c2dc4aab9432110a554c46107a52a9e23083d8954b014c02a80890cfe1b2a551c6f90faa21644b289550ebe1d544af8a9d12c52a6e54b86750cee2a6a550c86f0ebe21ea54fc5bd0fc12a7654b86730ce22a6e4fb805d15330cf439d4a978e6e1ce419d89f6952b2594284895295272a4449a85f911652a462ef85e1114d27de2ab89f6951f11f423886c8951b1a8424886c895170ce413c4a5b827e119452d4a89849e0e6a543c23303b92a1610d805c9507)) (q (ReplayFast.packedGroup 6 0x9520cdc023033505a60428168837f00cc0df43d9804a0f621eac02507a90f6e01283da8333008c0cc4195804606520cbc023032d064e0118192977302145dc4bd380422f4a5bcc45516f12ad60128ab4983f060c0c581fc983b13cc4f24c0980b60d225e2c8550fa62f141b08953183a093c5f689511812304a60ecbc506c22f7e4a98bdf1299306e0208104983310fc2984c17891a1072604c2e118112fd61f28bf4982b196c39c4c138652296c1d14c1182ca0e8a607c48308ea1b2223bc6c308ee1b2a352c43f0d4a18ea606c9e51111302e21f848498132f844a74c0797de2542602c041020d300e0c685ba97832f042e04c0182660e725ffc6630c7611542dc4bfd82ae0c0a5fdc4a11281296e39c8a5b0e752fe632e865f00b91e5e0f8830080cb1e5c0324be3886618ea5e2c94517c6253c42a87710ece25344a8824f06520e6c16f8bc497ef08440fe4b2787ca2c9a5fac577094213325f9c54112852f8e42a87d305c22f8c5f8c9510dea2fbe4a98bed8eaa25125f5c6c308be1b225f4c75312a12f9e1d8840297cb05441d04be386521ce439d839b073a085c232813f00b92f863ad89448eff1dfc0004bc5978a0e7a5efc75f12892f565ea894c97bb0ca439c4bdb85421c325ecc62917af146438b4bd58ee225125e9c091026a02e25e8c16f03312f3e02080fc979b010428c8104979705cc1344bc9841a0c025e3c1ab0b3a17225e2cbb906052f0e0fc8300978305cc4ec4bbf86460e725dec3b10b552eee37c89409773052c0998166976f10f41d74bb58942250a5d9c18f14e529b61e685b88cf70c24180813713f119be3378a6c8cf319e402d867a9763164c34485c8975f016402b867c975b154439d8bab8a6a14c410e8137143201721bfc6d117510df61bf807306f92ea606184f109a128061b78a00974f08bc0fe4ba58ab6156402e4ba380b2016c1a14ba189c226ba5cfc27b04ee050405b4b9d8b361b7a509ca13004a16f25cdc45f09292e662c98ab8972f166c2e44b9584c22e4e1a68284972309844f44b8f89362d4a52ec03314b92e3639586de9717091435186c8971313d424d8aec970f096c12c88dc970b1bcc3788946970720bc03c4b818dea1bfc4b04b7f89421b7a5bec5930b2a26425bdc1370a711eee0be85a68f2f1eec3cb4b79875611125bbc021028229925bac3e5162f15a42664b15812e038a56ac021004a13123d0c86b10e6217c56a8b1710cd1e6e37e887a81970194065879b0f6e1e8256ac86b10e6217c5aa80510aa221ac58a84c910e6217c4d88b1910c621cc2ee86e315421c32560c25b04d12a8614c8ad51582211a435c85f10d61bd45504a2f945e210a435c6f500a22dd42a88855162a217c27086f710ce21ec435856f0c462bec4284b7590ee2ba642f875515d12dce12c8a0696e3188c55f4b6f876216925b5c5db0b492c5642c8b6b16292db62c985e116392dae42c86ff16872d0c43d4a378bba17a443188510a0e28da5b4c76710ed2d9e1868b0882bf0b7c1cc405182be21cc42f8051162f1bf458c4abf8112020c3fc806b084610941e083fe80a3057c4398867157e218c2ee86e300a2217c58b88590dfe2c663ad887a962f13ac3ad8b0190f61c044238ad50e19057e0af8ae98dea21ea0afc85f02be1d8c426486b8112021c034806b16322c04365415f80a2217c3af886f10d6216c2b587230e8a021c042834b15d2057c1d0486b8112021c34186c7162e196c433868b10d52ba6043808515d1298e2ed8a6280a3014402a8562957f014402a8abf0ac528de2ec85e9146e214255fcb59157e21ca51bc089010628da5accb590dea2d96550885e96c713a41f28b618916100a5afc32f0e712afe55f8b5d90de1dc442f4b5b968621ca5acc66b16af022404386170d952afe3358089010e1b2c42f85d90c2e186430d887310a220fc27f8b57157e210a5abc66b0112021c365861710e61ce419c8b558eea21325a9c6ef15d928be043808505ae28ba5a8c30b0e712d3e30485b895ef0a1c507828495ab0a6456a8af710852d361f284d096970d2c3a24b498c0616e25a3c339168b19ac39c4af58112021c2ec8af496871d6c42f4b418942133a59fc6e30b4d2cf63b8886e967712842b484ce967312844f24b378dea21ca595c3130e652b2e565887716562cce439876710bd2cae37a8b2a95972ccc565806b00ce15442c44b35834e0a22599c6ff165721ec595887716631d5442f4b2f8072071a596c0b1020d2cae565806b00ce15442c54ac1810e02145604b298d0a2c9e2cd85c6964b0c2c591c25904d12c86055827c963f0ba405882ee96371bc40be8a20959701540288acb163615f42af4b1b95962c6c42f4b1d82fa16aa58dc87b0eb62c5258cc089010e1b2258bc089010e182c3644b158df221ca589c6050d612c4632285a4961f026c1364b0d8bb218743148863107e164c50b4b0b84b21b7a584c6ef160f05f413445a9877216a2582c17d0b512c0e2c986de9603196c3594afd8dca13f43864af7810e021414c82a7145e2132565c06b00ce163402a80510aca215442c885f1596138437a87010e9621cc28f88470dca2bf4043808516020e8442682a715ed2c0614c82d515ee213257ec8730dca211c270884305421dd457e884c95ff0ec42554afb89322b3257bc75d0ed221ec43b8089010e) (ReplayFast.packedGroup 6 0x1eda669c00b0fd133463288a20999f09341d04ccd8d162652665c439092933261e785c0861f0f3c25f417595820c3c0ba89ee998f02741374cc5893e02642574bad8aa21cdc39d8bad1755330e39d87390cee27da660c5990b2e1dfa65fc6190d85127624e849f0efd32f63c481a1004e071a65dca350cc2187439b85bb043227da65cc49912c932de494834d11ed32d637d88f695f315bc57c4cb380f601fc0e54cb18df22572657c6f912bd32b62ab8a9899571be43ea430f861e05e45604ca983de18f2653c25b0622329604e826a994705441cf4c9f801a002401941c980720722635c6030b752eb619e8a411432118c29c8c9f09892eae39d8bab0e6d2dee63285550aae31aa56ac5510e761cdc10e8ad5175a2dec330867500ba04dc0a08539098a328623d8b7896f7154439d8737043a2b545d68b7b0282017450c8539193f02446194b7b843a154456a84c1098a144c23183d500ba0eac5bd4c9d95da231264dc70312f132662a585470f01325e29f849b0ef9325624e849f0ef5040606b81008efb13e43be482190ca20843c74c938a1612fa648c5bd0b72086c0c94c8f955a1252555c66115562e9439b4c8d834e2b9a645c8f7101224a2555c6770e72086410785bf0c7a19041e4847d1555322637b8998990f198439b87390b7211840a2855e990b1bec4764c8389321332640cc81128a138c4984c8189c213a44954c7f8cc216ec39b873904322e9263ec59b15b931ee30b85ba950b16f42dc8acb0cea2a1263cc2e30e2d31de14e89e898eb0f241d74c738e0a2652638c7ef10e631b44ce4c6f822227ba636cc650ab61564635c9e114821ce2634c97712b215a44b4485b90b60034004800b0f4d319e392872b12e9319639b873b067a2782631c547077612aa630cc61057a0acc44f4c61914a0adc4614c5f98be0aac15b88be98bf227c15088a090270c344094c5d8e4a1c8c4804c5998b2316c4b3857712ad316e2b5856f12a931664c189650ad225d262bc97f0a8225c223fc47508fe108a62ac1f90cf5314e3f487690ffd3146059833704f1313e06184d2989b313445082c11101313615682ab10f9312e4c785f7117931260a88166988f19bc02e83d10b7d3116117823302e1310e5fc863a988301dc23d8643101e07ea61fc71f0e36242261ec47f08f60eba06dc15b01b530ee38e871b12d92b9e2cd8ae698730d3c1ab88de986f30c461ac9a10c96263a619c157025130c64d08c2d131d014e0298862956f2df455b4c2f8fc21ee4616c5950b492f465e8899b0c962622570c98f117a266447b859315c130ae24186b1185301cc2c64c278046008413d4c2580e201b42c64a0f8e3e1c6448845018a02283c27f8505111d283e4988503110d14064bf88990a0224ea419ca0f1065287650e897a984717cc2fe898a808b020c02242bb85762284152887c85770aec151888097a319243288986941f283c4ab84f3111d2b2e2618143097d207e565854f103d2c1e38e871f1201295e105863c941f13ac281888a906f1fe427588028d030eac1e286809037003c40d483392fe25842768898905f233446484eb11ad20ae02c81288997132c14446818c76203c34048278b7e20360b7880c904705f4514481f8a52154c407805c903702ac40bc27b04f208640ca481384b60abc583480f8c760844321480d841a064a404c261069a0a8c4f4417b82f62882402c6ef141d1fae2718afa802b1fac00a48038faa204a400c7d3101d1ffe3e688088ffb1f2440147f38fe6207a3fcc7dd10351fa63f788168fcb1fdc40647e18fd220123ecc7d110011f2e3e387fe8f8b1f0c3fe47c18fca1fe23dcc7e10f711ede3e287b68f571f2c3d547a78fb21e9a3cec35b14ad01e63e0879c805f007c017404780462f42022c01f008d010e00f8042807f007c022402780f6009a01dc07b007500f603d803e804f009c01e403b804e00ea01fc027007d003600680788017002c03c4009801201e200ac82b0029204e4098014901f203c00a480990120052401c8030029207e41980149037206c00a4817905e0052406c8370029201641380149003203400a47ff900200523fec7fd00291fe641180148f73207c00a47b78ffe00523d5c80500291e9e40b80148f3b1fe400a406f80de0052036c06d002900d601a8014806700cc00a402f805e0052038c071002900c60188014809f1eac02740018f5600023c2c7b70f091e563db87a68f171edc3c547838f721e0a3c9c7b90f391e263dc8788809f1e5402747918f22013a3c2c793009d00063c280008f071e0c0004bd988ca0172507c5df173127d60148a0e805700ac4fa4a5b810a296a57ec2b915f92dc62898b70954b021c5524bcd85ca2f625d8c5db1761280601a8a0096370b945e64adf8bc22c6a11dc6ef15bd028603f823a8033006405043eb805a0faa1dec01d077900f600b803c8077005c01d403f802e00fa04fc019013d2f461068bd098430b5c5394bb385a62eca5cdc08917352aa60128aa8954f009455343ff806a0ffa1fec03507f90f5e01283d6808f00bc02344958112125224bc089092d02d601080b4816f008405b40b9804202e2129c08704a50946043825084af021c12b4043805e010a022c02f0089059e042816681b300c406c40db8062036a0dec0330379037601880dc87a700941e94255810e))) (q (q (ReplayFast.packedGroup 6 0x15bc00380050006030c6ba88010f522d043d347d58faa35d62b78d2e9ae7188c38b4c978046325a2d0c6e7096209b42d08a2a8f530094010855109890c8619087850f510f7e1ef89d2992f1f743ad87f6984f1bcc64b47d18fa215bc003800500061bdc3f587c08fab1be4401401f8042007c00182e30df2041c081816301b91f1e01187f70eaa1f721c5c27b071609f2011c003000a001c3ea87f30f921bd43f486e10f8e008a54fc4a118391f563e487d50f8e35ba3eac003000e001437a87e9000a000c0038c270f961b9c011c6ff0faa008c54f4d718192133a011c007000a000c37e80230f8135962c18530953f1c340128021000e001400184df09ca3592011c025004617642ee8a9e84cf17cc1334c278042008c19c827c8f8f0a641508c270f8d35be37a87ee9adb0c8c1804d6b89be1c326b4c2df1891359e0da8363052d359626188009ac707dc31e4d618bee1c326afc24f03bd16662508adc8b2f165c2cc877a84e305f41384d5d863a09aa6adc09b0de609aa6acc3e51651355e24c8d5589ce27926a9c57713c935460838103029a05a26a7c65b0c7533d62108cf5084935362ef8d498b2629d24f7c3bb076e27ba697c4e109322792686c47b0a7132ee0a8816897b309e413b87390e7602b410d8bd88ccb1994331805c98ff0b745ffc0b104f12896311842487130f945d4422387ce0fa44e941ab867e0d0402e41498e721cdc19f83411449038637b89990df623dc37c89650e2221ec3fb80e1076205240d5889d05ca22f40d3822312a61bcc1c4898f17fe24fc1e68c7f14fe19ac4d385e71a5d29fe39c87370b76051453f4c7f9976321a5ffc40107ca17b42e585cd0b361a0c4d08bff0cc23432111c99911ee22f40d383b110f61fdc1118389131e31fc1e789a1127e34ce2cd8c308447069c3678223127e30c61f289fb8bda172a0d5c14901c21bdc4cc86fb11ee1be44b28299035624a44fd8223127e2b8e1f2837e93f7030c1d8825913f62b8c592895295c7263c1d8887b0fee2b8c4888d190e721cec5598645174a269c33485db186134661988333174a0174231873699db2b542a8873b0e6e0cc4199846300b927ee06183b110f61fdc5928953079e0f4449f83e509e21344250897515aa27ec66141ab8df2259437d88f70186096437b8999053206aa111c6f10de6088c4c741ab85c22cd445e4149935a06ac4d3814905c62bae3b6892882932bac4c789ad0dda03841d886fb11ee1bdc4cc86f912ca0a6444e8149164a24fc111c3cf12a506ae575898f0df623dc13186f713321be44b287110532346449f83e502920b9445e81a70bda17342e586830b36268432c8cec82930f9412c8879106a1fd444e80c309e20a24111828709a234cc62781ab094a1dfc0a489829a331bec47b82590dee266437c89650532346449482e305c2227445e80c31669346637c896501c22bac4c783cf12a612644d686ed0df623dc12c86f713321c4414c831d179616ec32c89a10e362e72592c49909ce3462575c9ad0dda03841d886f707120b844f9c9f312512a161d483fe93e71dbc4c1438993322db445e40e18df623dc12c8711053203844d68d490dda0b9417188bd12520e2418e826881c31bec47b86f713321c443898299150a038445e81a707122bac3228b251a8e28d433589a1134e166c2f389f295d722f41c488f704b22bac39c40e18df623dc37c89650e221c4c14c82e105ca03844944d4795be263a6a1c139060d0e260b9817d1a990386542825904c621ec3fb889d0186350c6a78911050e0d2c6a3895309ce03841c4826a950b21ec3fb86f10de6263c54289529a9f09645714d4d8b7a263a6a4c713113a350c6a489ac9a970c0c184820f0691352637686fb11ee0964388829904da09ac0b9831d0b7a24a44c782e102fa22f26a3c4c3097e338c5d28d458606083c1844d43812e026c261895297ef0c0c183822d17ed35060c785ba9a7f17cc61642678de2099a69ec2c9058e20ca69dc6390e56240a69cc71f0c72240a69bc85f001600243fc49ed82ee27b269ac2d514e5088e1438223051134ce25183df09a1294626084c3028a294250fcc51143d34c602084209a5f26844cc8d2d8b3627ca695c3cb1a0d34a6005800d0061349e1e88b489a4b09341cf4d238936149a690c24d0d8d2af62f788b082030b3408042b185622af268fc21d0685347620483a907a92bbe2cd8aee9a2f13c468b426782fa099a526c67514990886659817d10c1072e0e581c704420282663c25b0622331a68dc3bb0ca62c1268cc09b0961345e1f285c70db213320d0c59d03421722676cced0c7934561d58d1388aa0f52688cce30989343e14e8cb488070f9420147898f121e42686c9cd07a5342e24d84aa9a130f3c683c507097d341628584c09a0715442604d0188aa14e267fc5bb0b7e18741e94cfd856a2af267dc3cf098533e637c8c58990b1bdc6424cf78206041409d816899eb11cc24b4ce599ca14c2679c6590b7133c62df8cef901a1902676c80d0b7533ae2a5809d0e2933a6301866b0b75339e4ce85951315150e2a1810d0a4d33960ab853899c704d404880b499c3198439e46578cc216fa0bdc65702f5337e229849499bb210c004800d00161f2a66dc4eb12c92fce2a48bf299b304fc0834149829215b44e84cd78b2617842d54cd58016) (ReplayFast.packedGroup 6 0x21ec421887310ce29ac372805110a928be5a1887290f7217c43986e7166621dc58c886790be13fc5508d8310bd21662b784d29093014c431866b107d211e3798b0e907f132c43b483b81621e8616c827a8f370b4c13b44cb95d22cca02ac4cb13c9014e02a887b0dea014a0dcc16f0329052604b827e810707e431e405390e6015443d80530bb217bc0a4808280a721cc42f8b6910e6014c5ae406b869a28c2034c2d90a2a02c4602405380a601a4433405390be170c03584f709fe2154029885080d701ac02a8b0081071e6c437406b80aa21ec3718b3680a7015443d859f0f421cdc3228af110ce014c0dc851310e61b8c2ee8a2080a7014c02a887b0b3e1e8439b864510ce164c04480830dea109455f8873076228dc37185a480a7167c3d0805510f62bc402987370c8a219c2c98089010601ac2ec862310e61b8c51085a503720ec46df841c8f37015443d859f0112021c36486951549014e1e08052810b09641444053897e014c26240698f36015602a8b5a80cf0b545ff40559bae213402a86e90de228bc43b40558dee2b0c428883f10aa217c43386f910b215bc27483e500aa145c41d86fb189e211a02acac30b3e375c426883f10aa1be442c874100d6019c2c6859310d6021c042806900aa1bec42384bf07aa0eac298885b0e46128458186df1086098416b884906460e8a561c83f10aa1bdc4338ac310de1a2437d88470df2219c2898b0d157d2b0e37c8b70907f2b9441f874116c920fe6eb884d166221dc6dd8087010a20fc1d18329158520fe16782e1108e20fc6d985e11bb536ee04480870d061a2443786c70d9219143118dba9bb7164c2e44dd9833605c257cc4e115f1375e3b1885e9bab19543c64dd38b2637462f08a169b9f1c3c25f4dcd83be07740b681989b97196c39b468187921a026e4c6eb135d371e0c4827c9b8b0ec42dc4dc3816e09f26e0c4410a6136fe68383fe80a315440284dbd824e0c1a6ddc80510a136e632885a4956f1ba455b4db7824e14e26dac5e90e1936ce0438083033a069c41f82e10c4a07726d8c107020a023c06e4daf816213026d6c423150a10926d5c2c304f136a612786c29b4f0cf44f04da5865e0c02265c6dd0995344e4e68d129b4707e43204d9d84f609dc0a08d9c9b4309dc196c32b065a01726cfc27b04ee16ec2de814108c6367610e805c9b370c0c1848145041e01726ccc2db05ba010a6cbc465028a01726cac3310e71364e39d8737066629926c8c4fb1455363e4f083410e75363626285b704f905ee374817a82c336341ce816100b93636126839a9723211c0058009001a1ff24fcc1451722083c4fc4d8b849e1b2a6c4c7510ed224a2686cd0d0a691f1641d800b001a00243e24b0384b21bc45814d8784b20a6c1424d85828202d25c8c86b17492bd64ad8b9111fd2b1620a8aa882932bd4562400380060522676c00319d934660018d18943f000c50f41ab800606aa694c0031a5129360018a4c8ccb000c3324a038006280a636c00318d929fe0018a7e94a3000c5284bab80062eaa661c00319852dee0018b7a952f000c54b4c9f8006327a5d6c0031759311e0018c4698cb000c6324aab80062aaa62ac00318a901be001806e984b000c6124c438006310a40fc003103d01b6001806c8063000c0184071800601c2019c003006500d6001803494b7000c52d4c138006304a5d2c003174919be001866e8cf7000c33d4bf980062fe25cfc003173d2ace0018ab294cb000c5324a4b8006292a54dc003153529060018a40953b000c54e49f7800627da4ffc00313fd28560018a1480bb000c02e49f9800627e24f0c00313c127f600189fc9b071c343b88af510dd3606185826e94c70f945314d7f88c60f525bac4a116e935662f28d589afb145405a4d7b8a2a03fa6bcc45508853296100821e97b308340fd40798006329419c806f1af201e41698253042e1ce203ccd79067229ac001807904ee09e41098143174a2f6405b4d7986721cec00183391af201e46bd8a03194a1ce452684650cfa086c13b4d79994a35e400a4d7b994a005419c8d77074635e616b87e90ee21fe26bbc339027e1cea652c339194a19cc39c4ca58672329439d4d6182760e7a652c003194a0b5c3f482d50f8a0b4c3db829900f20ce45d287f91002140c37287390cd635843dc4d6f827e059a655c1390255329619c8ca5049e093439c866b032a09da652c0030672296c1d14c97828627b613c827d05b606523fbc73b0fbb050c13c47c787760edc4f6427186ce007e1658296800f0adc3864005813609c2001c003000e00143ee801f0f8e1fa43ad87010fed17e6312871681b3054c06c42718bf209c2409c6f110252c5e3a98014940b1284502427182fa09c436d8a22940b15dc26747ef8a922e823eac4a1162d1f4e24c84d08fa314c43e6c4830c751f26370870c8f8f1bec00fc01f0f9a1f1c3fb87630fb905e618c817904d1023604c808c8f8f007c3e687dd0eea35ba3e1c50b09851e9e39386de8af308d41c143e183ee28121a8c25905360d44064828686371bcc18d8ca4804b15e41f084cc8047040c0838021829a037200fc003000a001c3e387f3192e1fbc01187f70f92009401087a7003e1f1426187dd000e001400187d50fa51e9e3ee87a719551ea604d82708f4f137c3d387c30a2e14643e887d28f4f)) (q (ReplayFast.packedGroup 6 0x50c05b425583ba076c10982549ca3084c1294bdb8bba2f6a727c2e107360e74124813f00b9392e3078d8a8e6b1cd47254e4d815a09e2725c279015a2992724c337066a0172723c46300b9391629a8531023e10e402e4e4386621e5a720ce3f110a0a9c4404e3f857e0ab446f49018e521c9c4804e31956638c471ec7390e6e38ee2ac81aa9c73083c0ff4e37867209dc39c8a6b0436119433e4e35830609da719c73b0e6e38c633881aa83eb07d40054e2f922e1dd44ab4e2d837606c43194e2b8ee2255a714c76712ad389e183815502553896193832500b9388e39e8e218666387e198805c9c3b1cec39b83331499386e214878e9c3309dc58f827c9c2f07b41804e158dd21bb44674e139c2622c42f589849c2717742fb88b29c2326342fb88ba9b4f25fc29f897080a301446d3416180a205824fcc05113f1365e0288d969b3301446cc4d9b80a2366a6cec0511b3936860288da09b2701446c94d9f80a2367a001c051000533b60288cec9a33014468c4a1f80a2287a0d5c051035529360288a4c8ccb01443324a0380a2280a636c05118d929fe0288a7e94a301445284bab80a22eaa661c05119852b560288ad4952f014454b4bad80a22eb2623c051188d31960288c64955701445554c5580a23152621c0511885002e028800a80130144004400d80a20032609c05118252e960288ba48cdf01443374a0180a2280233dc0510cf52fe60288bf896ef01445bb4ab380a22aca532c05114c9292e0288a4a9537014454d4a4180a2290254ec051153927de02889f693ff01444ff4a1580a22852021c051008500fe028803e80bb014402e49e180a227824fec05113f932ae183830102aa32aa707c5930bba1692706c0510aa6153c02e4e0b827a2ffa704c4ef16990d1616380b106892b1e2ca8ac69c0f08640cc4e0580a206ac39c8e03843609f2669c051001a334a5c1c0510b02160c5c14e018ad22e026ffc051031e35042de84631b3937f64d38353124537ee47481a712f10cb6028832c868b01445ff827b143e08640a283449bf3087410d827e9bef02b416a82789beb01444f0863c99ab01440068cd49be704e45aa4df19be21d943b3897c9be325fc6f6c76b13452ff63b28769124512260ae8bfc87c70f8c24484049bcf17842c98b1d8de22c725d8c581176226b2633c4e915992cfe2a785388fef1fdc4d6871d12e91fde38c872312e519a60288d8f1bca379c330865b0e6a2784334813902862cfc3fb83070c7209f40fc8173032a27b41698c671bda1dc44d3872312dd37b64b887231355319e31c865b0cc2191463386fd136d319e36a86cd0b4e262c3ba891c967f01446c78de713c2050c39a865b0cc219146338de50daa317448289110dea1bf413e890d136e05cc59f4de98c8218ec11781fa9bcf01446338739065e363c481833911f2379462e89110356115c31d86950eee379a633c0511b1e37943958de903561cd422b89671bda319c4b84def8e9218ea633c63b18ce0bc434a87711bcd37b66c78de50dea319a6f5c22d03f537a63958d8f1bca319c17887390cb6379c4b387710dea25c26f3c90b0e5625ba6f2c0510aaa155c0d58a029b1f01446c787368fef014419787f714052dee0288b7a9bc701443358a6d14fd378602883cf061e16e42de8acb08ca086c02e49fb834e27ea2fcc2e10bf1377e23c83ad08853776009843d03f92d560a98b549baf05746dfc1550a6936ee08f83069b6717744684d838c4e2ada6b3c2ad117d34fe3a888d89a6709043634d2998be1c32693cc2d11a5346e0ac809499fb0b946024cdf88e2337a668c805118933161ab82610515329e1058250993f13d42554c418366076a5f9c3570e892f6610c830096e71a2c5304b718d16374a5b5c3a9154d2da64608261117d2d9622b844496bb0a6c15788a096b705641bd4b598a7614c409c812896af015c2b24b55812604a25a1c051001234a259ec59316d52cde5f989450a8a259a599c0d10172041a598cb250a7614c409c845d0ac92c962388453092d2c8e2ed83e507722d8258ccab50a7614c409c84610ac92bde1db8af6961f1cac5814b0d8b2616b2580c4e115f52bc614f8a0695d30144005800d00121fca572c3ff15871084211845b07b12afe02081de956f01040ee4aa58466014e02880529543194456f47a9856a1ea252ec6471a7d28de31b8ab6945f0a7c5b946ad8bb628ba355c051026a01722b0c6ab00ee1ab22aec55d00b215823e3c6e91b71006e00d87c6844700b41114a318de62c92410c7e3104128be3748cd082f30abc0bc487b8cda349a43bc5f31a351df6379877c8a871cac2a148738de633f2437c483188105ee2f0817a90d71bcc66248638de6329a42fc2cb1acd038637a80e090a305bc5ec4473884211cc212484980a2002c004800d0f811ffe028800b001200343ff40d98126036241fc05114b9014e0058c9e80a320fc028887300a62d64431408986521cea043c3b10b810146028885f167a022404388490d950146028885100a6218c42f86191679219e0ce84b490ab1bb418e84cb85362c8a028c05110e6132c4248866909b0d4c0d38d8680a3217c0288b548997217c028884d0eee21ba028c85510f6014443584cb0e6e21da43dc84916c9219e0298b5710c5215637a80509087069c699405180a22ccc43b4051945e) (q (ReplayFast.packedGroup 6 0x3ba603a82570026003c1ea80590252343276ecedd1da129ee4b2899914f624fa76ece15186e3b7475fc75512ed3aa6466875511b5073e0dd825700ee01d4007858113be14c468684310252015c09a8137026607fc0e78dfb882a1302538c25b14e1073e00983d50b6a37ec37e86f50c6605c438081d1039e0e8c1bd4dfb8c36180c58fc1710e0206f20ddc013163e16d40dd843119fe0f4c30c8eb298ff040c082813b017114de6fd88ae83772c7c2da825700ee01d4009800f13ba0e140dd8c7f19fe016409485370af6120c31d87370c3a38b630b8ec31d7d31fe12b8b1f00ea01dc4ee8385070216d463f8ea9090618ec71683cd1d363b9e520873c9dc3392476fc2c304ed3aee47f849911f938b600983d31c5a3aea754c075001e14dc09481371d5106ee2da807700261a9430381bb07a63aee0b8805b03fd31fe03a825700ee27741c08a9d1d812c7e12b8075156a003c00983d900b20ff6094853886ff2ad429c425780ee095c68682ff06fe16d430d86031d750dfe1fe8d0d05f61cf412b80130762176458f86230c4a182c1ea805b08aa116c6d189dd0a6215ec7708173033631fc37d8a371dbe24f44c68963117623d444d899707ca0dfc66b4edf96fa3b7c37485aa946f26844d68a37131d3b86298857b0c16120c6d186250c46343417d873d0bb23b84772cc211db73b4476d8ee39dba3b7a770c62500ee158276ecb7d1c2a3b7276fc98712b2261449983e515dd3b762d58a3711a605f445a4edb935a3b6670a8c369d631b847584b1f87fa343417d873d04ae2c7c760c5d31cd53ac6371898c8e331c64390899e9d570e4436345d39d3a174c4d44e9d8ea21d6c4c04ac78dd22b1a666cccd13392c7e686811f00ea004c4ee843107aa105420b86270dfe0dc402e836102d2130458f8db119c6061c6d043fd84ae004c1fe86230c2e0f5a1fec25700263b0430c861b0c060f4c02d845b07fa3a742bd8eaa9d3b095c76083fd002618641e984550c06186c2da80771d3a14dc17f8171037a0d6c76b4e6b9cd626aa1fec6190b021a8475883fc9d83095c00983d9156a0f5c02d845b0c1a189c7604ed79b123b564d489811da71dd44934ec18a6215ec2c08eab890601dc2b0835b0e11174e3aa897e8ac30944363429182e20a44384425780ee3aac68682ff0dee095c2da861f1761095e75585610dee343417d873d023e0bfc2e9800f07623b042bd847b1b463b4c20a84170c520f2c260825700b93b4e2ec8b7396e63afa766c2db1c693afe49e8ecd13492dce75f89a71326266c4c4895f1d8e2dca760ceab0ac21bdc68682fb0e7a047c17f85d30026003c1d8853108620f5402e86f9082a105c31484c104af095c0c38ed11d7e3b02768c98d132e22ec6f388d89d83269c76089a49d9f26b44b1856f13012a8645e898f13322a8446d4ec5934e257c2b7897c84af01dc03a821f04ae0e441c9835b184236c405a45619d5601dc00985610c3a16d4302861f07a611547624ecd92c6267c6ac89969d97257c76384cc9d93269c4c98ae713353b1e4c983e512713b1629c82ff17631bec0de81708ac33aac2e9801307b22ad41eb805b08b610243088629176215825becb7d130e166c4c24bb18a720bfc762819b14de1bec76189a5131a265c45d88f5034e2ec2762c0771d753b0e75f89a71d831d544be4ebf8ea63ae275ec98312a613844b24ebb82e20a440de4eb98ed6260a75bc9a70eae248a75ac7190e362682759c7371d3515866d1856109093ac62da807700261c1c29885350e0610c417f83d302e218840de4eaf92c215bc4bf4eab9d563432756c9b51315336e4c18cdb13553aae17d8ea98e7a3a6a753c27704fa0b6405b4ea594de3a6a2e8c5d102e1174e2c08e9d0dea174a751c76d0ed6246a750c6e90dd6251a74fce9f1d42222427689449d431384273888e9d3f255c4a084f911153a7674e84311c453a7629b82fb0e79174e74e85b50ba634341e783d105fe0bec08f86fd0c6605c402e81cf043d174e74e85b50b020dc403b86fd0ba618840de817105fe14d22e9c01307a6115429843fd8b6a004c1e9845508b614dc24282ff07fa174c0b84e9d9d3a0bec6864e9d8b021bf4316862b163234341e582ff023e01740c0821f039e05c274dcdf1134a26a43b889808aff047c37c85350afe398c0048d370eb6334a6ddc05d0872310a0a9c63d0cba2fe41968dba8127054c04980dc9d33265c2a2896a9d2f016402d83469d2b2cec4ba4e938c3229a2748c4f7130536d615c8db49cc7002c7314e8f849e183c0ee4e8d93ee0cec2ab879d06b604941cd839f059a059a745cd0d16f214e2744c55119861cdc3308a4d026e0504743cd0d0a722de42624e858ee61d944948a9b13593a0e36386c1044a082c30d82509b133624492875713553a064d784ab0936255273fc3bf083e114c1d74e7d80ba39247264c418306310273dc4611c9139e60c5827e9cef02c43e14c6f821a31ba73ac6071bc12f2e5e585ba9ce71cdc39d833d149939c62618acb0169399612181d487f70fec01a4e619cc23992737c35b060539b6624839e9cd726b43b389829cd31d944d34e6784521b1a732c15d090608d4731c009001a1f92730c48302ba08d40054e5f92521dd44c14e5d8d361d3a72dc4411bd1396600680090016200a72bc7750ffd3956232805c9ca7) (ReplayFast.packedGroup 6 0x21bc298482b956a20aa2bdc05b1bd114ce11a863a86e314cc1b8837f8e7a0bec19883331a0201721b8c1bb06fe14cc2ec837107923a2c71681270e963b0430b86050c3e1bec794437183760dfc2da85331d6e15ec2ec8b210c2e181430f861d1e460dc477e4f298ffa1f8400a87b71db21f021b8cdb706e227745c8800d109233543f08ed900292c860dd85331d820d845904eb780ee08b41148b791b6e14e403782fb023e0f1c75b4f0d801211ec6db4e2d94163cac2984b218af60dcc590858117061ffc3b48ae896430dcc2bd8a0b1e5627743ff8ae90ed2334a299c73706fe3c3429983cf1e6a181437c8e2c95df39245904a1f8586287c13b45339e1a30fc299857b06fe16d42ec8f29070a01dc5bc8f350c2e181430e86f90a7207fc1c58aee9d8f26b475c89a695df3cdc79d8aef0ea6243c4cf895112c6265c79c88d895df266c4af89931d8e2bba79dc9111342254c46d899912ca3ce612d8f089e6f3cdc4a886f311b13cde37686eb118d3cd67868ec09087267449d8995117223cc42189609e533c347944f2f9cd226b44d4875913493c8e22a83ab07a53c36299837f03763c341e88e8b0e921bd43a5853116f211c4795811d00ba348474d4f0d8dea1d2c2988455075615e41e94af591ca2bd44554ef39c9209f26e4c4e10a923722299c57b0a663c3217ac90d11ae096c17a4eb7843e0172575ceb71de62baa612c6e50dc22542299c74b0a6515ee03a8b7904ad15e630c8e9a8a671c0429a853102aa2de403b837a86ff06ec1bf8dd70a663a2c09382fb023e1cf479585310af20d741b0857b1d822dce2ec858d184a120c23a83c1078a017437b8d2116e515ee2bd8e63001a2ba43aa87f88af30dfc29981bb1d16049c795853105f61cf46eb83b11e5e3c8c1c1857900ee08a403783c11e6a1632618c1a718613cd63818eb50df21b1c3154f238bb20dcc4ee800d1e453cbe1b886fb1dad3cae5bc83ab00e114ce39b85331e5e3bf270ace151e553cce47b82a111b53cbe2998dd71e5e0e14798c077046a08a47924f2f8a663ca2796c68b0e893cae4c686f111b13ca637d8ec09e1b0e04786807716f214c2793c99f0d16265a792ceb50d8d14ce3a585329e472ba43f087b90c961ba46164ea39d46248c3b7897c9e030b6413c4eb5882230de22d84948a670dfc745815503fe14c422a83ab0a650dfe1bf8ab51d6a30da772c707184930de61b81bb1e023b9477e4f218012005278fc4f512ad3b960dd837f186e3c7c7808ab504ae073c1d885d90c46189430583d707b6003402d85310af6120c0ca86c71dca094278ac7551e2a251278fcf011d813c763a88cd29e03284455a8257076217644ee800d00122ba4617c7e10f72192c6174ed9834e34b261bc37f156a08d41ae8373045214e417d873d186d270e4e188f3053624924e1c9b9138530de0e783b1142217643638f01186d0dfe76c873706fd3c6e54b83809e2f1d6c4be4a5d934e260c3b889aa86ff2ad412b8f1706fe29747608f198c463bf278bcab513ba20ae29c800d001220ac1ec4f158eaa24c4789c9791e231fac4ab4ed98e6e3b62786c37d00ee3c32787c6ef0dca262a783cf070e4a1c844844f0792221ca44d04ed9956a14c4783874b1df939a67348ed9135507fe04881fe9e033bcc7804f0d8e0e1632785c9a5124e1ddc4c04c3f987e243c394899e9e1312645ce4f07845208d40e786c69e0b24fc4cc87eb12c93bf676189ad134a1d7c4c04ef5931e254c49f89ad133230d44024ed98ea6268a766c93709f6252a52ec3d707b6004441541cf8822116c1ed41bb8376375c0058a5d1d9a3b840e74ecd8b6a3bd20e7ca5d0376073c6eb800b06e63a2c17d873d023e0d74114822d046a004c1d885d91dfa3b3477f8ed91e0726b4780c9a50ec2249a76ccef31db13b3637b80131dfe3b3431783cb00ba061c10f4eff8c461b1c22d83d49dfb297474582fb0e7a06ec6eb800b06e60d7476b4a5d8376375c005822d107e29742da81709cd31d447344ef99df23bee37086ed11ad3be64d486e711b13bde4c789ad0dd230da778c6f10b552f465e88ef1131929767708073039e004c0078e8b025207fc02c85339bf60f520e7c1bb0026073c52e85b51bb23bd4005812502ba14cc5bc843903f20f4c31e86070c321ac277ac2311ddf07cc0b84dd986e60dd40054a5d839e06ec00983b10bb20f6455a83d700b6368c298815d001620fc0f9835d06e63bbc314862314ba29bc6ec4a5d942230dc779898d133e22ec52e89a49de71d4c75b4ef1933e191c4d24eef82ba002c1b9835d1dae3ad639e82fb0a713a862ca85aa986f30dc4d647199d6a1c620e7c1bb1d4216d40e78b791dc2002c0ae8ee11b7e002a774ca0f0e4a243a770c235045a18f20e7c1cf1dd205747704eed8dc21bac4a74ee98a660464770c00b107e08b40b84ea180260f6455a8059039d1c6638c89ac9d233a444a94a119d422634377895087fb26344d28a11133d073e0e7825782ba055429941cf801e0ff20ddc2570376073c20a8075001e34340ff84c085233b84059818700b907fe09a8128839f01d412b8077039e0e141c081bb001e3ba42da83d11dce1c14776857b08f6120c31d8e2d1a1a0a44094805703fd3bb660c807500ee0e14382800f1a1a04a437d870700ae07fc1484eeb937a24ec4b084e912fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc1bd837103762aa430c8ee108c214f4689836b1536159409c853b087e0ff250fcd370af71d9c574437d802211042bd437b86f62d841be86f902ba287a781cf031e3a25f43b0891a9e3b1d7c3b189229e07260c4d3877712510e063be889c86fb2d841b8837b02ba0df4760858d00ee2a6c1c0437d96c20dc4781870706f93c3652e8f0d1e37268c78cc75f12fd3c363ae875912453c0e7608b618e960dea1beca9b06f90dee0dd8b6106f53bde5758f029baf09f413b82c7016d36fe4a789af12c12d6e4a7889911ae026c25648438286051413e437b83762d6c1bd88431a53154477e4aa180ea375a421c37b03762d6c2a883710c2e3b021bdcb5b06f61bd40dd838b8aa23a6a1bdc1bb06e22d6c3808a710aa212f41e785b50bb2186c30186170dfe3bac5508eb500ee0dec1c58ef91a52210a550ce0d1b7e0da45e88aa09b7f29c46f5837a96b70dc42da81bb08c214f45548ac519fe102430c8b5b1d36155c6df8e609ccf1b9c37288c696b7118467f853d0dfe2d6c730ca9b1a2726c41d88c0b9816344c68ec97f13461ddc4924d1397fa38ba605c94d128a1ddc48a4bfd8dca26ba5adc46119fe3a6a299c53317fa268c3d5c76d124914ce49389a90ee626921bcc26117390dde163827a86e306ec1b8837902ba14a42998377139a1d26241800c86ef0dc40dd83790a5214cc0ae87491c1a154423083d508220ddc77e874d103d0dde3118ec102ba1d342c08d2106ee0dea3a4caa7002621bc0064379837615fc3d5855106f21d2477e47c7841e19023a4c5510c463b021bcc1bb06e215fc3d583c11c1a154425e841108c234741d885d91cc20de41b583690e92184473386a700161f1a3a4cb5b0d4e002c3a44b5b981632a43a4cae90012344a1bcc7011c1a1d246548def1dc214b41bd8b5b06f1399e6058ca90f8f2ba40048849002a1ee42c987c69cc306ec1b8857f0822118468e8695139a0f6425e85511c1a302c6548d210dea0ddc770837b16b605541bcc09500d90aee63082bb12490dde1bc837707fb2ba40048d370ece334a1b8c3fd06e205747308a1f0df239826f5c2351ccd0dc61fe81bb06e215447308f191bd53b9672482789d873b0c4c08763124d3b0e3ab8755123539860dd837107fa37ee2a88ec09bd706ec2bfc4611a2a15fc1ea4dbf9b7e1c1c26e8b7902b2375e03b83849b7f13745aa853a87fb1d2c1fe4db995d230be006800b001230ba1fec1bb07fa2d8600883ab0af50ff61b88a71037638342a8846107aa10441fe8aa10dea2d845e88e9a9a031bf45be4c19930213ac4b14bd18d4234825b0c70106f52c4e758898b0dd226a2550ca7116f200242bd4a7180ea05545bc853a87fb06ec1b884110aa208d411486f50d8e3a6a1b8c1bb156a2a9c008825706e20ff429d4a1f8b1a01dc37d838487fb1d2c0ae8f1b02ba01dc2c68707152e0df21b8c1bb08c20f6c5538ab507620dc450885d91d82188c3088ef716fa0ff45be8bd114221d4c2d289888f572a9c55a857f802215ee12b853a86e3004412b874b0a75095e09c8155025106ee0dd83710af6095c2da8ee1143e1eac1e48dd707a229c45508f0d00e23b0430b86050d6218f40f8805d0afe1632550ca711dc2282c722853500e207c417d863d043e1ae42e786b094e31d2c72281f10e9218f250fcce106620ccc17c805d08aa19023d5c2570f56287c30e8ec0943f287c1b882571dc21eac791863b09062c4c7604a1f8f560dc412b85b51b8214c421c8f2319fe186479747ab8e9615ec1ba836106e2095c77085b503763704505853100e21fcc21c8f2319fe18645fe8cd286ff0cb413e42578af60dfc50f82571bae15ec3d58d011e1a0dc40dd8a7107821f943f98ec10c462c5a538cd150a720bfc3204a1f9bae15ec3d58d0106e20d843a685810ffe273439b8d370ede2ba2415caa1134d1eae6eb857b06e206ec6e08a0b1c8a14d429887b903e20bec68a873d0f5618f43f2806f10551eae0dd83710af6282c6e0806f00e2375c29a82fb0e7a2ba472281f10bb237040378dd700e21bf442485930dd20ec431e86951b72005212bc57b06e206ec55a82571b6e14c43d5863b0e9a3984241800d143e190417c873c943f0f5c415c0710fe63c7431186110d611eae11a89cd00dd15ee39b882b0af60f240dd83cf1bae0dc477083b10b6a0f443d5886f00121fcc50f8ec10c2e3b0a50fc57b1bae0dc44158ee103760ec42da83c9079e0f443d5886f00121f642ec874d0afa1bf431e88031d6a34dc42481fb07ca13a410586c716c200523d5cee10696176429a8531183204240ff8129087e1eac2608057026e137c6f5873d0c7a1fcc38f8dbf07020e1450f8a7119b92c4e30b8b129b7f30643ec8531087e1bfc37e86951006212400a83e516c234da2bdc37110563b840dd8dbf02ba21bc00680090af6187430c80151bf61cdc5744dfb82ba00243b28cd29b7f0dc44158ee1037637042bd861d0c3236fc60c87371bf5306660c80089bf71fcc689c7e90eca00522bdcf230af60f4a415cd0103760dc44158dd71d6e3b940048d0d090607fc6fd8d129dcb34040dd83711056375c79483851e6a0f047724f359a2a14e409480571bd13ca60dd83711056375c3a58eb69a27344c31d4eb78a6214d468a81ff1bf53406770837096431b9c37188ce90572ad412b85331056) (ReplayFast.packedGroup 6 0x3bbc0054f618b6a06ec0cb8b3f1b6e29bc752861907a6016476a8dc3864634d46e14f2b8d2a36ea358c63b1ea61ac2752cea503752cfe22a8ab5065a16d4180830306fe049c35581f103da3caa0ddcf85167e06ec7c38f851f1a3d82614c07718513e363118d1506fa11843878f8b9e6213027c4c06f00e201b458b4dd38d12374a7c3c1bb1f0a0f5c3118f609f0b3e147448f850376187455487369f0b06ec30b8f619ec23bf27c1cf311d162de403a81fe991724444cc8c8b11793d8637a81ba9eaf2614459891f1026234278fc8b7124620244784f0b9162247440488ea9d473a8c7854c81990224b478f89408e9b1d344a44a1f9ec2258a3a6cf57132d080613e827705ba02da0ddc1bb143e08042a88aa90c321d340dd8a1f0402154455486190a7a2a6c37f8d129f031c044794201837608042bcc6031d3508067608a1f08c206ec2da81970bb215e41e78553097a383437f8e9b1daa186c7be86830d461a5435082011eba083c7c08b830a760dec58f81230fd13e061768767132e258c49e8f7f964e267a176c93112ae25e4593897a840309341cf839b043e3bcc380820102c60bb27becd210e9e11d475a42018d461a54350800b040115e62bc8aa8943f1cdc50f4f7b922226844cc88f719720de27bcce490f3532de65b89109eef243c481854911f93abe75789aa997332e44a94a1f943e3b027bace830c793dce4d586e113593dc6124839e8fa310fc3e8423f847e087a3e6c43f0f993dbe46d82b312513db610a8346943f1cdc50f4f6b8a6a14e42c08b789acb25f43b9891a943f287c74d8ca98b0601d46b2853508aa2de434a8ca89ed33d3c02e4f678d2a1d3a50fce9b143e277c75a81bb0d2a07d431e86c71d06093412381fa943f287c74d4c01826e300250fc1971daa3d7429885811d6a1d1c3638247143e2e0a7b2c8e1159a23b27b1c94912822514633892a9ac305046b04eed9dda30944d44f6192ae15244a04f5f87360e7c16f8bb89ebb2de47a385810e9d3d6e40488f28447098447941ad835a031c111408f811e00c27acc6e3128d06ee59f81ba9eaf15244bc4f5585a609ea7a9c63b045e19027a8c2a10572220258bc00915d2002c58b8e62949f258c4a888d9149e226a7a7c6a903d618f20ddc1bb1d353d360c582769e971d4c47842fb85f63a2c0ab84c09e8f11f45bc4371931e1b8c4d541bb86e206ec3438dca9e7f0d0c1078df49e73262c37888d69e6b23e41a988dc837706ec76041f583ea18f20f7c1ef0c8132a608c812319520172798c53102ae14e2653cd150c621a4c31d41bb86e21a540dd8461154e38341ea84111a423b520ddc3710d2a065c4ef81bb0822329c3a78d210d8e160c123863d001607ea653c1bb0c4e10441b886950c7a1b1c1128ca6995332a40364ef792c6265c566893c96d32e1c5b44ee186ae238a6dcc2ab0e19055e0ab81fe86e32cfc1b849b992fe226427c894e903726e44e188be86e30dc47604021820e206c01081029af7262c49d89611a9226525b9cd1507aa1184298437186e22cfe39b86878aa22a9a1b8c1bb08221c040cb83b10bb23b541b883a90c231a8c12386c6875316042c18b131b710dc637f8627082e2c643a783cb0d461a8435c82fb16f2154c25e853b01260dc41bd814b074235ec176437b801204a21b8ce4900ce2ee41cf42fb8a623adc03a8b7883771bf468a83d507ae18c402c845b08c22cfc4ee8d650252002435182450d8d065e0dd846106e20dec308874914e2065c2da83c90c2e1bec37a8ee100ae0bec1c18bdd0ac90bfe17f86890d0e264217fc9930d16266a17dc35d05fe0cc477b419786f606ec79a85510d7e0dc41bd861103763cd437d8e0d097a1d2453880130c4a1bd47988383064a0bec0cb82d704f10bee0dd8f351c1a0dc41bd86110df61d2453883ab07521bd479883830df215442a9801300222dcc17d4f3586e20dec0dd846107b6188c37a8ee100ae36542b24ee193ee3bf2308c1bb08c20dec1be86110b6a33fc2a886bf8dea3bf2308c1bb08c20dec1be837107620f641ea84bd0aa218a430886bf1dfa0d847518ed08d7f0cb4388827886fb185c31183d486f70dc40dd837d06f63cd217fc22d0452087a17dc53b05fe0bec10f86bf1e7d302e29d81390ac90df61b8837d0e9206ec79c838b18151d261d586411dc2273417f853b02ba1d22605c1bb1e720dc429e83b11e8e3d241b086ff1362302a7a4ca971e053d1e1b8837d14e22c6476083730b0200327a2c8eb0542233a79cc1bb1e72154479ac3711e6a3b027a1c1f10c813ce679c837103763d066ca89f69e7f087c6f586b9090a003279cc37106fa0eac1d481cf1d820dcc1ba800d0b021a84242437d83760df42a88f391d813cf630d862707a929c60ae8a709e7306ec1be855106e23cd61b08ed59e4a3b52794c6950c793c965b089250ede25fa5b0c76710df1da448d43fd82b22d0a1bec1bb154e2aa430c8371154e3a6c1bdc9f70662330a1b8c1bb08c20dc42da837b1dc20ff41be8b610c2e34a467f437d80260df4437815d00193c76294863b09061ac2562c4b715892d861fe8371037637ec55486190e9b3b0454d8f0287fb0dec0dd874d0dea0ff23a6c5290e9a18ea1fec1bb06f60df41b883fd079e154470686fd16c2186c74d4b6186f618cc34a863b0c7a10fc1058f2487fb)) (q (ReplayFast.packedGroup 6 0x3411e8e1f1ad329041cf8d690735390e3ac8f169c5b066c29e8e609a3b347470fcd650eea385e3b88922847f1f4411f8e15953a311211fc19b0fa227dc12285810b063ad411f800c8fa3091476085830fa10ea60cd855107523a6a6e1c6ff1d810ea66e1819b0aa209141e48e0d07621764760858107523ad411f4dc3848a004c0cd8529032e27c43e68f53001a160c0a88dc31bd2083c105839f188937f67878f59129d370e2c181f113ee3b02122c19b0a5611840cb8d9b0375066e0cd83ab0e6e091429849c1921e258c47a87bd12a1091612286bf1381352e4a888bb131a1ea444d4d2786460b5c6194b059a4e30b458288b498670c04112839a93e724dc45a88d31296001444a41e99c4a07a402e42fd848e0e7a122c19b07560bf44e086230c2e00444f989c10e1e27040cd83ab048a0bf430b82fa93e70f6c02c8c330a710bf639b82fc8ba33b0c2e7c9f313590bf64e086170c46173c1ed805b03360eac67286f505fa1be4312858d00ee174217ec9c10c16188c30b819b075609142e786f50c4a004c1ed805b032a0ec42ec8c210df20bf477a45cf83360eac29c811f078a01744e08ce50dea09143058617032e0ec42ec86f9146e1d0430586250c46185c2ec858d05fa0cb42e744e389c6139c4434d19928e16b44ac4d138c962b7a4e0c19b075627042984cbb849e0b2c1cc4ca9925613fc4a24ca793ca223a629c8e315b622224e0c737138131165e489ab124a2f663b1897e9793397c3ae875b12352cfe463817d1151277639e83c51c3d27060cd83ab19ca3b043e8ce9b0b02003476a8eb50c2108fe3518d3283d307a411f435391e60d4c49247cb82fa2b1a3cbc4fb126118fe4e082a7055622922e8c00d04a22c722e7cb1d04160c02122cce50fa23d4c006419b83361cdc122853108aa0df435f424583361bd439b8efd03360ec40748737048a1bdc2ec86170c4a3b72297c75512f614dc57389788693252c199c8ef12ba355c44a42fd9dc63b42122c24503760ccc17e8197037603a422a852f156a34547128415098205046a542fd832e06ec0cd80e90c3a0ccc79184550a5e0c2471281f10e1e352c0a08a50848b06ec0cb873d048a1e5c722424583361bd4122819703762f0c1a48db71f1109160cb81bb17861cf40cd86170376188c68a8db70f7218943db860b0f820ec40748e1516da1f2a0cdceb3032e06ec0cd85cf048a174429c82fd0c7e1cdc34a8ec08ba3115455a8d191c4a3b52122c1970376066c2e78737048a0ccc76b84551c49173e5e1873f0b9e282c72287e90fe607c43a88f290fc9173e5e183491b6e3d821a4c52f06050cce29c82fd0c8109163e881bb0d2a18f475a81f11b760c9c7ba419b8e6e3b041998b3f0376065c7b581251d66066c3138d1513ba002c35181f3035e091411b419b9d6606ec1998b3f033603a40cb85d90c6210442e787371ed6047c1d883a90d4607cc18086111a660d222e7c1bb032e173c0f68bd90ba12cfe39b819b0b6a0ccc759861b0ba23b0258ec47509061b1a2e8c1bb195217442c08eb51889174629885cf16f207b403b8b1e8b9f14c429a8455023e0172199c1bb1c5a32846db83330fd2364c65d4333837638b46508db70fd20ccc00a87590fc90cce0dd8f6b024e1fe43f487710029066e0cd8b3f066618343078ca68667066c0dd81971f0e173c39e8e430c760ccc22a805c833706ec07485d9167e3acc306860f1a2a0f547458db700b6066c58e88030e7a0bf42e84bbf853a2b6a58ec3b10f961ee43f087b70b2a2c725b9c1ed02e12cfe30186fd0e6e3cba562c999127e259447b83891139298612c8b9c8d4b37f447843d79eca2392074c1bb032e03a41eb8461097a383426bc32d17920dfa1ebc3d70e1e135a2b0c3e50d06298226bc3d70df20f5c0dd80e914de135c6d78197098215845b98d150dea3bf40598c4907aa016c672858d00ee120c31287111dfe2efc1284561815602cc37a83cb0c460cb402e8e171f11135e2da83d10e2236821ebc1bb14de03a40cb83d7082a12ec5628d1507aa2dcc6db805b08b62cfc35284d700de1fcc0fe83010646314a26bcce509ae1bf429085cf0b1a01dc5cf856103061e822b0c5610c692e7e19180668d4b339435286fd09ae163259fc631167e060c7b04b3f8c623d5476a4ac58b6a0f441bf43d7837629bc1eb88038dfa3b021ebc0e9098202ac0dd8a6f1ec206ec074819714de36bc26080b301562b144018455079600fc3188ce51d360f5c4ee8ec090070cb4401805c958b3a6c2da83d1188e0cb4401c30103da3d821ebc183001607cc0d78245060209cc0ea40e98376065c1eb853d08c22b145538aa9065a16d4204861d0c320c0c13e82771086049c29580b701d2370c26e8d1287af06ec0cb8b3f07ae105426b870f0a35135e26b85308fdf09f407c827687af06ec0cb8b3f1b6e29bc1d88b9f07b20f5c02c8ea50c46200c7c486ff0fdd200e40183231d45200e180816f04011fbe50888010fe61fe43f788029d4b06ec5378ea51d8131160058eef188a089c3634ea5832e06ec59f8a6f1b6e3a947b089dd1952002c0f9830106463b527b0c7e919771fcc3b387f8973f06ec0cb8b3f1b6e16d47b0861f0c3a33fc610804500b21bec2988ce50df21c4465d8db1173d3e3e47186eb11e93e364d686eb12a53e1e37e8f2e9ddf) (q (ReplayFast.packedGroup 6 0x332c2c084949bdf016402d8f2a99971a543a78def0a36332a7d9cca900ae1a541768df4985f015c617423786d208da7d8c0ad1e013eb61b585830e9d32966528fad14b93ebe04c801a9f5b32947218f1a9f57154439d8737065e06ac23184591e6213127d4c5931442006c2d24fa78a0613f44a24fa593ee09241cd4fa3854223c27d0c515097d3e7e2aa87369f3b0b4c19c8f4d13ed3e6e218843507fd37966f28d8e9cf72604281889a9ccb1d4c4be47b59cee3e5473d8066835f06bc732454d809e1ed42a64ad985422b627ccc13b027a09e25f4cbe912993e5e39f83a302ca29927cac5151b5d3e4e56f88bc9deb197477a4f3d9e7a398c3f281f71b793e4656f8994994705746514f898b5a25827c2c22d06053df635c8247049a28dc02e843109093a1e2a88ab31b961cdc5328b77026e3a1a7b8c67306761cfa7b5c6730e6d3d960b98a229a6f003469b4f619c4a0d741cf4f5985a6062c0ea4f4986960d3c1ab89251e9223ca7aac90304b623327a4ca4105962a227a1c551097d3d06040807b10ae0f94202421f8cbe087a195c32b1e993cf628d8f3d001505260b981489cb7004c72d4f3d8d3207d278bc441101d3bfe05287a09deb10e46d14eef8286017268dcb5b1a360022773c11f0a75087e195824b03e2062c10f4ee383561cea76dca371a4b04946a28d249d93368c5e184391c491a3e34783e90b8d3b0e617805c8d230cb434844678cba10e424983cb0a9e119a66ac00919a93ad60d5873c8d230c0c180811f162106960d286911bb5114622885a4962307c402e40b98bb20ec458880b8837308340dc47ad80ce271c724846301710ef63d683bc9d4710e47734e8581561312670ce85032227dc6704e85843219840c481ab087237a24e3c515138d398606780309c5b04e429d4e15918a0a844704dfb918e0a844714c2f816630ba6bec1a706ae0a7425a4d7b8626096c1794d698b6202e26b1ce251cdd298653088f293cf0c944f3435386a626aa692ce0d0a693186630870c846f1a8c1238236891f123c3634cd39d0a269a654c9f70e6d329670a8ec0985f38342624c0b87de0eba5adc12714163514181853b1c1a051422b856496af13146be84be93ab2754038419b901a066c0c94b5585aa39f251bc00919a51e9624c8e088f2f1a646b1451b887e1a5c31d42fd86ba0bf221dc4bf098a02c42904411832216fa050c0650f4a02821bec2191c190c1621d800c85d3016c5ab42bb995213dc3cb423d915e25ec64688e883d30c0c183822d03f9066e10c8304832f0b5c40b40e981721bdc05c86fd1ad23b0205cc0b90dea02e40748411033502e607480b9156a066c23083d9047a146c29d89f70aae004429e819703d21bfc6ca8b55025201d4039814b05760df4357874e857726c46fe83db082e10541d885d90c4e1ce4380800314820ba408282bb0e1a2d6a0f4c0e901722ad40cd846107b208f428d853b0aae27dc008819703d204a40a58a370c5a31145208f70946f03a405c8ab5033611841ec823d0a3614ec008855703d204a4039807513ee0df40e786b31a42311228dc0e9017208f458c40b981721bd40cd80e9017210462308e6086fb27c4176c20f0e7102e660581e91f0a065c0cd853d047a03a451b8557075614ec5aa80110252052c37f8a9b1c5a26c41e1851b00220ec42ec861b082201143a780030d0602e407f8b5b06fa1dd41764c0b83d23e14008819b146e155c1d5823d0a7604a4039807513ee0f0c00985b508c2311454e8a410c661ac41248ca497fb30e465b4bd183561fba5cbcd2500b928de0f48f85075603a411e819b08c2302a4e6c8ab12b6257447281a7172d0df648a8bfd122d07a60f48f41033507a60cd8461032e07a402e811f1b3507a6074819b08c22d5a0ddc8a9034e238a074c0e90dea3a8c074823d0336118430b86f906fa004431186251a2a154470684bd0aa6065c1d885d90a7606ec0f4812900ea01cc75a86b31a423b0c51b41e989ae3b6a0ddc0e90c2e188c68a823d0a76066c230837d0aa238340cb89cd13e23d4c34b86b9041e00340a5839f0ba103a60cd85511d3637ec0cd81e90dfe15447068553047a065c074801107560f0429d81bb0252052c76a863104962c4c2ec8f7d07421a0c14c8eeb0e1a35ea208c695139906ee0cb823d033611840f480e9075638341e086310a7615447648ed481d337ec0cb819b08c207a42a88b131c1a0ec42ec81bb01d20f5479e8d9b08223b4429681251e863b543088bd1185d07a60cd85511d36066c2a883c9079e065c6fd86ff037616d4706855308c2366c093852d024a3d0c0f48ed49dbb166c2e541e98bb23df429481e90d061a840f688491cb21f6459387e09d93092c7128f5e9d6700d401884dc9bf737ec0cd4529849a389410f423d847a1bd42944ea59462223a294c19b08c208f42948e619cc23a8e7a48efc9cc3185c31183da8a5308f40cd85511cc21be42944e618c161f4637e8efc8a5308f437a819b0aa2383429481970ba23bf4614824d163a3ad42c68d2102a21acc3e3839e875322dc4c988f1034e3b22122cb85118e1bbc467423f91f6229c49a88e11012244a11ec7d1047a15f46b4423d847e066c3e8855713ee0ea41228461032e38b411e86fd1ad32a5c622423d8c5a08f44bf89a30eee24941248d68847b390c52e85810b06) (ReplayFast.packedGroup 6 0x1a244d64fc991b63ee64a989651f6f2bcc44e4fb3832237e42df4f9f9e1624127cec2ff0d0a26827b2c6fb00553d5e4bd89310b362aea790c00b1e413c7e7248f9907393b861dc893e9d9b00247e449ff80561afc01586f513fe2ae2758cf57120d38ae4cc8e298eaa25e270bc7250dbd27fe01586f50c46189430b85d913fe00ac31286170c46385c49e898d1176164c37c896307ca1bec7d9402181620b7428b80209c2f00ac30b8ebf0056188c37c86250bb21d54498895707ca1bec29b85ae9c132da436f4b099156245c46482af04b62c226dcc2d71c9205261dc8a23029212c2665cf6504ed31860b6803295b323fc47e88fb13be240a55dc8af12ae30c44744ab992f226643aa899693ff1be44b2893f0df60f9457049df8ade1faa4e6c75512a51eb62e587ad139926d677088fc8b9713245be8c3f14223dec2e58a75114e24dc64688e08b97172c34583e5116a27ec47747ad92ca1a2c4ae45cb926e1a2c49f457f92961a2c4a9402b994a00ac2e584a5890a12944d1897f0eee2dec49244a5890a15fc5bd84a48b97172c74d462d84c22c322e5c02b194a102634a827f93be04c63a78ed51bde3eb47e9800b001200343fc8767146d00ae01584a3026209fc204862c84ff00ac2518ca50dfe172c30c8b7d1bfa09fc01584a30b9618646fe8ca50dfe26c409885d9153a2eac4fb8a7718c118ae481877511f1172e01584a3026218c46b48cc30cd63f4439b44a38aa22eaa098c02b194a04c431386210dfe2df46fe8fc1094624344ce894f12c21ca4272c4991995128e37f84e50afe129425189930ee225e22bfc7730eea25f2252ce171235128e3808561094638ac252456191e215363b888e889cb242c3b889028947139439484a289cb266c3b8897a89472df42528771094512964c48bdb11aa3e7453544a384c216b44a24131805604c43158409953634721dac6751f3d04c60158ca50dfe186c5be8dfd026209fe4ca8961131609fc54e89fe8263329430d8dfd05761c0409843058eea247a098c02b153a00ac2ec8bab13ee29dc40d870c805732942ec83051d361bfc380802b076a102430c8eb11daa03c42018411026226d441984eb130222bc4bd864b15be1eb44174409876a32941828e9b0e0200ac37f85d90c6235a44de840308123be409844119c52258a204c43b185e38343378410880723d43b388e88263100c3b38130880736e445743b5994a0c14380802b0dfe176477683b50ece26c44578db911d10ed627288f5026336e445d402b82623a6c30d8b7d194a1bfc18280f1040e00ac4cf823b8ece25ea103c90f0ece240a078c9790ece265a015c6270c363b547588c3f0bb203c44b188f5127a09847f086df12c6189c49e83e50bb21d3c7e984690b96258c25284a3127a0f9443a87f113023bac4fa802b0ae2134a078c6270c3617643b389770fb621744ab893111d20ed42518fe112ae189c49883e50c3637bc2ec874f1f723eb41a5857f1f6e153c56b84690b96255c42e87db033a27d40788ad9119904c61828e9b194a04c430d8eb10c4e1bfc2ec894b132225747668937130e12641f2870111de38242d782830e1904c61828e9b0c363ac45be8627194a1bfc2ec8523081226344b189970fe221d44a884e5127a0ee424c8403147212ac25885a50476081c2c881310a9910261828e9b0c363ac45be86270bb21d9c4bb8931157625121dac3e509de192c2d283b51c1211bc4fa85ae860b30fc65285d9132a26744d4859b1d36158445c8fdd1572262c325870111e62b7c46b83050d06285a182cca50c623b546f78fb91f5a28dc1828409081a11e478f84c295732ae445c4fe18d0629d27efc29d11ad3f7665286ff12c22654486894f1dda12642cd8ccb8e023f2a55ccca50dfe25844ca8619199624ea2b0cca50dfe25844ca89a90bb2189c30d893b13162c4c76a8561121a17642cd89610c4e24ec30d898b0c962ae44a783e50e9e3eb42bf8f7d0a7a16bc0ce80f11656235a6f9c5311be614ea7edc90d0e023d6a7ecc09d1f5d3f5e1b4836b146d3c7e0ff853a94a7294c39e44519e3e264a226c44d08a11abe03a80730d5d3f560a7815902093b961698ee49fa70da41b58ae89eeb09241cc4f5b9eb626526f7c6a306d21d3a665c70107ca27ec47941f58d2a19646f78ccb0c7a07d47ba8d210c2207ea7e8c9f706f708642df4133829604cc1bd4fcf929206ec6294fb393f623d26bdc71f1af53df629a84c502aa07fa75bc8510b7d38b64fb86731b2936fe07a80f90741277e21f8fcd1c5a277a57bcadf117127fe652870111e60d2c37f8e870bb22eac29e89f714ee235c4e189b1132a164c4b0894f093224341308871105a1fb46df846f15ed121632d8fb2860b28dc3188491194a3f343508b83090a3df418284310d8e19fc4ff821b163e2bbc038457f8afe3ada7e6cbf90a353f2e4e788f29e8305547da427f8bb21d3c341870114ea1724479893b034e189c45c40f1849e0b4c21d8e0d066a062c7ac8a4704fe03c401f44e592a213944b1486590ca3d044274fc9801600343dc4fc792663f164c2894715f625627e1c90711fe23ec75d8acc95af0dec0068ad69f831bfc4d84fbf994a1bfc6b084c509821054290863102ca3ef616f83a09f73154c7dc4fbb86e631540374fb98a6a04647dbceb71f6b14d40ff84c49997)))) (q (q (ReplayFast.packedGroup 6 0x155c4fb8a650e723f7610a8a80987309145be8bcd0a321c5c7f58af101c21eb43b185ad122d1eb63d68978945f1be45174a818d9611dc24a4a2f82523f4c5b486f5153a00ac61c8bfd1c562a747e98bab0a7a155c4fb8a650e72085410c8a810d8611dc359823303ae0a645174f57922e1d8c4ab4c3991fa240c47f8ebb1222220c46e856f1aa92a065788a8118723ee2578c8cd11861d8c46d4a819fba2d74517c245145e238c46f88bf11020c341584a2f848a2a047ab8af1122e28bc4424f579192281c43f4af196fa2bc418682b111152bc657888951d4b1ca42d64a8192822a044634e2b876a19ac53f41298df204a26cfcd9f0bda179445b4d9f9272179c4534cc58862063c0ef81db048606fa606c8fd129225044a9888911c606ec0618cc482531bd40948efc949f25042b2ce9f181910c60c48d9e825300ac0948ab5149e0b5c37a84310fba19bc2b28cfd88c216e2527c6fb149d2a065178888949f1afc540896312a226042708f37156a04a401586f5135a3ba467e8659030a16e47a983b1149d33f64cb8f37133e166c4e04a8195021afa5f6c51919f92a0655a812900561bd450f8a811c552c663aa8998943f19642dc83b1030a3d4c5f68a1f1632255a5f6cea91eae2fb43aa8ea49ff717e4127840f0d953d5e4a988db146222727a9c51918f12a0637a8a8112061d544884a818dea2a044ab875512c92a060158129156a1bd45078f3717de12645408f5305c631e428c8ff9049e1d547ab4ff98cba14c429a8f23151e16e4647866f0d92300411a86b29ea71d5475488e9111e0d5c5174ef7849e0b8432e85310a6a2a3c5dc8b79074616e409b866e9503260c75e88db0a920c4c25583b115021cca0c2c18519df19642dc85bb1e4633ba73ec2e50e2d356e14f8d5a9ccb2bb4152887e9cb70b6c6ff4d198cb216e42dd8f23032206246f441858cb216e42dd8f23031a06146f447a1831e1e82265c17309952f4e7a988510c812ad637a85d088f325143b78914875b2ad420d83ad08f20ffa002c2b500092dc61c488f695db0a6c14f888482531bd40944acf959e245a4e6c9811cca260a094c1291df90ff644e85490ef90b3e10c805c82531744094843115da0a6417082cf05c62ae41fe898112ee240c4668823115d0ff637c83fd142227342a48e5a95db04a42188a110df22bb44c08977128a25e469c89571eaa2c32576c6f9157200ac09484310a461bec5768a1116e23462576c71709be2f4c5088aed1a3326344d685931dd22702576ca1107fa1d545764b718a920ff2218c02b05ae1be438b85350a6234645b88e490872116422984309a33147405b82791c9210e422c8493086310c436086cb04561aca05bc091026a02da5b8c27901ea07fc0aa839c8f331b743cc8278825304a42e84aed931e32e44efcaed127d0ba647b88e113be2392094c53d0df60ba409482d705c20b8c55c87ad0df2396a3d6c977130622bc4bd8b7111d104a60158129049e19760cb8ef70ac9065e232865c825300ac37c82e916fa30fc37d853d1422148c0948b6915722f4c3d68a931a3104a601582e90fba1594232845708ba14ec36086cb04561acc03a81ff0252003c0cb42e980560ba412782e11cfa3bde0a2813f074539f65fc85650cbb117436542e98df200ac37d865d157214f429182e917a60b8c6f98e5b94220ff458c89cd939a258a5e9c6fb0e2e14645e98df3928a352e7f388cc97a70ff45088aa3139a2c6675487551f7127365b4898d135a164c77485ac87fb27344a842e98cba00ac37d804505d20b8c1fe8ea911b10ff65b48d4b01c238ac3aa8aba85d31bec17487170a3a0ff42b28fcd1b76115c34c853b1be604cc5e980fc87fb05940a28143073a0e8c07e8aa1048e0ff232ec02b0df60ba416b86f90e2e2c6432e851900861f745fc85651f9a396c24983ff083d1f7619b87dc8cbb137c37c82d705d214f429180450a3a39f402c865d08ae3f347a9853b1be604cc07e8097157228446038ef715753fa62f688b0957725dc498859315753bde38a8aa293ff3b3c77b402b805627fc56a862e99a323444638cd1119d3f9e4ab8af3111d3f7648b8915159f246c567888488a31144485462f80561bd43174f658aaa27dc0d5821b0e7118be4ff802b0c5e2a6c30b8f029987330c1da81aa8c5f00ac37c862e97330e8c550814f107d18be7b28fdd16d227fc01585d90c5e18a43128b511fce2da45a88ffb1ffa3c0a5a8c90b134e264c4a689890e4a164c3778fe88c5f3f744ff802b0c5e188c5a88ffb1ff22dec7814b519732264a317cfdd13fe18bc5a88a9d1d613ff62c986b516f63e747fe896514ea24fa7fec75f126235244ab4ffb931e1d7c4bb4ff99ff21d7c46d88bd04ce26827fcc8af119a099c4bd4fe98b5a257a5cccfdd13fe00ac5a886231216262446a88b715be204c3228a9712452d464ff862f153a3f742ec8ff516a21cdc3228feb1fd22e647fbc8a715be23125a8ca9d1fea14f42ab8fed14ca2d427fac98f123a3fce3b189769fdb32047f48feb1fe23fb475d8b5311f53fc649f8cb916a53fb67f68fef92621d8c4894fed877226bc5844feb92a625143b189149fd31bc437788c69fcf26647f2c75f12f13f7601589ff1fa63f747f1cf031fc33f4c16b8e369fbb37944ff4fd394ee27dc7194f93931e19447c94fd1934a) (ReplayFast.packedGroup 6 0x26a438f8f88995319847a78ca88edf02fc4a7897f12c224344928c450ede26a470b87771345385e12d86f30b5a1ca4242899c97e3263c33089a097bf189473e430d8fd623ea0c2c0e10e2d02fe04380bf030a25e45ef8b9b06192f7e0c28a1f92f20cce4cb86f5163106165ef8b9b0db21bd45ef85930b363bf42b38a9d17e206146fb83331b01061654e856704c6287c30b8185133e383e4d0875512f5287e6408fc686672a741318e9f1c1e1bec30b8333143e226c4f288f497cb0b841278c0f0b1a05745f24e0f931a377675f898e97e32a746034bdf8dea3c0c37a85930ba237747fa4b9b95362dec5be4b6b8d922e6c36140bf817e25244ad89070de6126412d86f51c2e2662186c91f0dea1d8c4cc40bf810e02fc5b586f5061a242e4b289570ebe257a186c6f516d60c34299c90b12061d7c488430d97be126437986f504b614cc379830c8a672dec2994bdf8dea2f7c5b5ca9d0ace2dac47f8ebb11fa240c7bb84e10efa220c6fb8fc296d7098c54e8f3717e21bd46c0830d84b62dac1864df785c614646b94bf1953a2fc26c0c96512ae30e63aa8962861b0c344d64a31913a279447b40ef801200340774451979a1bec22840bf817e23e637a8f0282b71464020862908fe16340ad81511635201e004800d00161f62077c00b100102fe05f88f90dea240c3b18910817f021c2b3826304b6378c37986f50ba2377415880bf100e03bc494830d8e4a16b2077c4991bba1bcc12d830d0c4a1bec0778532861b0c341318ff51bee14f47f648079bba188c37d80ef187102fe1588e9f017d0ac67ab8964817f1744379825b09320ac448d88071096221448e809b099e36e45188af3017e14f400d8d810e750ac612d830d05623816447876311392c261868b089bef2a4c37982630e6e372c3228ff707722c126f1c6f51fd5377630b8e2a97a3117c24b4b6b8e3e096c37685ac8b1f09240c682b28a673c1c36f446f88462dac212408781ee265423785931316021c2998a9b1d3514ce54e85931316166c4ce851b1d821a54098446f81ee26c44bf8961129e1264486899510e21fb4317808717a21ad43af8e9b14ba1c0454d84a511e626dc4ce8db908de2ca4696853307ce27d4435858f099d2f464b089a3153a2f42533c49314cd36e6379809d0a9612ba5e8c97f09321bcc4d48ec10e3e0c4c2a48def09561c041d888f315e61ccc44c864517a228a40b985a30b82262a5e8c299053a22e41278477146e3f5c0b183a094431bcc5e886550f02326404e84ae8cab19540bf8a209b6b2a744d1408781ee243413180869b2f3c1c7bd4bdb8dc62f6a6bcc6191bc5352619b8df69a4f179c76c45058dce1412046c25f01192b4635a8ad095573a245554d1b8be235224e0c6ef1b7118de31b89c097631bdc5d84ceb8de23ea217dc2fb097d331e3778b0c83eb146c0fa4c87824e346a551c6f515451e66369879881430e9c7d2407f80fe0282619c35d18652c5e0068b1698c7016c70242b18de60ac25fec35d1a4d06962f081a497a31bbc631452980b614a226bc05b09ad2f2e25e8f828a0b14146da408d893e02325d5caab190d2e663798cc696a31aa47dd4b2384923d62568c5c31f392b3e2ee8a3a958313a45ba4abf8dc6383a4e1c2f117f926be1c38e649037098c4e147b385862a2a3bdc0771bb918de3a08ee8885f0eac6bc43a7843a365a159c2df157d021e04382b301ee26c40158995129e25fc4b088d7124a3114379825b061a206c31b877b074e164c217898a8ef71bcc675463791ae1c044e141a9835217221d3c637061a096c4a786f30a460e9c217c66117950e9e4d1830d04b6253c3798961132a21c441687ed136e262c1d3809904d50e9e186825b0de612641358ac102fe05dc7d783a70ca63ea21d3c78d0f661dec1f383a708de10ba40dc0f716a2253a299c6f313462654438882d136e262c3238fa8856703dc299408781ee2c8c04384851889021e07b80870c562432043cb2301ee26c40158acf010e25fc4bc89571236233437282b30e1a2b442ee817312ee19ac39b85c10a7a0ec44d7408781ee26c40158b99124a247c48b86e5188a021c38687011035021e37285dd0bd62474452866b0e6e14f44fb8ba1031a021a5ccc77501ee2d4646b86f3132a26742cd872904b63e22592c66b0e6d2b3e07b8ace964703dc76a451b8cb2146a567c94f145f25140b8c775122904a63308ce10b7503de37a812901ee2dec0b843ad8a3214c459283ac93e31bcc2d646878d0e25f2316c6ef0c5906f64a989f1134d03de37d8129175604a401585550aae03dc5268a7e81ef04a42aa80f70dea00ac0de8a2f05ba3d945e88716945f3c1c5b482451e061be45178f3b0f5a1d7c5a849f1931e25944cc8983164624fa0dec12901ee1bd47f186f501ee04a401581bd145e1be44f84a2f93ee2a5c10b821b0aaa29041708fa51732075a4f8c2451e0e3cec3d6875f0d0f25344af889711e23b1469741bd8dea05c678180f78dea04a40158a2f1c561bec077c65b0e72372c4fb820f13e23ff437c821508ee0ffc361869904321a1c5678bcd0a3206f438b842101de03dc32081710a5a02540174acf9b963f4c37c853d153a2b3a517c6fb145d2b3e7f58af11f723f9c3b18ace945f04a454e8fd30dea00ac5178bab1ffa38ac37c8c3996d23c1c61c4ffd8aaa)) (q (ReplayFast.packedGroup 6 0x12643f58755127e37dc518415b89c223ac4c7856f1a5e22446fb8fc6818b13844ff40a18dea11bc0508ca91df9028637a8efd018a036c237870b010e2a5c1948089195a27dc10b8e8d02b625e44bb897d143a1eb468d82e1014224c41d1835f179a059a0adc46f0e16021c0448a9713ee085c74680c501b6056c4a48bc5128e25344a589530376176c573415b88de1c2c0438089152e27dc10b8e8d0a7a031406d849909c2056c46d81bd075a0b8c1c043ad81122a5c4fb82171d1a0ca41088dbd04360e6c1d1835f06ba03746b78e630a322f3438b8c7f1762105c4ea415b848a2df43af899b0e4223542e5875f11e1031637a80db08de2dec4e68475018a1524270875511b620ac0de815b1f6d031606d8475139a09144cb88d9131a1fc44d68ecf10ea20c44d28fd1160224f437d84831aae226c06288bb02b7056c59883ac81b711bc385808715362b64610832305ae06240c88a1f0c2e1bec37a8bfd01b607a453e81270cda2ab42dc86c1078e01c435940db8322062428d86550cb21a4456d8af10eaa1fe406d8d3695e31f9406d8f3c95b71fcc06d8ae895b31bd42378a1f15361c2c0438ad915e2301c37d861715b625e44668983115e14dc474829d010a08f406185ed111e3d4c4984adb8df613844ff8b190df613844ff861715b63aa43aa89a1117a166c14e81a7010a030c44e8f53127e17b453d4af188de185c54d824f05c22f9477b8f531ff12b6e37d875511ed27fe24c8ecf11ea27fc6aa8e7c95b3185c54d851b0caa19641d887970b762b64677880d15460f0c7128dbd15e22be46e480ef15b6200257ccd3715b61fe2578cae90fe62b6e1af8ec895b3185c1278ffb191e1b2a55dc97913261d7c4cc4ab58b36172a50fc6f508de2a6c77e4749834e179c2e44691878e1d2434842f9943e26620a9c1f9156a054c34b800b024a0c1c77a832c81b7049c03a8abb01b609d46de848905f1036e093809501b6321a55dc0a5019a025255ac69903ee054a17cc1271c8a2d6c29d82f908723bbc13c4aa38cda29b2548c0570322285253ec32d00ba047c0f44a218926107a50fc9a7134223dc69388bc90ef0b743c147cd8c3e396a3c1c32d1b4209e40c880ad00b91dbe30e8bd68e530b745eb471f8b7e03a42dd46b99a8a07f232ac61719e5190e37d86868c6f166c38d8b0a8c5f22a415788e303760f9e12c8a7c818b176c270856f093213341f383e90caa21dc5108db915f206940d0879113a203143c1462d8bb61952237c62d11f10eb631480410a3211bc1d644418882049c1f044418d5207dc5a884410c8518b63858087156a0d467168d92835b0a6c1a88d87050e06b4266443f887e3b9c7e645cb84b216b2272c7ff0ec634da241cf4b11e911d65f4895282a3164c4e740f78c3e350205fc71f0e4a26b2043c0bf01ee021c4d5897f1d821d7c6da408781ee02fc4d8808711ae05444b0433785a637fa0a8cf81129e25fc4868151153626a42a48eed093212ac1d884af012e3a6c486894f04c2265419b85670c5e16f42dc818f032219b445c8e4916aa069c13c889905322b6a19bc49913ca1fac44c893b05aa18647d985b90cda2d520a8cf81132a262c4a7815116f62674394862c82a3262c2c98dfd129e2bc44d440f7817e03dc6224129831e10c411340f7817e021c46b899501ee164c2cd898b133a3b543308ce1025235a42df40f7817e021c46b80f71352330c0a8422783be076c11381be82a302fc04388d7121a03dc4d481510e5219a44ce43339eb622e20b0cfcb1219054605f894f121a37f4272896081ef3c9405fc087017e05445cd8a1f017e021c1998151173603dc2c9859b0dea0cdc4c6899f1dfa0b5c0b04337810e02fc0a8833717361afa19bc6fb010e02fc0a883330dea166c2c986d90a46377419b8aa312ad0cde16b86170e2e137c07b85671c2e37dc68c8e0e82c3196428d86170b72163468c83cd02ba39240b0433382a22e6c3b7415182a225e44688ca9066505463e68ca90dea3bf437a80f702a20cdc37d88dc866f244447f88fd1206138475d856715b237dc4f2888282a31bec37a8ca91b0232a407b86f502a2163423a848318520e142e58a11066e18da2e5c61705ae1b043368f1f0cdd0cde0a880f70dea16342418475197e0b5c2b385cb0c2e1c5c60786c1049a19b45aa83368b9732fc375871f09321bd42e586250c462aec4e782e88b9732fc0a880f70dea163465482d70ace2f9438b83371bee352455d8fcd0b962a443aa898e866f137c24c8e1682a332fc37a8ca905ae03dc0ae81510df60e741d083371c920cd47328d8114221ae431bc637135939f66fb889a9ccb185c33785b9079a3c8c2308ce48d73093c07b85671cca176431186b91b76172a732c71f09321c5c26f8e171bee2aec3aa82e90c5a263a70bca310eaa329e65388e8997f1bd46038ca995362dec7f04af18e3e1ef23e6c8cd0f9a235437a89f18ebe236a3e6ca9d0edf236437a8ea8817f021c05f88f88d6322444f288ea817f1bd42e88fd315e1021e05f8995010e1dbc2c9859b131626744f88ca9135630a42e98661153a1f343588f1d1d4532a64c5858317062a6c74d81f58d52091c32c8cbf03e927c605f89950ede166c4ce85931316021c6228b8319523b523b7c0bf121a253c3b7825b12c2385c4f8872916f6267270bc25b0de6) (q (ReplayFast.packedGroup 6 0x261257cc3a71c050bae17581d69037206c4dd88d695e33d446b3887e95df2ee41cc4ab985be306a542cfa10945270636886e112c6226c60e88f483a3160c2c08093138200240e8844490570fc41d744858086107a0e8c05907962d5a049c6f5012607444158695090a09fa53ec5bb0d8a0894428482b81261bd42528e9a8e370a7447946318d063532251cd110a69074604986f50b02160c0e88c6d155a024c37a81d118da3a6c34a85830b021bf4220836903ea29f4123881f10563efc5fc41d181261bd476a85511b963472049c6ff0dea1bf40e884a31d363b543808631127626744ca89a912c223cc50e859b00562434049853d0aa638342a7824d15021914337821b16261c6c54288d68e371c6c595463183a2128c37a8ed51d3637bc77586fd01e22adc01580930aa638342a78ab9049a0cd4540866f04362c4c11b8aef0c621a842bd836b15cf0e6c56dc2990e19024e37e81d10056128c37a8ed50e023a6c6f78531012614d255cc6f503a2128c76a870108062adc37e802b01e23a6c2a98e0d0a9e0934540866f15721d9c56cc97717b6233255cc701080623645ed898c956f128c37a8ed51d3637bc1b0874f0d4234942bd4a8f8bc617a449c4a859ef230c445c4a1d8dea37bc1b0874f0d423b6a318c6c916d63eb42388b5881f3092c0c581de8127024c07c8bcb16f23d7454784c10722093c1c9852105f7011407e40f983a214d437a843b1e823a1c29a874f0d4204cc7da84c5097e046467180f9143908de2ee85e91265074637e86f50b02160c1c58e8705f6154c706854f092a3b54556824d14fa0da430883a70cde08441cd863103a208da17dc38b1d0e160c2c086f5155a0e2c74386f51daa2a142c0857d0dfa1a8c53e824706d220ac17d85b10cde358426242fb8c623efc17d852105be0e841cd80f5043a391c2624a8587163a1c2c185810dea2a14556c57b17052a161c58e870dea3b541b085810afa1bf453e8a8501d2279c2318d690cfd15ee2bd8d36950b0d8437a8247098a12fc6df852094fb1a8c1238b6a83e7002c0f98dd90601287e16c8dfe943b0e747b683a087171bd474d8e890dea0e2c50e86f51d362eb439b873b1f562ebc68f4a1d8dea0e2c37a8e9b01123472091c12302a5284e2fd8932941717c44c545b18b6203a20afc16302bd27fe4ce898b0c9626a218cc3190f0927ce017803502f52756542817a938316042c1800c9217164c4fd48698b2630c2430c0a70985211e2f28d1690572dac36380e9092a13142298f30904b247c48b8913114a30c446f481d99da3d0a25cc5511f561cec6768d85098907fe0ff8d610972059c29c839f1d2e111205acd6101690f4e61883e50db22ea20c9ca131922064c02d83d2892f117424b47f9943236da35ccd57111d0c2635c83088fe3314c4a047e783e2197c31e47df8baa1b123ecc05918111f0637b80a08f53254c49f87a911b51ede466897b115e099c4bb47ad8c520b9455b47a9931e22f4002889c861b23fc483830d11f91e3e549878f12651e5e4f989868f1f3fa44c2467b83ee19ea3a6c21b03311a4607088da8d1f030c5a6465d92a6259447b8d57113903be0778e59100e2bec424465582760e8a309c03f03bd176e28d85b908b201722e5c2591ab5146e2de821b0b71120e0c8827c88eb266445e8d4711b511be4d38651131d0c963f287d90f6e1f843e083250ff910fe3f3882510d21e3a20bc7df103a21843c7404780820acc0ee804702da381c18043db853e211a1d6c1b503b90e067c2830686b31174115c6cb0d8208ac128423d92f222bc2f6823c864b1a2c2cd85ed142d095646f8885114a247446181bd84b21ea20d2c199044d05ee211842108b6125a0adc05304a9028637c80a082a714ec5b2853481b7155c4fb8a4d1805031623183da81431bd4050895712ca11bc0628a9d1871031648580a18dea031423782d70e16021c1918279012e036c0508a9d1422054c4a489790e9a138438a415388de028454e8c07018a11bc16b870b010e0c8c13c80a117fa308406d815b12ee260c2c98153037a25ec183868b016e35346fb893082a7036c4bb870b010e126423780c5184202840a9838102f606545498c811262016c4e0415b818a11bc16b870b010e0c8c13c809701422ff461080db153a284427081a5037a0c1c05b8df702b506f660f81b8834b138416b832304f2025c54e8a1102f6056e309898d02b624f20bdc2d7064609e46108df7016e0c1c0d281b882b7164c2ef8cca818b1bd423780a1153a2ae40bd846f01422a7406d870b010e1bec0628bc5128e252c45489530376178457340c58e322df45088499018a233458588e8818b03142a4815b0eaa236c61a8805127e37dc7db417b88de028454e817b1571069654e824f0c4a0b845f2865d087e391429a805b00ae197c19281250f2e1b2c1d18053092a360c0b3417b81421bec06d846f0e16021c0bd8bc5118e251c45488e3053a09640d28df71f9d06964718593186224aa0bdc0a10df6036c2378a9d0d6a0e1c3858087037a233440c897713062604474859304b20e04457853702fa178414e81a502f60714142868f06b201fa1c0ca9d049e18941708be50cba282c6e087f91c8a07e40c0865f0a5106f624c80a10df6036c2378a9d09c203142a4815b037a15bc46d8ff10efa37dc44e41bd89c2) (ReplayFast.packedGroup 6 0x233418982a10e1a17ac0ff8a290b9622bc0b9888f049e0aca0a9c0fb1daa3a6c1b0874f0d42054c092857b146d054e0a9830881f716042c18aac808f0d443ec86fd1daa024c7768e9b06d2091c6f78047076a18da023c04706a23a6c35187d90dfa024c7768fc101f618de0438207080603c431b87bd8ac21d9c24c8c7d133d18de4a2897b093231f207dc7d91daa3bb474d80fb0ac212643de87d3133a23cc4ca89a90c6e235a3e9c61b18be14d23dec24717d61b0c7128f610cde0e040b28bb88a6b176438640fb92f2251431c88e912f62ad4466404786a23b541b48e9b1bde091c3ec86fd01263bb45be8047076a021c61f8207080603ec3de856081f7251407d897a876b0c8c4ed8c33073e047c16a8c48808f0d4476a83691d3637bc2b382470dfa024c7e08047010e100c3e98534808f1f641da80470ac11f662088960808f3b5474d87d311e626544ff898b11ae1fac6ab893b11322b7c45c82df0c4e011a3e9ca1d080603c43b38bdb11b115864a7876712a10ed64bc897f15b223a21a8c7010dea0ed454e83b515361bf41a88093010e37f47e089b70ac22b6c71b45618ac214d43b8898911aa2f6c4c94535919a0a8429a43b581263f041a88d1d1fa60ed437e8087005626ec715876d8a6a1dd448f8acf12390ed668e8fd301263f041a885810b061d2c35186fd010e1db41da866b1af21cdc24a8d3313ed1db6733862b137638bc5b48b7d0a6a1dd448a8ea5124114d64bc8acf12ed0d4629a80930f820d4468e474b946e395c69b474792a21db44a6420190860802365cfa7111213dc44741538026054a2fec2b30bf705b40df457d849e0b4c51e8431037d15c647282a1119115b647882a111a90b161628dfe8a77063c2e0453586c20ca439c89e713ee022223cc20d03f90fa61f484788a5700b401487d3102111e62b68c8288cf17ec2fe88a68833308c55e88b884ff09fc4d189890bea24e213fc27f141624ea20ac93b0772262a1c5c94513ae25da1b9c8fd09ee240a1a3c90311d20d3448d427f8bde284a139c9790bc625f212bc5711ae1090615389be819700a4065413d87360e847128e49043a04f41a341ff92f217a449841f3846e24d42fa898483a311e44a8413396122322091c9e5113103ee24c8adc816b25e44a28f111261024e1c58e870dea02d434a8093024609fa049c38b016a1a5474386f51daa3eb4049846708821bf46f7824706d204cc0fa881f1f7e03ea099c38b0126119c34a824706d204cc36485531ac2131420784c082672fe402e82410d8503ee5fc8f68816b0e2c74380930dea3b5405a80fb1bde0dcc09983c1079607cc72485310a76154c706824d03fe095a099c38b1d0e03ec1b986f51daa1c046f780b5012630bc4e3857d0dfe20cc341869b0d4200ac0998e0d0a9e093419a8ad706d60e6c14c82d3152234040e8898b11e626546e888b883a303c45678a1c826700ac4e38c2f1f6a14c429a8f7d02962d6207dc0b507163a1c37a8ed501261d1c3a58123048e04cc1e580fb1c92154c0338e6c826730bc4e38c49073e0e8472482730a9e1312091c5830b020e2c74386f5155902d61c58e870dea3b540498ef9016a0f3c1e083cb03a237bc1b98c3f03e614c429d853d0aa6383412681ff02622b5c09981230d061a6c538806d073e00ac5be830b074e38e410c86cb163e104c20a89a913fe1cca20ac0f1150a28720ffc38b012614ac54641f381260f2c1e7838b1d0e14ac5ab41d1812602d41e783b10dea0e2c7438ed50e8e03ec37e874b0aa6383412681f30d8619141d3839f0736312416f81d083e7024c05a83cf0dfa0e2c74386f5076203a4313864503a31f640788abf143903ee65080fb1796024c1e583cf07163a1c37a8ed50982103c20a86c116a21b2207dc5830b02024c1e583c107163a1c37a8ed51c4a07446db81f300de15ec3f440b58dea0e2c7438ef9016a14f470680fb06e630fc2be869b0056146c0ff88d7121a26a44ff8b2a83ff03ec1c58e870dea3b5405a854f0aa60dcc6f7857d0d422b5c1b580931c1a0934380869b0dfe00ac28d81ff024639c44198b7d0d063be40788a1d0bba2b9c1d382190d9610645428c5f159d2a162ee8ad303b1048e0088122943b25dc3b3898c83ff3b540b183a105be1f6470981fe8afb0dcc1c58e870dea3b546f78b4d0a571bf4015437387163a1c37a8a1d1da903ee3a380b50afa0e2c74386f51daa3834126855301261c0437e874b01f6176430c862703ff1f6477c841101e2317c3868ead183220bc275897b1a2622ba079c39f01e60e6a0e8c52b0a9e0e2c74386f51daa0d846cd40b581262a142c1858106e60e2c74386f51daa024c3a584bf098a145479881d1048e02d400881fe86e70e2c74386f51daa0dcc50ecab714390dce1c58e870dea3b541b08581012612fc262851519c614e418181d106e6361212bc1230266095c1cf4b5b9ade0e7a5accb591c922e5a5acc49308b23e6c365841f049e010a5abcf4716f2124454686c116a3093433f4b4d8716024c7d68fb50aa638342a7824d151a2b5a091c12315ad2c6628a8d308fb327fc58c4445808207621b9c01107163a1c04981271b6e0dcc18184450926116430887d8966319bc7494b1991ae262c7c888b881f71b0c1d3839b073e312407d80f309850e2e1c586f51d3631b468e4afb9e16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145428c803105be01040738249048601744df80a501ea023c03c80ed0fde07340da870906ca0a5a0dac36b0739039e06882df151606bc159818b00ba060c16f804103ba034419c8069014a03d463085d701ce03b20afc33908ba117c39e40ed877e00341f680ec81e7253c4b08da70e290346034851901a210342058e9b049e3b043808b8b01a9039e0e680f3037d034603481b501ea06bc0af80d100ee146450580e701aa0acc13a8ac8836b01a428c8a0b036906be01882df015a05945e7415f8062010416f816301fa01cc03485191416039c15980d504ea03ce1b2815e81cf093c74d40d585be01042fe81dc81a301a428c82df00820344052800909b2090c50581dd154a3a6c24986c508c6107a068c0690a32282c02082df01aa01a428c8e9b00670b7c02080f900ba0b7c020824f0926360c20f83bf006501a601882df0082040c1498ab9014a058c03480d101ce03540d780f3039e03cc07380311572058c02082df020602c430a8309036e003456141cf875a36b4210817b08b603e402e40f380d20eb40188ab900820b7c08180a501ce058c06a803507e2003442f8243044e077413a883f01e506be26e83ef1d6503ae0c582490565039e5e680690062010416f8103014a282c74d82df0082093c24881dd0566108c0b683ed00650346034804101a20eb423f40d180622ae40b180d081ab060c0d7800a81a3033437f86f9194a162a066c589008e1632034c0690062010416f8103014a02c4149808f00f22ae40b183ed001a217c12183ef07e203341b4883f0f5a1c22066c0311572010416f8103014a02c4149808f00f2058c1f6800d04860ce4079406980820b7c0188103014a02c4149808f00f20ce4034805d03163a9a034c3bf08421074313848d17a2117439e403185be010407580690c4218a414780cd0f6a034414984990672023c01883ef151609dc073818b03a601741cc83bf01aa073c20e40d78e7211942af40d5819a035406880690c520a3c07582930256035c16f80410dfe0a54121823103aa2c8c0c1805d00620efc21b8c0a852b2d0c1c283f306460c1c0f881f900ba00c41df8c1685270b7c05681651809073e0e783af08a611c422340cf93462654696899c819b01a416f80cd019e0a541d080ad01ce126419c8dd703a60a4c1cc449980d20eb63148a0a8743033403486290c4e1ecc74d429581d60a52066c0eb019a0a5605884c31f2a118477240cd80d218a431380eb05be01040668db101ce0a52147c0471949033603486290c4e03ac16f80cd02c6301405681591d360ce41cc81d31d4d034e24d849912a9023e0c183391d4d01a626d80eb05be0104047807501aa034c0b18cc500d20a3c0098ae4851f03ac16f808f02c6301426d80d30082056411382750739023e0da84db01d60b7c02080b1014a02b407383a1011e0a3c21083ed07de2d0c06e824307590e86009818308622a0c00583a107e62b0a147c08f077e392402e8249051d136e07582df008218540db8a1f16860fd426d80a50e0a1c0c06e4a1f8c2a0b7c0208c4101d603340ac816300da30141f880ad0846108422d8e491eea01720dbc1b7048607723f4c3f501db123420f40eb85be03ac13c87e905be03b428c833914163a6c1278a8d1b0629541b5883e9417189c74d49c786723b024dfc2df15151fa6075851905be2a2c760428f8bae07741cc828f037d175e03b80730486077441f839889b70b7c0208c05084610840b2845b09b3392473c805c874300c406e81830362076a0dac2df008206d44e381dc852b2a2c74d41b585be09ec0c1827906463b9402081cd036a03f414a84d90dfa06dc2eb8e7f137e1fa41c283a089b30b7c13d81cd030613620dac2df04f607340c182791dca2a2c0208163071e2f3426d81030a1e282c50f8077036a08cc3848a29808e16243a74a1f837e284e3808ec094170b7c5458bcd1005136e02080ed09b606dc2eb8053091a108a26dc295037e01dc1198beb02f6136c1ff801101b9136616f804117da03f460284d9052a1c240df89d786d20e824e3ca8b049e2f3474d49bf85be01040188c61179e0e5c0ee49bb87ba16ba3f4c0cd02c62f3a3f0c93f1ab226623e9c61d0f7b144c6f0410781660b7428b8e0b020d197e49f88f7117a1bdc37c8999158a259431bc6d91861172e128822504520c022bec96518b22c022b0cac112c9129624d89748883254c27a8982882b31644f244098cca16fc0c881891bd2115c02e43518e0626da19ace4314b90c263048a1e854b254c770898e843b10544a741f5854a22620a9c65f14ae1b0a098c217043a0e7a07dc00d1e41024e0c68a14810f0034004800b0fc1011e37a80470dfe021a023c04702a63a6c07d8408810f024c7e0804700ee01cc38084410d52054c3ec8e9b1daa1bf4098824703ea0da40438567143a100c07883090ece2f6c46c833505322b3a19ac04707420e6c7cc83351e550c264a287eb17b62b3c49888cd05320aac1d088af1f32189c5fc8da882a71294023c6ff0dea1c041a887d90dfa3b540498eed1f823a6c02380fb02a600ac0438c3f040e100c07882610612172c2b08767198e28742be85831175172e103840304c203c461f8945198e28742be88af0b070aac2c0c5eb0e190c260788403040e1f6476a8eed1d361ef418443b582c63ef2184c9451302) (ReplayFast.packedGroup 6 0x28d452686770272210c0c481e8802b24b4443892b1aaa2382004c0151cc6002401a4015802a0fcc51b400d8bee1f2a005ca4513b204bc10483208013005451b80070ffe014c3ae8e62800f00bc66a8015146e17ac0ad800d0016002420682710fe601e40038cdc84e3014c73180150ea228da07dc66119e1014e0178cd5002a28dc2f5815b168600340058053001203ec3ff840d0e1a0a6415582970ff903ee1c380fa805f0054017874a81f700543a5402f9a6e005451b802f0eb6398a017cd37002a28dc005800d001200bc029804710b609c42ec840b01f6093c0ee82d305be33743e28c271002292c2bd441f89361df2138cb4300a609c45c8840d002a28dc0ad800d0016002438682a119ba01e42bd440d802a28dc006800b00121b8437387f300f23372205c015146e178c01ac6fd10910056006800b001200d400a86f51cc61d7c69b429786ce0a5a01ac6f51cc600d427243258ad227920c9c66b0de6371425540358dea00d2043c5691a5d00d6029800d0016002401780ef19aa1bec5c886f7006a188c30b88070f72021c37c8e58810f21242ec81a714bd00d6029800d0016002401780ef006a337416b86f71092398c37d86f91cb2064c4038087049a102c0508e0d18a2033402e853108720c92205c80702b62fd442d419380a600340058009005e03bc01a8cdd0df2396416b87171cc61bdc37d8b911bee144c69b87c5100202840698c5b1aa9021e029800d0016002401780ef0df2396437b88491cc6335437d8b910bda0f940d385af191a173476680870d06196436140ef8c4a290a01ace6302b600d43e0885b0816064c72c85770dee03ba0c9c40b100e002c0068009006a200466a8263005e2d0c0c987b9000a1f14171851118fd064e005800d0325102e01a87c110b6002c0068009100237dc69b858b0f8a14fc5798e590a1a3aca01accd5001600340048035005e1bdc37c8a4b1092396457486ed0816201c311851308421f4c1d88b6d0f71102e37d8b9107ca0f4c3e282e30a2e1c5c48586171d99064e30b819287e315a43f5415b883e10343e2815b01f60fc437c8e591bee102c403441f8012002c00684df07e2107c37c8e59081a1f140ad80fb006a00bc22382dd05ca337466a8d3709d2201c311842107620f3c3dc83f11bce1bdc4244447881a111c3e2440d87e21be4226415b82b6201c20683f082b71ad40ad83f109be002c0068009006a00bc388817a82b71ad41f8841f001a002c00487d30f7212640ad86290ffe335437a8b1700f231b466e8267010d056e006800b00120fc420f87d30f721bdc42486b5070e056c66a86fb0dea11fc5c8449989be002c006800913e5056e006800b001200bc314815a88ff374c731444d9a6e13b472c444789be00340058009005e2d0c67b441f801600340048801083e39642708d36888312a4136441f8df20fc651b800b001a002441b86ff07e1103637c8e59081713a469b43f38eb634da1f8cd371cc61d6c51b426584ca26021f6c5fb03bd0efe4a9854913590eb629f8b8e874302cc6c6439992ea15844c1432b874e05142df846107561f1c02e430985a60caa14dc51705c61be46fb86f70e2e17e44b2893f1332185c45e83e51216263a14ac70111cd0a4e2b7856911ee011c473428180ae158a135c0e112c5099649387631359090e4ac86ef128108c665c804701a5089e1dc8e80837f0d2c18081d481a706fc069894083ab32dc4e18f34839f30d44d641bf81a62ed20dbc07704a106d6390872312d906667a6805c81c3030c2768b3a80573b0412c898f135a1ba420080e100561bdc14d831d133209ac13485930bbe025c0b9817d117a1be4312896514f606640ce81d70982092c706402b850200ec28b898f080224a401589a70dee17e44cc8a9315c21be41f28964805726b401d8517131e1bc4328802b097e0ec459e8c88835f145c430402b935a263c32882590076145c37886f713322cf41d88861135a263c01d85170dee266435681730b2617c43788401030a1be44b28a7b1ab229d40ce89a10d06066440f8e0d1e2e00ac5b987e4833325d43fb8b7e8077263c378840110f220d43fa8953054a06bc4d585f509f61c340cc84b10076099404e8099147216a42cb86531ba906664a986f110f220d43fa86d9144605dc0bf8265192a12b44c1854b089a1e3201dc4fb0de217d438682b7057206641c388350fea12c42558265013228e42d48cc10e621e1c3df803b0ef2164420341af88020a944a9898f0de211044c181b5095614fc0d741b592a6126c0d7c7c112e9066613185f509f63dbc515415f958225d20a4c19100b903d63358e9281d702ec14440e7966e25cc4c0853f12a1034615085f51b21023e377814880d301745268a6c8067010416f81b7049e3a3c159805302c600cc10c83a280670104018824f05be3a3c15981b30066058c02e83b5074605640a080fc8067016402d849303320f3433787df083d00c616f8041006206bc0478615036e3104068805d00d2093c74782b301ce014c0b180fd014a00cc1f88c6081cf124c3f4869d08c61b12034c0690a323a6c0d780d100ba023c16f80410c2a31040af89bf014a01e41f883bf083d0346047861501d5023e03480d1011e0b7c0738a8a81db10dc31d40e781ea0ce43f7833905be074c1d1408f81a20ce40d780690a1e)) (q (ReplayFast.packedGroup 6 0x146428686fb11121a5c45442c98142252407b86cd0592284412280530df61bd44a9857f0df226d462c874485931bec1648bcd0df2238c05089431112250436889451d3e0c92164c92b0592222449588e312921be457189408593187c17287170df22504050894312920f9437a89530aee1b4426f84cc83a32b044a240f785923cdc07b86631c9207420a4c14904ed1a5e0dd88e305521a5a331c2c914223cdc331818f01ee064402e8667111222a437b89490df606ec47182a90df21a5e36987f08ccf0b74726466385922844331865918f5198e1648f3704ee0b5c3314253873a0e8c11482528cc71d1c48a42c981ee194412281ab1bca363c1648a028ca70b6c13c42c982860b222b2c2d70fb90b2637c89451286091436889410ad209e416482dd0aca238a328c661146a1cdc0a2805d04320cac67f40f78dea254c37b80a112861be44a0857701ee1b447b142eb8cce1cdc07dca1908c203ea07bc0f70cce016c02c82eb048a28b46f140f79422198c07b83cd0c3a16e207bca111e6e198c07b86f70c5324ac45489490d9e1be437d894107ca27ec47145fd8d9e29d22fdc6970d3200222f8c5e10f2232f44f742eb8c3a01a2138c07504e100ee31382ea805700ac01d45978eaa22ba2bec6f91d3d125e0578145098108e611c85f30389122e71085591b25107e28b82dd0162040a1ebc983070624fc4cc83d712a602842be43d792ca0e0c49f8999134e17944c1848b0a2e0f5c4cc83e509d22f9a1ebc98312ca3d0c0af43838c520e0c46d83d712a6144c0c2441581c225d21ebc4a70f82129c37c838311b6260c4ba853f179a3ee21c1c62905b61be44b286f7179a1bec38b889d11ee137c28982310142105218cc59712e90a96183830102aa0e0a0c9c4971b59044e3e0855d00a614f41eb86f90bf6044c6a58bcd0dee02d2089c5fb0f8214f42ae8053054a0f5c2f886f90c4a1bec2fe841f0f8215740298651022625544648c271115044e3e0855d00a6044c43f80e11195044e3e0855d00a626bc74f80d30a7a0bc437982591a5e28fc44688390ff61d8c7dc81850a3a194c44a8193112221ac12b87270de612ac1dd84af1b72348c7ec811304d20c643d146538cb61a5439c86c109263882328c91711be34bc44245fd8f820a941eb86f901a62f3437b8c810dea17f448b8913123224a45fa891e8bfb1d8c49f8965159a26622fdc7c107ae1be406986fb11c6293c5e686f71ec5107e47388bf083e22022f8c2a511f1175e3938f088b9b2ebc39c45878b0e00222d4c0d30dbd0f5e37a83d68b2f309c44e43d78f8233e2152c7c10aba0b841948bdd08ca393c2af8361027e0e8c12782a512ea259c3af896e854b1f042ae86f717ba11941948e4f06960d84170855f027e0e8c1278abb054a260c4be8d3b0d1233e43a242a5978a0a943e0855d00a62f7423283291c9e0d84170855f027e0e8c1278c2711b61d7c46a42a58f8215745ee84650652393c1b082e10abe04fc1d1824f054a225c3af889c854b2f143e0855d0dee2f7423283291c9e0d841ad82e10abe04fc1d1824f15762f3437c8c8118b2126c02987c107ae165c15288c50fd62322152c49b17ba096437986df0e461c9c1528bf08b2f164c2cd8fc7146a32c456089368b230c0c4f3813900b91636050894915e614f40448e9887b709641ed458b83f20c1a2c4c36b06d2001a1eac3d5139601b22bdc4e509be39d428045618b7616e40c883d100b9139636589b889bb086c0ca443b931e25dc2b5896887f70d7c18041b386be0022054c0a907f606cc26e89e087f70ce4169824f14ca291c09f8f9683af26ac4b08a0512e106ce16981b3031e38da0d9c3390f3502a619c82d303662a2c13b80a9031e27845328e3683670ce4169827900de394c535419991e20ab444b406f85a601c4231845908ca3a14037833904ee060c036882b075e0fec37b843a80df01c423184651d0a0b4c03781b303061f44307824f03ad01be037807108c61164169806d105613940588275007e1bdc7c3860f1abd01be169827904ee02ac0c1819900db01b4037419980e2118c1698bff08b220ac23284bf04f202ac13b8183075e0fec0cc4549818628120ccc6f70a4101c61698c511c920662037c07100de0022272c2d304f23b941d384630989137602c81ab1f61136e229863a89b33b044d58a5d0d26183c32d8da917910fb631285170df600fc1f681dc854b167c4ba853f0936129c49f82a5193d12b634f869d00110ac65c28c5d01a61d045c38e9f18b20a5c1588feb0dee12b4474876311bd12b62568b0d123d12b63a08d571c09111644588ab125a2504002895885d71114175420b8416094a254c2c9052d126630c8de088ff245427b891a889b17d438644478aee133221cc661081b1cdc2dc846114fd102e49c8897179a22da1f9c5770fd50c8636f85931f3d0a5e358895884e301dc1c142118772221a0f4c32f060e07a402b805b0422157c5374209912626644ad894911da35d44bc415b897e130423186aa80a70cbc39d815b00a608062a887c082b70cbc39c873b08ca00bc0078079140601745fb809118c501e602b8c9680a70cbc39c873b08ca00bc6558211174a0174100814302de27b201ac32f05ba2ffc13b82790f8202b40528035041a017439c84650e7500d61978e271b4900be19787390e76) (ReplayFast.packedGroup 6 0xe546cb42e78dee1be466886f518b21bec34882e705c609c46cd8f07072b075415842e78dea1a4414c86f90df61bdc22282e70f2e0e7c1a58aa10412163444942098e423cb200acc8100a6199c13c8653181a12a41048805002903fe00e8673174a27dc37c80d30b9a196c37a86f716fa1bec532814302720e9c322849101fe0d0c03c866704f2004c021871307fe10821a1c6f901a61bd437d86f703a20c0c1c0834b00120d7c23a81b505610c8637b88d104b23212158c6f50df2316437b874505621a2c48f876312f10ac6490876312f507465be80f702eb3c1c704415986ae3cb207fc0f702263c1c3298e08818b1be406986f518b21bdc37d8143027e04e41d3853d07620314553840f08260044009871700f21a440ac80ff02262f7c74f82b10b21056607b8df71d3e074207fc0f705ce03fc06e81591b363c1c190401d8e6e1ce40a286f50dee1bec37c801d0006118402e8a411c42083c10a81d50d8611dc34181751d0e12dc62c842f0e2e19043488f070e8905d623080a10abd007637c86f50e6e1ce429e85cd0c86016c22481970aaa156422e80d30d820074516822b05b61c5c26f817501ee0e0c4c789df12a505d637d86f5145a014c0ea86830e6e1be42aa8c590c5d007636086830df2034c37a8c590df60c2c29e85cd06862f741ca824f072e1c5c26f817518ba00720bac98f12a619746fb8ff0803b1bdc00e8c8517e6241a00ec6fb003a233c45889051afa23aa00ec4df0df603dc37c8745136a12ac257852b003a0edc04b8485119222ac42b88ff11ca0a74431886b02e9121626f86f91906133c1ee80bb05f637dc24242fb85f614721a1c1450456044c1a146438e6e1ce40a2805d0356290471082150c8519464ad857712d50c865b483211d61190e36186830df61bd40ea86f9150218a42af8c590a261c5c348862f98ba1d12314c6f71d0e02822e6c66b0c2e10320e8c5cd095607444a045cd81ee12ac444459191b621fc46588c91aa622fa2b2c619154508462b28211189915961228565115d091e12389d68acb1dd43b38771114a22ec45b83390e72352453242458422317a121c465074e1642108c8af0eb61c0445e41718422222207bc0f70dca1bcc12188d7048a3bb46fe8171149a210c2b2417184863bb407b86e50de6235c51681708acb090c07b86e50de6235c7768a6b02e1139e4bf8763135505c612181710d6a3472122c2450dfa091438080f70dca090c37988d71bfa063c45c8171132a179c27386cf142e23ca273c243048a03dc372817109ce267434285498dfa2652273c2431dda03dc37286f311ae0b246fe4245848603dc37289ab02e2090c07b86e51e31042608485268487090c07b86ef048a24740b8877712ed035e06b873a86b30d042e6424584860914508835907e30ce4632856514050d66121824514220b5c0b886b51c6d090e37a80f70de6090c46689f102e10bae1758650864b1b3c6184243864a090c16e876e84871be412180f70dd6226c12186f51f1a03dc375896309ce1bdc37d80a11f1e15244b943258dee03dc37582430df2258c49e80f70dd602844b9899707e22602121c6f904850be60568cd884871bec17c824305ba0ce413c80ad149a28b2121c2430e8205c435a8f0285f3090c3a081710d6a3c0c17c8e9f04861d043688a9b18b2329c3af817085f3090c0b8875f12ad090e37b81710d6a1bec16486f5048505760ae80cc84871f3417c417182e225f407b81710dca268c12187c112de15ac132c6f5134d090e0b880f70dca268c12186f50df2190a121c0f70de605c446a86e513460b7437789890da21be43b78c810dee3b2a0b8c0f70dde1b940b8898b142209144bb82650c461be412183250e522242192c6ef0dca262c37d88eb1fa603844b4426b8672299435d865504f1099607b86ef12ee24cc27a8a11048a1b944c58fd30dee1bd437c843b1f8905c60b8832501ee1bac37289a90dee02844b9898106b23e3c13286f91bee09aa2d9c0e11135099607b86eb0dca26a437a826484d709ac44d426581ee1bac132435981ee1bac37286fb13510c9607b86eb127a1b944d486f7132e028437c89630dea31643f5417182e203dc37986e511ae185c33587370e720c9467e8a40864b19ac39c87370c2e0c941988e2102260d62192c66b0c2e2e8c53f41718cd605c430b80030b7105c633580f70dca0c940b88b49132905c62e180f70dca05c40c788b9168e2494622802f1fb50c96335800282e319ac001866b0b7d03de19280f70e1637f46128e6702e215fe39c873b149a16cc421417181ee25146128e67067205c2204c0ad08110c96192891501ee1c2c6fe8c250afe19ac3b9894c8aff03dc3858dfd0b7203dc61280031ccd10261638278864b03dc7338c25145a03dc612870b1bfa19ac5ea42c9805e19846c78a350006051420441d193ca238a07bc94f0dee253c0e8894d059222a44a480f712960c9469388e2864b1bec4a741d183a20c9479b89511422185c38b86f505ae254c3ab8914864b074437d82c9064a15fc16b8d730c5115fe0e886fb064a0b244a481bb11c61be445486d3048a231c30b829d18f21fc2192c91503a20b244a48325048a231c30b862f03090c9648a82c91152238c151894903761b4c0298b9311f9074637c80a1128625044a4832503a224aa192c2c91292))) (q (q (ReplayFast.packedGroup 6 0x1e4099401d8266007400a86230c4a173437c8a4b128e24ac45488e310d22502099c01d002a182c4a48a4b002a182c37c81bd003a00543058949004a18a43118625008a173401086510009009609980150c16009400e8e31129104ce0128e3100f3007400a86230c4a17344a3892b1152238c2c98c311775009600e80150c46182c31285d902e200941ca892b1152252444488c7167e06ec15a8b2e804b04cc31480150c1601e446888ed0df2009432881bd8dea266203ccb6902e2007409986290b2601e407b8943171a23f203cc1710b262da40998629037a239c46e88bf0e5601e20dec0150c461be40998625037a229c455838910f906f600a86230df22da40d381bd125a23145df8886837b1be40b88593037a30c446441bd802a182c31186f902e2164c31285d902fa0a740de88831026292c41241bd834e2cba0b8c0150c46182c31285cd116224cc4c288eb11221be41e98958803b082437a80150c161bec11784a701ee04cc3148623003a05c437c82e318b2320412b87370a7a0b9c0128c9c82e3173400a86250c16188c10486f5094e1ea437d8629037a08bc0b8853d0a7e319411e8930803b082437d86f50c52173421d801c82e3173400a86230266082437a8625094e1ea437d8629037a15f407b84ab071605c42b5801c84130054104822e82e3129c1dc8171047e24ba12bc6710d76290412aca5b074508be37a822e847f309c462422f802a188c1178fef127d08be314822f12ea24643b18966845f08fc31480150c161be462c8f13094e03dc117423f8b9a24744c785cd1fe508be29f8b88844f22b4473896b12ea246442688ca84130b5c19c826b0e7104ce31481330df2034a0eac05b00ae157c7b841338df6292c1ca8629002a188c305862502661be40d2c91711ca22ac4ad880911fd04ce36c84a1125e22b44738c3112d502664b284a112e900960028a4b0b9a005430586230c52096437a80050266026431285d90049026604c8f0518ba0d5c1044099936a254a012c259004a22a463b8948804b320412c8865016a0264295829d13d22bd414282870fc624d44cc8257004a13340d1819f018e0f7a0bcc39702c617ec36341338c520054311860b0c4a17345ee865b0d76304c171822e8133229c4558acd1165007600280150c46182c2e68933130a1be452589590fd6251a002c6f9002a188c3058625000a0e5411f8005072a005430586250b9a09540028395002a189400e8005072a005430586250b9a3ac40028395002a189404c88df117e228440988dc813300543128629000a0e541f2859313f622b4451889f09422c3a002c0150c1618a431180d31ec60054311862901ee001406f860b0c4a1734099880b0f9e24cc46288a7109e244c470893504b20a746f383bb02fa05e418d826d013217c2099c0150c46320430585cd1f8e04cc6c9853d002a188c640862901ee089a099c0150c16188c31285cd061a06940ea82551d621fac099891684ab2bec48241d585f624ca0d2c1a5128d001600a86250c16188c2e686f50cbe00141ca81d5072a3174559874505621a0c4fc8dca800b034c1c882971b260d7c29e800504aa24ac44488a907a6252212ac2550ec6352a14bc391052e138c6064297852e00145b4839113ca21fc444888310fa22145768b66800b22fc45088e31102001447041bd837a239a1cac48b156506f64b488ad119622340de8942834b231c48a81a511510e4622288c886bf25dc4a3895911d634bc448434980ea01cc359434391b6263c4888929102622f2190c6f90a390bee46288fb114e204c48941a5902623f200ec8c9115623fc4098916802b069400e8a65002a1cec5bb833d1c66364c32d85cd0dea1bec78381d505f63a1c26085130a2e0ac432f42fb8df62da437b8b7d0dea3c1c37c82fa834b007400a873b16ee38cc6c986730cb6173437d8b690dea1bdc37c8f0716fa069417dc0f7014216a20d2c6f70982144c26287130a2e00fc6bf80130349025604a806c841323044828b03120d01e637886de802b1bd400e8a65028619cc5d289f70cb60e9c37c80150df6044c0ba80d301ee173437b865316fa382200ac5cd003a196c33989f70df231645d280d300f21af45328143027e04e41d386450dee1bec10482791b320b5c389825100ee36b400a420998b214f41048b7d01a60bec4ba89a1018b1c9c06242fb96fa034c0da80c484132da42e5838106060c1c1a5839106be07f438b800f0642037417d85191f9208241a4431993060c644a942e986d60e7a173c8ed05d223a2138cadf115908be3d481b503a32df406241bf9222096c46d417592022424395896c81ff12944a940c581ee1b7a03cc01d14ca050c3398ba513ee17341d386710c8a1bd437b86fb0df2316406980c501fe01e433382790ca6005400980430e260f6451240ff818a1b2400e8673174a27dc37c80d30b9a196c37a86fb0dee299409f8139074e19c432280ff02ea0d0c0e8807709020c0c183827103fa0e8c009871307b2106a0bac6f90dee1bec37a80f705ce1acc11a822f07020e7c0df8f070562365a07fc0d30b9a2df407b8174818b00743398ba513ee1be406985cd0cb61bd462c86f716fa1bec07b8a65028604fc09c83a70ce2191406280ff092a00541738175822605d2173c6f90dee1bec37a80f705ce0e8c1388d9b1e0e) (ReplayFast.packedGroup 6 0x30c4c184ed046202842688c5900a90a6e45e893f0df20a6c44e86f70df612044cc429b8df623dc14d84cc89c727844ee429b8536026424b8f028537001414d85d0899b1be449f898309731bdc0af44a9895217420afc965133202840af44ad816210ea254c0051e0511f61c3872d08fa23da252c0ff0955125e6368efc890b029c260448191ee259431b8b7112c905560aa800e88fb24a44d688bd131e05f442a436f8c7a190423e844286db0c041b7836d0011118e23181aa81333bf44c181250dee266424088bd07061be449f89650132316463344819342269c4cc86fb1a4e23da1c8c3b907210bfe5d283a7042e05c2132c6f705fe099437a8ad11331099617f826488eb265c4d28685133d11462cf870b1896177426c8998888b185455740eb867203ac13b443b84f60644528827888430f942788c4e867f1084175cba5067e0baa210c421149a0d0605983411b191086210841f14a51086262841f87a23ad2175cba503220bac13e441b879216fa175cba50322156c52684bd0b7d0b2616482ea88271d54474420185b20802207c2c717fd102e2898d7280431bec1c5862500410ffe053810287ab16142c341cf8e5a073c1ea89fe877f13cc56741cf8e5a0efc3aa81ce87e713bc38643e9837a1f021f3c6c308ee1aca0e7c6f5039d0f7e22e849487b312b436243bf877e25da1ebce49071a123a1eaca1d0ece0efe325897a87530f2c26143978df6284a1b1c36306ca00221cac2ab03150e4625380f709610e2e28b8c78845f08bc71d8d8e86871bd44888533000a243c3aa890282eb0d0c0ba40bf921e02fc0238b0686fb154439b435f86ce0b2c1cd4343808e3c1a19ac06f1a810cc637887ba81e726c407941598e42056218dc0051e910c360238ec085f717ac646412b89c20fa2055c70b066901b6055806c8237046c0364121824201b2051c0a300d9029e053806c814b02940364127824e01b2048c09100d9022e045806c80230044095400f801e04aa06ec00f01b90b9e3308659052e3a6a172c973130215a44b142dd92de1d4c4ba42b58c3e1ef214bc6f5052d03ae1d180eb07390ac61df8982853b011c14bc6610cb23bf208ec11d00d902fe05f8a0f121d0a4e28a8de084d711941ce839b027e085c02e414d899215a40a68ec4831717dc51d4169867202a439c410794d6119439c40eb8452394205cc0b114d60b5471e8df9174900d6075810280471bd437b8023014225bc4a680351272264c65783f3134d008e37b8993020e2354011818b12de05a46b489890b261bc405c41698a2e1bec47886f71326041c46a81691246062c4b780470d4a361c38b81a705ca22da0b4c51705c605a438b41af815e154c26041698df2257c0b48023006a24e437b8993031625bc0748d69131219e4318826a83171be44af86f7132600d4149893882d31bd44d382e30a2e00d449c86f713261be4636871712be266c17f85d9164d008e28b803512721bdc4c98023134a3d0c4b786f50df2269c4af83e50942111c274897c8047145c01180970985008e0b4810711aa1bb437d88f1116e0a7401a8045035e096428b818b00460b8c14b418b815e1bd40c542979aba248a0c5c6fb0dee264c08388d502d2062c37680351b3e23c445b88d5075219942df8173144d008e3e1802283171bec47886f7132622dc01a893913121be4434895e82d31bec478810711aa145c37b8993097e2b2c0b489890df21bd477e895f134e3d0c4b784a10e462c0a0b4c61f0a3639542dc414d808e25ba083c5170162130c01a86fb0042041c05882dd0a2e20ec5ff8169031601b41e2849700b9041e28b800f002206bc77f8daf031e11841ea402181620b740228107029a1be401083d117fe0b3c13d414d883e0b7428b8b2d029a06bc73b80dc85272b044be426b81d21a046bf425789422c0a01ac6f7132600d4171876f1312095c28c87170bb21bec47880df0802102c14e81a704b21bd44d382850e86376a12bc03505c623543b786bf07e238da01ac6f515d6269449184010dee264c06f803511aa2f3420586fb16ba23c40d3826507ce235201ac6f7006a114211fc22f066227f45d28736845f1cec2ad8a02844f0d0413c420986c20e720dac0471332028449f86f912ca06d4022865f020e145c100c0b11aa106d602387cd131e35342e1804701421a0c09281b50ba206f631282e10bf2093c28983ed00ee2daa0ddc2db0a2e02c46d78f0106fa09ea0dac125008e3bf20d2c8e9052623920b8c3a30736053c6b74125824a1f020b4c2db139104960b88ad480f301e402387191e0e00143e084a70c72049428485170a261bdc0b48721134e1f8454a41699336268444a895d132224dc17f856f108d049603c80470e323c1c100808900a61f0400284bf1a060ec4745811f024e04946718169036a069437c86f707ae1c844cd898712ba2644531893716361bec06e41a5834a1b5436681bb1336261c45a817d0be616aa0ddc6cd0e4222f44d3898f0c8e17cc58241b587a2293471141a591a61c8446d417184021f0440e873b0a2e38843fc84b8804b30ec012899e80f31bd403c41339c3a2e9433b8d9480f306d44d0872712e900963938972803b1a9c3548008802b10ac70d40058df6007403c80150c4a17343118045004a1be401080050c160e5431481a50dea0d0c2bb822680f3)) (q (ReplayFast.packedGroup 6 0x1bfc42b81b50706017c030804b00c60124026882101b621b416d8251108a01ec41e806300c2017c026804900960a5c6bc884117b6105a1fec2df1b050e6637e823e86430ca4044831984861ce215ec11b00b90ad650c8e20810317a41f28080852f0ce452d8a4684a31c0411fc07d10f106d6275885c82bf0ce476f407b81ca21c41c1815f10da06d443a80e510e201ec14c82b70582210441c8a6b06721cd439c407b836a21d40af886d1496214c42e80e510e213dc07b805f00c2012c0318049009a01ec2c08820836b039418c415f852e0396072885d02be21d4002875f10d9057e37a885d0eaa21e2072c6f510f102661e084be80f7012c031804d00c2012402f8099087e01ec0b980e5082e165437b887102be21b432389ea82bf012c026805f00c2018c02480e5082e1bdc43885f7036a057c43a804b009a017c03080630092039420b86f710e217dc03d817319660c844258a9d06720a641608a8b107202c405680d682bf012c026805f00c2018c02480e5082e1bdc43885f700f605cc04c8ac7087d0396128823f01ca213c300807b02e632ca072c2b50dee21c437e88790ea235e443a407d8eb6217203dc6f710e201ec43a87510dfa21e203dc07b10821bdc43880db10da0adc0258063009a0184024805f19d2105c0be85f7196501ee12882db0732025c0af807b00fa0af4190884b067209dc16a80e510710af614c82bd04ee0ce442542db85b621d20afc3211096057c42e439985b621d413e83390707212c190c77510b9057e27b84ff0a0613ac429884f02be20e218cc87105b71d9c42e4099813221d437b86fd10e21d4443c409981320ad643686f7052f036c43842518dee21c211fc2ab047d026604c81c102a508fe382884482a71a4c32d863d0c761b0c3608153044a114c1288221948230520dac841056e08820afc7b510ad036e3b8885c813302642ec86f70dfa1c14381887110f2211442b80db109e18343ac886c81b70aac025804d00be01840318049082e1b8c1f940998bb21814301860710e2213c3828703108a215c15584ef10da0264438408180f6020420240998e1a1d9407b8aab10e901561698a7280571bdc0af81b50132269c4c1805513321be44b2802b131e187c14b82b50b7224fc1d885e516c500ae37c899902be06d404c80db00aa167c11f8383127e0e640158f431a2a14c429c8f8b1856047c50484e3024d08fe0da8ec682bf1bdc37c80551306057c1c1893e836b015406d85f90951036e37b80da81df08fc56a40db8632144c28b803f00aa036c17081b5049e03bc0de823307d906d606d841d0631036e18c8517036a236c37d80da836b1bec02a83190a260b6c4c184a7152a24fc4cc8ac1036a25d218cc3190a32143444e896513061bdc37d80a1082a23da18cc93f13060c8428884b881b7036c18c84a881b705cc254805501b6107218cc8f70632129c2898a95127e0ff437689ad000a31b404c431981420c621fec4c9113a0a7c02a82e104b2100428e82690616107412781bd07fa0e6a20ec49701310ff611a83ec87e311c42174359905a1fb44e9429d8c3636a20ddc47b085e16fa0c6c9710ece259a07cc07700e628a206dc5f90c4a0b8412785170a26184a049c60f1b5100ae023802b1a521f02015c7c10dee00ac023800500aa144c2fc85ce8057011c049898f1332164c37d80551c1a092c002862511ee24fc37c85df01b603e446d818d0a2e00aa0c6c03f03ba067453d40f98c4a06ec01f80f881b7015416d86908127011c06d818d012626b42a88557149a02841ac89aa831b011c14783f100a9024e049804701b60ff420e80a10132383414e818d0e3d10760238e6887fb011c39680551e5d024e02380db01261cb47604093808e015404980a081b7011c06d86f71cbe26aa049ce0d0aa6024a06dc04701b601544d58cd301b6011c54e80551d81036e37b80470c12036c73543f18c3e0a3a1f7c70b1d810fae02a88bd056e26aa1e1c4bd096e10ea1acc047152e2f22195c5071cee341c2618acb008601b402e83ef07e10ac667280cd0a610abe1f5846b08da149214dc661146a10e432b87370656188455442398aa21cf20f5c219028201720e2c6990c7a07ac6dd418586b2035a07fc85100ee10ba02ac29b00aa187407f80990872015414d861d01fe02640c285bb0b720f0c1e687d3038a20343e0836e838b0a6c02a861d030a16e41e685bb0fa606443e081c50df61bdc43b8b551915071614d80550fa6254c4c1889d09f218740c285b905620ec407b84a4830b015407f8099134e260c330876b135903fe02a829b09521bdc4c186fb1bee1be43e988f7113a259475e80a101863a5202ac05511b603fc4948185000a26b437d847c830b22f44c7805511b61bdc4cc80ff1252269c157817d0472069c65a40ff853603fc289805511b6061404c81c518da26b20e2c29b00aa236c07f8513030a269c37b8f9313310616311818481ff1bdc02a88db0536260c4a980a101fe12a40e289ad07fa3bf20e2c6f7117a263c02a88db000a343c4d386fb1332164c2f0817d11ee069c19881c50d6e285a1fecdf707f9015637b80550ba21bec02a80531915015637c805487e3117420e4055853601546fb83f080ab0b5c4cc88bd0536227437d88f70552069c02a85131ae60fc64d3809907e23ae44d6405592ca) (q (ReplayFast.packedGroup 6 0x3164069894309c2028401e802312861be402986f518b2082c6fb8d571119014e002803d12e61bd416e40238046001437a80531df901e600286be80a7001402982d71ae6144c6fb820b00f216cc4c04079807a1bd437c8c59041600ac3aa86b917dd014e25086f5007a001437c8c5900561bdc0298755132e319c49e40538dea1be401e8c5904161bdc4988979084202d4010888e80471bd400288d904462332002c0050dea00f4015802300f21c8c4b7805318da03a2029c005007a1bd401580230e4625bc62e805311961bdc4b5807901d202245ee80ef02261914138896881d31d8448c40238dea008c25440a192d62b344974023800a03a4050826518da1bd437c802b0df61bdc08c80230d0d04663448fe481df2eac30f82c881d3082c37a802b06960d5c190834281431bd437c803d18b21d14015407f9ce615645d28a410cee1ce2032c20500fd01260328136807b1bdc050804901de1bd40158efd095206f408c803d0a2e0b8c1c58df7035e01147e68bf9038a03a400484bf02c63f546678e0c8233165c45d403d8dee1be4050804901de1bd477e84a9037a082c01586fb02321d544ab8537111e030c154811f1262144c6b982d70079047e10586f912ae1bdc1e9897882331bd437c86f701420124077820b132e258c767889b01860aa408c84211279046610586f7014201240778997034e1bd477e851304a2021446c40498df21bdc050820b0dea00ac0928efd095201242fc8119132e3c9c4cf88bb0b36069c08f87d3131a17842e4411f932e24f42f6811e82331bd401587550dee049477e84a9009217e4457897901421bec297823d0bc224c43e989768093049437a86f700923bf40508e0d095209342a7870f0e26145c2898a81074e05c2024c1250dea04642e8402980920d6200ac04900520052005c0490015032e02480ca835b01240d642db809200a4675407f805201fa158c029009231ba00dc0290092006a152c029093909be0148c9484d3012464c40018052000211fc0290efd08a6014804913a10196024802900c905760248784809f0124027415b80921e4209dc0490f0104de024878c823b01244fa41198dee028409b84bf09823a2c08c80e90e2e0b5c1718ce282331bdc0508137097e13045e58e8b0762046409286f500561bec33c815b0bf2086c6108ce31da237dc08e41378df21bdc05081250232144c37a8efd0df608fc3c7802b023a047e4cb8963127a3c9c7bf411d8f1e14ba08cc1250dee028437a86fb0fa63bf42548617071609a4389811d098a3a2c1e88bb9023219bc50a805d04262a0208cc137023e046460083a304520e1208ec2690e26049437a8efd0c2e1be437b80a109520e2c25d85b90a3616f4336866f023a07ac355813b094634340ae839c84d3049437a8efd0c2e1bdc05084a9071612fc26087171d160b5c67142518ba20b5c6b9411d8dee0284706811d04a214e474584591d85094637c86f7014238340ad870f0e2610c41288c2f098a176c04882b1187a14c2128c3d10b6e367208ec6f701421c7c0c482510b623a2c1e4811d0ac109466e785b8847f18942fc83e905c2093c1c583ed007e2a1a105c6fb041623d400288f10dea00ac3af88e884471d5401541bd837a17e4170824f0d32144c1f6420b8dea00ac37d8412841319b4724418589be26c46d7883282f3169c4c7411792f20c144ca4101865e350c06b40e58446243205fc04706720612040c081017d036e072870b1b86036a072c0e5008e045a072c0db0f6a040206dc0e5008e036c016810186720402007c04705aa0c8c524836102f230040b18011001e0296052827883f30894105417986460822056c121117500b605680db00621c2c0bc8e9b0c3200b20eac70b0e1a10640dac8b7031626220bcc0f70e1626c450e870d03163844090c767115d039607283ef022f2a7405540e58e16036c0728ec10203352406b40e58e16271a06dc5150162019c1d48e48815b036c15588e901ca02b447380470eb623da056c0db055623a4056877111e102b6291806701b60aac16a840315160754056810700b9039606d82ab0672100a06dc031042100b62b28a9116a900a601488110df220b40148811005a1bfc41a402d8eb62062014c0db102a1284014802d09aa15a440c40db805200b4023883501b620b440c84eb10b1036e0238835103215bc014802d09a613a4276880b0ff612a46fb812510521d4c4184081960e1cac4b9407d83f207c40908117086e0172030c07300ea0db4152405f8cb6001451688d700fa017c030873880fb196c516800513161cdc51a84391482186c07d405f800a24ec00286b5153a017c636894f09360ee407b897f1b4e327a030ca410cb600142498d791316018445c86271b150186002807d00c226aa03eca410cb61a5403dca190c7501860be8061000a31b4194890d04b60c2c07b807b12c209a438d8a4109260014194890d04b60c2c636894f01ee196c439826f1132025c2878179020101ee002890d0e4a096c4a780f709923e22031c6271b5101860028ab10b2616544ca899d0c1a196c6d4815280bf25bc0028970807b021446640178092005c3c4803c809301240728870809b093c1fe404987320122025c61b066d012603d884f0092215c37f823e8093017c030804b00c60124026882109de020203dc07d10f2) (ReplayFast.packedGroup 6 0xbbc23085b51de505a605a800502822c4c30189a3135203dc25682d50f5505360a6895e828302d407b80050e061c144b088f302d23be458981a3028201e40e1806705aa0e9c1e185b883871b4444c857b13c9068e0028169016a26a437e8d89000a05a45898ef90346001405a870312c21c144798899018605a4589857b0dfa0a3c0eb41a381ee02c40338185898a0f44724416981ee004c03f8141816a0014094c9250dfa139a009c0b5000a1c1438186fd135603dc79c80130ab215440d5897f02521d8c492412991e6258407b8067113220cc06181d6802702d40028f390e0a23cc38189610dfa26ac21380f70da204a40098899034606144f2401381ee02c40098463098904a605a8f3913561cf419c81c281cf23cc4d580b51132258421380f70da2068c41989e48053039c0948029149a03dc2ad80b5000a19ac4d1867502820f3c49d85e502d22652102ca410e7505a639d8a410dfa3c320a0c0e7005203dc0948a4d0ab605a40a0873a82d3039c0948029149a03dc2ad84c4825300a42ec840d01cf02d407380051e71039e01480b501ee0014094896101ce26ac0238e3112e2268c13f89b7083205a438288f31f2a02d44b0889901c225fa0b4c0f70ab206ac4bf870502d223cc0e2c0e11131070e3a08c4481cf02d400280e7124a02d45ec416981ee02c478040e78052001405a812901ce05a44b840e78672001407b8239153a268c07389b682d303dc002833912c215dc0b484191346019c44c80f706722584368883313ca23cc3d982c3016606f6532873f174a09340b84169800a03dc0b48a4b136d04a6002812901ee00a405a81b79c62268a0d1c97f0ace15ac1fb89708253001435a8350805300a4064c005162500a60e285d9000a3bec01482c5000a00a405a88b9019224ec2f68c72819302d400288b90052071477d85d901ee03240598a690cde268c2f38c728193001407b81c50bb20f3c01484c50b723bec1d38dab1e4900fe1d3827c805307140028efb0bb203dc01f80c7005214540de40c781621e82014c0b5000a24ec0e28efb01ee00fc2ec88b90bfe17b44d1899510f62a440148b5504562a040db8494805303dc01f85d9016a001449d88b90bfe268c0e28efb0bda2654548812910f6017402288f30b6e19646178e77133a25c44b0842d0856031c4868b9f0f061bf414c83530051031e07b8efb1cee258405884c5027e23cc063834d04162492063cefb01ee02c436980290532070c07e80bb051500a63698285050e067c0d180c7019200a2094c0f71df602c413d82d51e4900fe05a800511e6226401f88b9025224ec2f68803132904a605a85d901ee1b440de850709be258403c89e4807f07140028efb0bb203dc0c78a59038a001477d85d901ee00fc0948335000a02d449286fd17b23dca094c005038a3bec2ec812905a63c92050c3d10141071605a815b800a26a208fc79302b5042e05882c70a1610ea05ac10b0e163b04380870b02161b8408f893d130213fc371898d016a148c0e28ed51d823a6c49e8ef901ee1b4437f896305ca088c10284c50ac621ec5668996840b081407b422392c623d476a8ec1127a3be4368805900ae2d5444d86fd0712265a105c05700b203dc2618b550a4108161e88e49090601720e2c6e1021623d43858ec11d36047c49e86e3131a3be407b86cf016619bc53c86fd1176265c61886ff12c506f66f080f6823f047c37086e30216263407b83cf0e163be405a8523037a131426183a70a0e145476a82e51b5627020decef901ee02cc3378e9a823f1b84371810b131a1c2c07b8e931d35044e5e985be8217042c07781130dce2332089c10b01de047c39c86e7021603bc07b811307a229043ba88c2822703dc39b837b174903be07b82eb01de03dc1758112835f1d6c46d41838c3233220b1c0f7024b1cdc39c85591481047e373866b02331dc446a4113949a0d0407b410b82161b8c4bb87711311042e07b8e31164103a63ad897681cf02a420c401381ee02c47ca84c504fa3c046bf821b0026065205ac0b501ce03a41be80f681df03dc75a83d101dd03a607380b50dce1b8c465896901d203be07b82eb14a61312074c0b50dce232c07380f70dc625a4175841e81cf02d407b80e71d123eac59040e781ee1b8c37388cb12d20bac33a8ee2816b1b844b9870b008e3a747b940a18cda1702044c18300a902164ce88d3054223ba027c7b10f5e18b40bb804f021608fa03cc97f12c23abc2b4804712e1014e62f88b91fbe23ca01ec1891a69008e00280f700ce3bea010c3610641001637a80050ba21be4002802112c61bd4015875512ad0086002802100461bd437b803d127a014c44d8df71df9014e002898101c2082a01ec9811582265a010c6f5000a082c015805300f200840428efd0eaa17e444788af1bee0e2c498861707ca00f2042c5170eaa223a01ec90b12ed008610580c30046128437a86f9007a316426786f500561d540028efd0042082c14f80c30df61bdc26f85f90a6e021203cc6f500561bdc71440538dea00f437c86f700a6316478a802a80a700f400280e70042098c37a86f9005601e46fb87551be5008e37a803d000a00ac4b3875512e5008637a86f9007a316410586f70046232c16b80530112102c4b58967125e008427483e5189e2232044c03d00461bdc4b386f50df2))))) (q (q (q (ReplayFast.packedGroup 6 0xa8401a418782d21c2c41989bd0082137c313818702c600ca0c3c13109d605a44de870b1066189c2c789770082061c0b9804d033a26c4099882f0dce25e42c985dd177a25e44bb89bb163105a64de870b1066010409884eb123605a470f8187043608643b487391831061e313824b03bd05a638589b1174a3b520b3c0af027e3012099c13109d61c2c41989b1137a137c09988af00820b6401881671f2904ce38589b1106626f40e081330e1626c441989bd1f2a1c2c41989b10162137c261813109d61c2c41989bd01b6246c4d880b109be0ec41e783cb078225dc37185f70ed230640d58d03174a09f457c820d02e616ac2ca836f12f5059e17c820082c70fd4248842282631c2c4d881310822292c71741318262255a099c4df1b5e34f425680b117fe0ddc40b84c3028a061c1e5805c82631dc44af412980820b44094805d08e60f0409681b11cc20ffa096c1db04260772094c3cb091a1092086c7b311cd033603b8073019902e637e86ff0e761ce4086812906c20d9c072899d132a166c02389710e4e258425080b9002a1b7a05cc73b0e720434094899d132a166c1b0804712e22584250812d06ce03943938baf01ae02e479c86de825b1cec39c810d02520d9c479804712e2226437f807912c220cc59c412984d626744d189950d0a166c09488d705860b4c4798749117104a6135804712e2267439384650252262c00a8a4d0ab6253c24d870114c22652094c9950c8a167c5d7867d042e04c4094816705be2bda094c6af19461d3a086c73b0a7a1ce43228c6d146a280c4c5812d021a235c37e89b7132a253c37f89b110d60b6a086c73b1406050c6d58139149203943348a35131631b44a780f70dfa2e04586899481cf29740558f1a816b363c6228d1d0d2a196c39c81450356115c62140a98286089a01fc9a918ae1492014c88d0ad2223a009c0050025005607b8163149a156c54c4013816a00fc79c8ef901ce25c400989950fda03dc36886cd02662aac486899d01521cdc29e8ba5040600542938129016a25fc0738e0112e10056214842d00521b3c08782b1021a005434681a8815302d407b803f1e723be4526866b0ab602a439d4129816a00fc79c8ef901ee04a452686750cd6156c1028f0c8253058c62240ef8ab23f745d2403f816a03dc01f8b13036e03dc01f8b131c7a03bc05a8129124a0b4c0a0ca6b01720bfa094c6b5070e3472077c0ef0e0204a4622870701ee00fc58985590356103c41980b50e0226ac073897112c215dc21386d10f660a4425e89e300d904a601f8b1314d63c3401f8b131c6203da077c0b5007e2c4c07b81b701ee00fc58980b50026265445c80ef0d0a08bc4ce40ef816a23cc009899500521b3c50b403f816a04a4479803f01ee03bc0c4814112760f3c683820b0989050605a812911e603bc0c788b90026265401f81a702822264154817300522cba0a0c0b501ee1b447ca8daf1276137c285896100f22b32077c0b5025223cc01f8013132a03dc0b483cf07a224ec07780b11de60dfc492890d028234144b040ef81ee05a405a83cf127604a44798013132a1b4444c850101de1a3c4b040ef81de370a0b4c0b501de26a44bf803f01ee131405985bf0cde37b2094c0ef142500fe07780e70252068c01f8129016a039c4b88013132a03dc0c4897f02d224ec0e284c303ae142c560896083af1c1c29041c581ee02d40738971084e1b44058806d0a021c0463a870713560f74223896082d303dc0c48191031e04a405a84270da20cac4b0807902d202c40368833146631d20b4c0f7032202d40c7818902520cac03c896112fe14f405a80f70986137c0738971084e1b44366816901761f541ee8c75021202520b4c0b501ce2cec4b8403f825202d40738971002603dc47981691276075c01f819103120cac4bf89610416130c28a81c4841702d44b0842701ee1b44058806d113220cc63a80c307ba134201fc0b5132a075c45c81a7005203dc01f80b30b7e199433780ce807f00fc2df41d78c4227120b4c0b511e6004c4ca80f70da205a41f283251172031c5d488988387016c1404169816a23cc09480ef01ce25840b481c3002604a405a80f71cee226445c80ef01ce26540eb81730347210c0d141d78072069c1548029038d070e07b818f05a609ec05981a38b7e11942b14169816a25fc05a892501de1d8c5c08f72825302d407b83cf07a20f2425e893b0252210c1bf8ef304fa017448683a7041e03bc05a80e700262654014836f133a05a447987010e0e26ac4b0868b0bf905a6492814117023b5a0a0c0f715c6202444c80c7117104a607b83c305320f2405a84bd07a2004c4ca86d30322063c0c4805d117204e404a80bb051a2cd447940e781ce02d402385d31355039e05a80f701ce3eac79c40e79d1203da009c0b5000a05040098f390c06268c4bf86fd0ebe26aa054c33d1a39004e37b8703002602d405486fd0e0a039a009c0a90026050458986070a4102a600980f70a2e02a40a08579162502a600980f70a2e14540a080ef02d2068c094833901521cf2094c0b5002603dc28b81288347068c07b416981de03dc0588559174a06ac0b481a39c6218d20b4c2d91cf1004e0b480ef002505a605a800502822c4c303893b0c1222e40b48899007215ec382870311e6258415480c3162a03dc21d84c10986) (ReplayFast.packedGroup 6 0x126097838d0616011c4b88361121a1cac7eb8049133a1a9c08789a91d36315c09886450cb22c4c39941318d8e18ec2488cde821f29040288be280931bfc185804712e204bc1b0890d0e560d9c0728fd708d20d2c4bf87ed12c201e425081311d36290419c84490a860bd4179810f03c607940244131808e25c44b084a1025e0d9c1c6836101ca24347eb86a102622904338848e826325c4395812f0dbe2c4c77c820907ad04be76a8d1d188a02d401d848b121a022c5928dcb19ce38c402389710dfe235c006825b0e562dfc4b0410180261492045cba50432083c10a855b1c62122c5d1870101161a546fa408b933a022c48689250dfa0404097800d03062a0430d8332825f26542cd88d7121a096c0238b8d12e10406023897101af12845c040b59a3a311408086ff008e25c476a86fd0e02364c47980b511ae096406b899d025b196c34a8739056a353a06bc99512c2253c07b85d6816b31140238ed5016a035a080c90d124a0404479834d01ca311402389710e56253c24d80f71daa25fc3f686fd1c02265409688d70dfe2e044d885ad0b3a06b2080c7011889035e19780d70202210c09c816f03d104b605a899d132a166c4a78c45008e25c424d8727025303dc0b0402f9c66011c017832f0e72035c39a810110860b640dc40df86d63d9a057c2c1039102b616f8c10814f0eac2dc40358cda33f2014c14d12f9009e002872d0ace01e46f887d91daa3b0400086e10ece011c4b3802700521bf42b387010806011c4b384a11bde00040788035014e0a8415588cd042200b4025893118d202ae1f284d1050616ba053c5671bde00d4386409986d60ed201ac0f10bd600d405685890012093c1da403581e217640ff85eb151a093c056402789421d9c370872d004e1c04201402781be0ab4013826104b2081c4668a490dfa0c8c5dc80f1148e1604056402781860ab450384d106963974144870d0b8a03c200cc3f9176d00365908f388003137c38589bd136220cc09884eb001a25dc1e78001098602bc526830f0ab216fc0f5873880031c2c0008e9a801b04c4275800112fa00343b28c18801b04c4275800112fa00d40e081330b3e1c2c4d887b718da387a000c0350e1604cc417813109d626f44d8800d1d2625dc0be85f700320e9437387db080226cc01386db0002169c2278ef0804f26f409884eb0e1604cc41780350032137c4d8800d1d2625dc1e084c3012e05f415b8a4480031b6c12e825f1de200041de400d8e1626c400c89bd0782137c56580350e1604cc417813109d619bc5fc8a6512ee25ec0068c18803300d43858133105e04c42758833137a26cc4d884df0132009c0458c19014e00643378bf912ee00344bd40199a72022c23283a70c8a14f43738057015e04e400c8b2b1205006667d89770cfe162c00c40a78e1626c404c8027011604cc417813109d6096450988e88117156c532402781321c2c099882f026213ac4d8802704b23d54474808b0ab2292c710803a81171c2c5094027806a1c2c099882f026213ac4de89b109be029c013897b09861b9c1d883cf12ee17dc0be8ea0804f026438589b1004e15645d2855105da0dba013c099006a1c2c099882f026213ac41989b3136226f426f8c190156006424c89768033022c35a80df080205f42fb82b70dce09b44ec812f063e0c7400c879f0f2a1e2c01381ca81570adc749897702fa2764411830b1206162c5e18da3027214b40aa40a78e1604cc4178035056e04c42758833136226f404b80af166225dc0be8a4481331c2c099882f006a0adc09884eb106626c44de8099012e02bc598897702fa291412c8f5511d2364c50940998e1600d40e0813109d626c44de84df098e0f3c4bb80990b2616544bc897b0c1a054c4014099806a1c2c099882f026213ac4d889bd09be131c1e7897702fa17dc1d886e70b5500ee5598ed4806b04c427584df0e1626c44578035097e1c2c41989b1007626f41e5805d015e04c427584df025a22ba01dc13109d622bc01d8c1900b6137c4de870b136200d4187897710660104099882f0dce02644bd81cf0b2a029c055812912fa33d42f78b6e825301040b1803310dd02ae18781cf12f6016c4bb80410e1625e4055824b16c23b0416f82b3151a08642c4839a815725e42ee85950dce2dbc67a40a7915e1c2c5054099807626f43858a0b0156016c3858833137a01044d884df0132377c58c83f10845026626f89bd0e1626c401a809909be26f43858833008226c409884eb006a00ec0948169014e059a0b4c05700b606040f7880f17f2085c67a817b13aa17540ec416789be1c2c4d8812d806a1302094c04108e60f04242805703de203c5fc86a7139902ae385830d00771c2c01a803b06761cea01dcf6b1a3900d63858133026213ac41989b1137a00d414c82df05a223a4094805b01563474559824b0432388401d8903068e219a055c13109d602ac48d41298e1604c42758833006a0b7c48d89b1174a02ae3b48c18806b1c2c41989bd008226c426f8167006a2e9402e83cb08ba282c212403582d2137c4de870b136220cc0b38133105e04c42758249030e00d40948621051e25dc4b381c3094234ec055812d11d102ae19d824906be02aa096c9790b261b9c58541298082064c03b812901a900d6124805b00821854222812d19ea23a40ce84bd04b2)) (q (ReplayFast.packedGroup 6 0x146384187800a0bba0c0c005117105c6002897e82d300143f64151800a249209ac0050a3d04b6002899c825300144794123800a268a07fc005127503f6002896081bf00144d840dd800a253a069c00511ad029e0028898813f0014384407b800a18ca024c0051329011e002898a805b00144db4025800a012401283871da90096002802500922c4c0038047005a24944d4898b0e021bfc37e89950b2601ec3228bf9013e029c0c088d711721784198409f800a23cc62b890d0e660c2c04f407b809200b437f8695007e109c31d40498d2a196c39c804900f62902024cdcb009204b434a81451e7d012632d86950e7201ec0d5402d800a3b540168049004a1c0437f86fd014e02ac3b388d881570004078840317b62872016c005009200945898047019625dc48d87010dfe1bf41b089791ece159c01640a78d2a1f9c1b08c55004a29240b18153026a2fe2016c5dd12ae000447480a3168224c40618bdb111e00b44664049840e001437e86ff0e0200945898007008e032c0538049082203c450e84a102a1029e3a086ff04621bf43808025000a2c4c00380f10806054450e40a389420fcc27780aa812b001472088f303ea2492040c00511e6048c4b04045800a011203ec00512c2235c12b898a808b24ec4a788051315009600280450102009434a8659010618ec03e804706c20a745248f67033606ea040c12d1da901160028045012a020437f80010d2a196431d8025008e028c2ec86190c36337c05388510b7e115479180d31ece1c046908eab00fe313402e8c511df21c32069c6950cb218ec02380250146186409440a78d2a196431d8047004a028c30c822d044a034a051c6590145011634a86590c76009402380450c32028e2dd80ff19e5011634a86590c76009466f8a7d0d2a196431d8cdf012a1bfc012861b008a028c7b387010c22037c6908eab0d8e21440fd83930b7e03740828f23097603f2051c6950cb218ec66f8e830049025637f86950cb218ec012804708f603342178eb681031a5432c863b084e1bfc04a8081007d025634a86590c76025430c804708a611c40538442812b1bfc002893b12fe011c065896100f2128437e8c671329020601286590d2a017c741403f800a011c0658961094201e4003803e804b19647944007800e00940238718800f00140b487f7000e1a5474d400782d21fdc0408095000e032c38e83e107aa061c4c6800501961c744d4800101021fdc38086fd11ea265c5ed80a31da9001e0b4800702e202040a9c63d00fa18ea051ca4911b102560b480950e9e1fda04ac005000e18f40b4808102e218ec03e81f701961c743fb870111ea26a41a5837506c20024493843d08660a9c0a986ff12c61b5c1438a070176226c0518094830f05a40c3800501961c744d480811da618e20c3c18702d21fdc04083610e9d061e0b480810fee001c31e81710c7601f4524847b085e001474d829d104d001e17380070237001474d4007800a05a4065871d02e202043fb8ed50dfa265c5fc8361064e3d9c0c0867b0606122426e8007023604d461e827d07623b420c0c361064e093c7af830282e305a404087f718aa0d840b7c0051da905a60238005061a1fda0b3c6a3001105560b8873e829b166c3d34149808e032a060c26101820a220a3c16f08f10406368810082570d0c486402b805626aa094ccdf1d05047616381ab08120522086c50719f5034e34a874f0d8e2c740a684948197032c48c800512e21dd44b340cb819625ac4b3800512e21d6c37e8974819700144b88967025225cc065802102cd032e065812912e6292c0aa40cb819625a40028971021a232c4b3894309ee1d6c5ed829512e9032e08688cb025225cc00289710dce259c3eb8169128613dc3ad877112ea25bc739866b0dfe14f439c895501a6290450c846108ba044c4b684ab0efa21ac09580cb125e060430c870d1b160adc45640cb8bd22c9c1f287a50fd60ecc3468edd028e047406541838cc228d45208a19079a044a0c0c12912e600144b885d90bc617ac4b788ad0cd6093c0bdc73914ce29020b4c12900fe25ca0b3c75b12e9058e191827d04f20b4c0ca410d800a0634086897302ce25a2086c00512e2058c0008967031a1dc44b9896f067229ac7188297020e157c4568143072a04320b3c967000a25c43b88b4712dd058e4b3800512e21d6c37f897482c30ce460a415592ce00144b8877112dd054e588836e80fb07dc0f8807d001210cc3bd82bc829b117c26d413386ba06ca098c24f05a60e6a094c0050319047e5dc8cba82230004386410f92d2011c4c740f38d362faa024c8e9000a23cc3ba84030ee2237c52588f0804704bc024810f025e04a44ce86fd132a3f5c353804906c224341b4834b00be26a401185931316196431e863b03c221442388d7b1d5609dc46b4023825e1bfc4b08049004625fa04fcc5712e2258425080790e5604bc4bf87ed0e5e0c5c189831511ae0384292852711320444033894f136203cc740809f0896047a094c049025e25fc09986ff12c204c40948a4b004726a4023897109420d84486872b06ce039447986df01c2008c44c4129808e25c44b084a1025e0d9c1b0890d0e5604a2099c049025e043e05c8e9a80930124087899d0263166c2a4410f809204bc1c68fd70dfa1a9c4ca810f0b263a6c4c586590261) (q (ReplayFast.packedGroup 6 0x47201fc6ff01ba03dc024859b0e4e06ea009c477191d00160978005014a00ac023807f01ae004c37f803e82af1bfc09dcb7f01f9035e052802b0292035c052802b029204b408580490b361c9c01e86de824f09e413e818f030d047637f80dd01ee06ea085c0a50dfa00aa084c70301bd032e3af8170814b001402380a50e82191407381b7016b180c20640b1826e06da052c12f025a01242cd8741014a037407b803d0c8a06dc13b8136814b066c09787411496039a04ec22f027500f601e812e80c30964380812880b31c04015403d800a011c0ab80b1007a03941cb80e50256096c06982cd01ba05c419c87b302be047404b8189014a1c1c07e80df00b2089c11280ca80b31b4c29f8714807b055c00280470c8a0424094825901a634d419182d5007a1e0c0528059016a008439e8061013a045205ac109025209640698005008e055c16a83231766191401e80a50f060f1c2dc8181025a056c0f1800f016a00aa084c64517ba0e5a058c157000a011c322810901622e7c06982590252042c39e8396821700140238157021202c45cf80d304b204a41948396816304ac072825b059a034c5ff80b1030904260ab8005008e1914084822d047a042c5cf80d3024e0964094410b825603941a2825b01a504260ab86dd000a011c32281090256039412d82cd01a6314425682eb0216137c28a815b0ac203f403c80ff03c6180c56680488213055c5cf80d304b204a4084879d072d04260ab8b9f01a60964094870700f214f436e86d70211055e3228005008e055c072812904b2034c0bb815d05d6056c0f1816b014e05c40e181a082d708f411c805d032214a40f6837f083601b20aec15701ca04a412c80d30c8a29bc0b581570252029c0b8815d0dfe068607080fc82bb001402381570252039412c80d302ba19145378171014e1b74015856b13ca070c07e40b58bb2180c05a417781ba055c094825901a60394322817714de029c0d081c38dfe06da0bbc15702520964069864502ee28b40ad41b18ebe048a0bbc72d02ed068607e80791aad05de124816b829206da0abc157072d057626f81cb061e0652093c35b047a08e47128d6300ba0c0410681ed0836049a0abc005008e19145ee812b04b6034c16183390e7a14f417580dd03961e62002c6450b3e070c002812b17ba09140ab413b844a017208ac3070702051a05acc8d00910186039814700c10276008822481170ca40498e4b0e7e1a741ef40058b3e055c0d8812d011600ac39081c30c9e19342ca817102d2191413980050ad615d42b9827b01a605ac04e822903ca1b7c24f80b502ba1e8c08a82f6816b0c44179409d84d204ec04e8b9902ee0a92002c645025a167c0e1825f0116055c13980050e0a02d20cfcc27014d05ae1a78151026f1ce439b82251481027604e859f036212cc2d18b98816b00ac327864d0c8a06840b580d302520d5c2cf81b1094e1c842ca8169016a1d143418093030205f45cc813704de1b7a0b5c0d302521c842ca81e702ee0d5c3a2816b025e1a0c0cf809303010686322827a800b167c0e1812d0b2a022c01581570362191412f8273000a0124390827b01a61b7c0b485950c9e167c0d882770e42193432281a104de04dc140827f03010a060be8b9883430a040c085e103410a06390827f8e8a0c6c112873684f728b409742778e42286a139c25b01a628b4122c4a70169055e2cf825f03860374525812e819709140ab80ca84d71c14024408b8b3e097c0e1864504d603745258ab301161cda138c6ff01bd09ae2cf812d038609ac12f426d81ca1b7a135cb810292126c39386fd0e020124094826b1606034a135c149094216543228e310e7203dc197812b171a1c04072426592421dd44bd426188ce22dc300893884bf04b40918647008d078e09686490245046608c88c303c6034a08cc25f01a60464466425f8e0222fc466825701a605243a0802511a61c9c3b388d91496008437f823111820de437e88d083c3233406984f709fe078212ecb6906520c6212bc1a9002a0032120c24102520a8c0c0415381ba03dc07e81710a7e2e82041c08302a5094629185628497148c2af40118a460042124c5230ab9032e29c80ca848b14c40654127824e032a11ec54f019508e62a980ca845f155c065422d8aa2032a113c435019508962aa80ca8147177c05140af8c0202ba030c3fb00c100ce30a8032820f0ce408342238c42163a10ece7b02b50406366810084331564695421788a200aa0ebc02503ad07fe0ff8170842b09cc0b842138ae203f2108ca1d008d082e1b9812a841318ac0954207880604a2102c207025503c607880488407104407e42019c2a03fa0fdcf45008d07de6fd80dc83eb3ccc01541f1989600aa0f7c245030107ae0ee81e98e0206e20f1c775119907864638e93118900160028ccc8047001401140b5800a02d2097c005025d022e002808a8077001401d4085800a02120eec0051035014e0028052801b00140064079800a01e205cc0050171039600280e4822f001408b41d9800a339a0ebc00509b1072e00284e4819f001406741c9800a08720e2c0051a39070e00289fe837700147c441b9800a31120dbc0051d81039e00280e6836700141b841b1800a3c3a0d6c0051c3106a60028ef88347001466d419b800a174a0cac0050a01064e0028832831b) (ReplayFast.packedGroup 6 0xb6402081db0206041413a8a5a80db00ec517402f800600ec0e581c5037200ec017404d800600ec06f400383721c04077803b01ee07147198a77168a19ac0d5800308ba0134115806d0a6903be0dc80ef022f00940e240ef83721c0407781c5027209940dc8149007603dc2ca8727041228bc24d8117139e237a08bc1b90eea23a415386fd159e045a09cce33065e2d7c5328843027204520c2c8e309ee23a20b6caff169105ae4a584f712f505a62f588ae828b38cc53b809c80bb198439b8a35028a18f431d820f143201720b3ce130e1903d627d844c81e736cc467407795fa227201dc077007606e408c81c503d603d40b386ff025e1bf407985dd022d059e09780ef923a1dd44bb403b80ee06e408c8167025e07140f5803b164a1bfc33580ef0bb203ca0b3c12f00ee06e408c81eb0196045c11b81598dfe03ce0008a2a81971bf40dc40c592ee17d449840b18196048a045c375002102162b4856b12c9020e2fa893e80fb1bf402440779c620712036c2410c7e0542029c0dd09360312027c12917e604aa026c61b0a7500f671a806c8047020c4ed4009804600240a480b103b9002602981dd00ee008c01e8051009e03cc0ee8053007a008c03b815902b6017c042804d0e4e002406982590116012409d801500f9022e02780f300f20774029802300ee05640ad805f010a1c9c004809301161a0c34d812b17e607d2026c15b00be093c0ec859b0c360a740248b4902d611dc0268c3682b303cc02981dd00ee002402780d304b2008c01e86ed0e3a049439681b6824b093c0128099015a186c0ec813a81e71bfc02781dd00ee03cc02f81b681e71c0c0fa812501e6013c095804f02e207740ad8085009207d40048023026e15ac0ac415f871e2a841c2873f07be37aa092c04f00ee0774029824f05320494609815a824b07d4079c72d033501de027807702d9033e0a180f280ef077401180cf14821cf40ee8023024a033c0ee8053007a01dc027829901ce05241258165028630145e784df0a1e02ec07e8079168103ce2878041166603ca067c0cf02af1bf407340cf819e15640fb82250936013c0ee80770012034c024815702be04ac3958183160607ea0afc1dd0042039a0abc04f009215640fb8225093603dc00480d304b2053404240cf80461cda03bc04f02e201dc0fa804f036101de0c2804f03ba1bf402480210292013c095872b030a008c0ee812503ee05c429f80ff09ea126c12b800901a609645a980471ce602e45208a1908c2044c5ce808480eb1dac0b84033806601d403b4051809a018a027c0090542046446d80458eb62332011c02300a60024150811911b6077401e8045011a34fa011c1dd00a600f402280230012034c12c804f00a20372027c023007a01140ab817103ba014c046815b029215040678299049e013c07f800d09ea342a0abc17103ba014c01e8045011a056c3aa81f4819f008c14c8053007a01140ee824f009e072400480d304b20142046c24f02bd0146127805102be06da028c00d0292009452581d9000e055a027c0410c4e373410d81de807b0024578803d01a50116073811b0292059c37f80fd0942008c00480d304b200340ee804518da06340ec87a6808b008c02781670c8a1bf40228048809f059c069802303f60034322800903ba1004073814902e20144042867903b2068426486fd005a013c06e8219148202e2027c12300921a143938169093614fc2d28b2907760edc15780cf178e169c3d78283009e023411f41a181ce052402880850e4e059c01181d90012034c12c800d027501460b3829903ba008c07381490012034c12c81fb001a061463689e100a207dc37e8165073a01241b086ff025603f43958b0c830b059c0b6c17102461dac0ad416780120a8408c88db0ada1d7c46640f38a1e2ae2011c00903ba008c07981190542046c09eca4d067a02e2079c02301cd00de2878c048047002402981dd049e19ac3368023033607d2011c29902320a84011813c80130774029812915e2002407988f1049e186c01b88f7013202b43358206815b093c6d4847702cd00de01b81290ea223d201bc053001203cc478861b03ba093c0b6812915e219ac009816a801304a40c2803702522bc402981dd0532093c0d088f7013202b41cd836900121a8410381491f2e299452586c708ba092a0d0c12902bb1d6c474403780a600dc07988f10c1e23a4476816d040204a40ee815d0eb623dc52586ff03ee084c0d287ea806f04a401b818481e71534094403783f603cc476859302da080409485f515e207740298299049e081c0b58a410676121c22d845d17d637344748683006e13fc2e383e50426324c0d0415d91ea1d9c09440f38252014c0ee88e902ba093c103875b148203cc47b41a183ee0ee4203415d82ba04a20b6c12911d205b43ad81f4809b0134313824f0466035434e803280ef189c127807709220f6406a416d82522bc4029804103ba0a640d0824f0c4e013404c8a8d03be2a945f5883f02da36a409e866b0e990686094818582ba23a20bbc6ff000101a60b282230c4201a20b5c24f1b16057e3388a65148202b20aec0e702321dc47d1411d84c60adc0f7410b8c420a4a052c00d0dbd00d60a2860318d600d4167403f84b209da01ec29f014d0016052802b000a04b401e810b007e052206bc0490b36)))) (q (q (ReplayFast.packedGroup 6 0x254c11888f704b200ac00a80030b42026c56780f5113a266449f808d006500ee017801b0e022594017801b002a000c12782cb0e0200ac4c780591332177404e81b30346128401d8b7d009a0ce45648045026235dc4a9836314ca01a423b8627127d013600a804d02ea12840df86de8077000c127805f14960584012804f12a6236c4c785fb042e0d941da8076805f00bc3ad8003007600545258bc500360274035808e807700bc00d803b0eb6255a01dc0150e8200ec031800d005e02740748b6900ba02e42ca80a481731d6c4bd40a589421c8c36f409d812e0052047c03b11d200543a08063119a09644bb8009001a00bc00d800100061684506870d011a0b7c04780c480c7000c127833905a6291c0988d771826053c532808f02bd0176017809d002a0174031409d802a00ec0018161005e006c0008009159e03a2047c003049e189c533805114820552034c0030672023a01dc01500b200bc01d80638eb625e202cc0030596093c3078058807700bc00d8001002a025c031803b0eb62fd44ab4063802a000c165824f00b3000c02c8a410ce2065c39b405984aa000a027c65b0006093c363806319be353a026c00305960ca41ad8a888077189c3ad8930805f000c00a805f03b200bc026804f009204a400d80fd01ba0054001807900761a0c049808d1aae029a01dc01b00f20054001805f025a1c8401d404f80360054001805f025a1c8434580790077013c09c803a809b011c13580030596006c07e801500be04b4390824f0d16353407f80790c4e299c5208b4b151100be02280158036000c01b80fd005e027401581491ce604f405e801501721284380806914820ca422b846102562d3c089872b009a0122017c037005e02ec02c402f806e011c0ab80490b26006c07e8129005e04b405d802b0292128439380bd01a6096405240bd806e000c19c80b8807703dc094803b01a500be01b8129008e055c0248593003603f400180bb005605246368021094203dc01740bb8e82039a04ec037016100ee39080fd04b216b406e401b8006040c12786ff00da006c335861b0872362c009809d0e0600ea009c66b002501b614b8002808b292c001401b8006040c52580030206006c046809d00da1c0c022406d8e0601b400d80030206023405f809d8e0e0142036c1030e0601b4001805f008b0aec38380ce80371c0c37f81cb003600ac46d898f113a02f44cc401b82061bfc381804500da00ec3398003049e189c5338a410036027439d403b8006093c3138a671482018c1f3873f069208d45ad401b808a10040e5801b17c21c0c383849b001a0704004803b01e6005c4bb8c271121005e2ee897911da005c449406d8006093c3138a670441011638186ff008a02ec015404583961c0c0068045017e07cc383806c819f07cc01d40bf801a011c07f81c9000a04b402485df1859011600181030cb604dc38181030006017c5f08045093607cc0e581050eb624c45068390817b0ae456740bb91b624fc44e85051331006e06980dd033e05c200bc09b0efa151c2a584b107b605fc00d8017017a038a04bc003026e19cc532809d1531017600186930cb6024a02bc0b901cd00de00180e7006e00a404b80bf00ba29ac0838149049604fc05d8103026a072c021833900ae094c14c80f7145a15fc42185b719ea098438640978052017400180e714d6041c0a48037049604fc05d81cb0672015c129829901ee28b433081d4806f0174014833f006e0a640818001036a03bc371877112ed017600180e70052041c535814905a600dc1258003005229ac16987dc806f000c0a08a2c8053000c073825702ae00a408180010e0200dc45b89930b0623c201bc0e70232055c014811d02060004097402982ae039c00180d71ce601fc12b81490e821c0401b823100d2025c478897d1326257c4a680291a5e225c02e814d13350176001807f0872017400e829b03a6026204bc0e70e0200dc000815080d3000c5b4836104b900de073800301ae1c0400481571ce614f403f825702320524067815912fa264c4a6849b0efa225c25782df1456025c5478069006d033e0018e7300fe137c0e582bb05be01a40678c0482b3039c38081518012055c08c812f94561dc410a4105928e2bf444841038dfe039a077c00103a9035e073870101ad03ae27b8a2a81af0024073811902ae00b40ac40cb91d2223c54f89568177000c16a80ea80db0024386406b89362fea01dc009001a1c3201ac18b1179000e03581b9000604640a4803b006a01b401281e9025a04a439382590dfa035a036c03502a201b43bb812280db05c401ac06d0372000c08c8149007603dc0f58035038a2d14592866b061614f40f480bb11be245448f82590936160425588a50762186c5e040bb83d21dd447481c5017601b40dc8b250a7a2d14185866b000604640f58149007603dc51585d9093612ac1d884cb0b8102ee01d8944806b01b40e28b45164a19ac01a406d825e06e438081b9022e06e40a4803b00da126c517406d8372000c08c803b00da061412c814902d61c9c06581d080db032c00181eb0ed901ae01d8271037101365ce812c808301242cd813a8007000c097402f82561cac4e7400380061c1c0264003809a000c26f803b03960aec23f8185054e1c0c017820b00da13dc0358b950176067429b8d650c4e) (ReplayFast.packedGroup 6 0x1fe3708061032a1c32035c00100b2012c02186e100160524001806983961c32030c00105aa0164370800b0e02036c0308d6b0959018637082bb0e19017638080da80b3019c3b380590bba25da02cc00b02ee1f22004c00105aa142c256400180420024000801a805715044a240038c32141c08683cf1a12050c212849300050006005811900ba020c00086fd0292009409680610092009e2cd80048003020c009800b023200940a4805d004e01ac000805300ae096402c808c8003002c37e8083004e004c015800100ba021a015c05d0056002c0a48025047601fc0348bc50a8a1d9c6f940278016009c040808d8dfa0112040c00b0232004c02982590292020c01b84a1004a015c02e8058804f002c37e805d01060204041808d001605240418013004d01a6033806300d201b42cd8598811b00ac000805d0216021e38680858ece05a4033407f8c36093c16f8099015a19bc0b2824701aa0aec03f40838dfe002a040c00100ff1c343b381fe80b3166c02c402b8056034c0058021004a01840ec814900be1bfc002c0050275000e001825080fb000c10e407b800611d203bc005139d01b6001820680d3000c1024067800603c2031c0030405017e00180c880bb000c0d44059800a1b7a02bc003133d014e00188f480a3000c0ad404f8006249a026c0031135011e0018950808b000c4cb40418006260201fc003135900ee001893c806f000c4b1403580062632019c003117500be001890e80570034005811900061bfc38080aa804f1d9c01380ca80531a6c04940218006046a00dc00302dd005e08f8e6e802b000c10840098012004e380800a801b1bf4005c003036d001e00180c90e1900160038003801600140068003149602f2006c00d02e200ac0d88045000900360028003149600da002c00b000a00340018339168a02f2006c0e7000a000c5a3800a800b0034001800b0672001402f8056800b003406e800b000a000c0098149017a28b437f849b14ca01e406f8d490101004e00681d9025a00ac0738721001a037400280f70016025c00a849b04d900360098005001600dc001800d0dfe0ce45a28a2d14ca3524626800101ee005a006c003006e002c5a38003000a002c00d8013001a22bc3ad88bc801b00344c7839511ed00360ae82ab0316003200dc1cb01b60aea00ac00302c204e2005c0130006002c0c080d3003601fc52580150319006e00d80df0dfe002c001802901ce006c00580d3000a04a412c8097021200ba00dc00b0026000c00d8033004200d4096805f0dfa10e40c1807a806b002c06e80330292126c07b80d3000a04a412c8727173a01f2010c021000500ce00580030052002c00d80dd01ee034c002812904b205c4073866b012e14fc24d816d005f0134096401b8016037406980050252000c023801b0292126c37e802100922c3c095401b8016000c00d802980be039a00dc00b0056037407b80d3000a04a4009812d03b2006c01f8096803704b40c08015808e099c091400b800600a45258029001619ac01a80050026005406f818503c205ac37f87031d2200cc45782fb12f1005607b80290016000c3358005001239cc5a28a4108c214d42dc400b8052000c525800a801b03a44c7400b801a001400480130016000400a80178dfa059a00ac017000a002400980150eb6005e0058001000a002400980168017002c37f80050012004c00d801583e2005200dc75b0015005646d80eb12a5002e64d8945119a0014474825912ee004c457817d0bee1bfc3ed800900060e1c39685930662006c1788a390776002a002c003002a0014161802f000605145358a2d01521194125402f80060ce40338c510379001600a800314960054002809700761c1c335802f16920ec40a9402f80760054002809701ee1c1c069866b005e04ac12d8035025a05d4020404d8092166c029403b802a0014383803b009a04640d7404d802a000c5258015000a1c1c33580b50076004c3808032807700043358013115e233415b86e70b0202d44bc40358006004c51a8dcb01f62902019c11d0dce1d6c45e89991d221602017cbdd0005001638380048037047400d898f117a3a440c5401b823a00343ad8977115e3d544a2817d00361c0c4bc844119ad006e08e801a800b00140008013005e046437e811d1c2628aa017c013006600043ad802e806700044bb88af119a0adc0c5402f931e236c1f5803480371d6c00bc977031622ba002c0d3008e0054001805f000a004c0c0870515be012200ac701006e02c401540138006005400b866b0c36362c127817b0025005e0178003002a006c01d806d002e03f44b2895712b2239446481491496250461380d11116014449640178076006c004804d0002013c08c80170dfa07cc5154017802a00ec0198003009e0464525801b009a0004004800d09420704200805900ba1bf400b405d92ee251c47580871121005e3868acf002e252202cc00300a30234028404f80360134000803b0012003400a802f00661284001898f13060214518870d011a0144041404d801a0054017803b00660134250801b000600ac03c812d01a604a4525872704b2037c040808d02490136001801b1496058401281d70cb6254c46d8983133214fc0428fb90fd6014449f4033807600bc0018015003605240a2810f034606cc525800911b6)) (q (ReplayFast.packedGroup 5 0x1bf400c4007802e00540268045000e013c15f81b9003e00a637f8036803f005c01a8015077e0132003c017002a013402f80030096006438083610dfe00e404c80068033005c01f80170eb6010200bc00b0dfa017c00b800b002a1c0462681770e19005e00b800b00320054380809500be01a200cc003002a012c014808d016e016200bc05f002a020c00b80190ed2245c442870109e638fc38640198372005e001804b0052022402a806700ba00f400c8017029202341b08011012601cc0a3401780322df4001805502e6005c02f875102f10066041801f0032027a00fc00300520154025801506b639bc06c801f039a2bba00bc1cf002e00660128020802f00643a881b9002e11ba00cc751039e1bfc0dc801908dd01760438096802f073c001807f0c8a005402580290112017404b803d078a10dc07683af013e280400b4019800601fc02580290112017404b803d078a00640998098800329e400040238046000201ec03d0001026e0938000813304c4000409782c60002044c0890001024e6b68000811f371c000405580aa0002007c00f000102365248000810f0c2400040818742000203fc21f000101f626b800080e30dfc000406f835a0002036c32d000101ae6d0800080cf3144000406597660002031c0b30001018613e800080b309e4000404b86460002018c191000100be0c480008057063c000402985a6000200ac01b0002000c007800a8013000c0058001049e0c8c52483611ebd000e00d80090016000c00a870100b10056004800b0e02000c3b3802e8013000c0048013005500260108001006200a4005814900960aec0048035008e00ec1d6804080130aec005814900121d9c00a8945171e24c2014c001002600a4063804b000600e43b281988053002c030802900410186009800300c200ae01c876700550186000805f0026002c0a480310dfe018401a8045006e014c051803a80c3000400586ff0062017c009814900ce1d9c036801500c6028c498405d80e2000202cc0330556014a01cc053055a0132017c8af055623a2015c8e9055a223a001c00d000500a6000806f005100262a2802a8007000c0104007806e13cc0b34003803600041c38059008a002c01786b50082000c01d85e909fe001c02580330012013401c870100a6069c06084b506aa0f8c0e38065015d002601d84ff029201ac0048b75006d001e02084ff0bd2001a001c001008201140a4805d009a01f4030804b0066010c380805300d6000c070803680d703dc2c04061808a017403e8acf0069017602e800080b32d8403080590bd6019a02cc00100b2012c090406180c21b8403f806b0221) (q (ReplayFast.packedGroup 4 0x3dc07e84a10092166c03b812a800b00040058083000a009409680490e020024072800f011a0d8400f80928013000c0008079029205c42a081010002009a002c00100160524041807901fa128402f8049004a04b42cd80130252001400780a703262792002c00102920394002400380a200060068001001201142f580030065002600080030109001e0668dee8007001c00180650035001e00d80011c260024016400180161bf400a8019009a000402384fd01ee005c0054001803a071400c800b0052001c001801d00420004008806d07a20064022800b0e02014c0198015008601340a484a109e6030c1e984d100760f7430c8a208043007408b800a803b006402280030016001c1b080650056024c01981f9003a015c380807b0b36285c029401980422d82008c003000e002c3808015030e00640a4809b00de018c0178011022a022c048401182920c0418181fd012201cc00840218056008200ec361011a012c0188023003a052c17440318096199412180808057000c0058361012602340258007002a009437f802b016e023c030807d174e03e40a3402b801600940018361012602340038015003f2ee4025839f05fa09340a3806100c6311a00cc05b006201aa000c02b0c360004050866f00c601c200bc70100721c32003c021000e) (ReplayFast.packedGroup 1 0x4002807500050016002800102450016006801b0002002c012812d0292020c003800500260024007804b011a0d8404980b7028e0182004c0010252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460099 : (runProg 6 (evenMask 217) (s2460099,get4 s2460099 0) p2460099).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h64 h112 h122 h123 h181
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have good : Claims4 f s2460099 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1056 u69 69),Z1799,Z2667⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4017,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1322,(R u71 Z2003 71),Z2805⟩,⟨⟨Z576,Z4081,Z576,Z576⟩,(R (R Z1476 u89 89) u125 125),Z2241,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z872,(R Z4145 u112 112),Z872,Z872⟩,Z1584,Z2422,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3967,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1116 7),Z1849,Z2689⟩,⟨⟨Z443,Z4033,Z443,Z443⟩,Z1379,(R u57 Z2076 57),Z2840⟩,⟨⟨Z618,Z4097,Z618,Z618⟩,Z1505,(R Z2274 u112 112),(R u57 Z3116 57)⟩,⟨⟨Z902,Z4161,Z902,Z902⟩,(R Z1638 u128 128),Z2557,Z3427⟩⟩,⟨⟨⟨Z187,Z3983,Z187,Z187⟩,Z1193,Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z480,Z4049,Z480,Z480⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R Z2906 u128 128)⟩,⟨⟨(R u70 Z676 70),Z4113,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1526,Z2332,Z3211⟩,⟨Z951,Z1721,(R Z2593 u122 122),Z3902⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4001,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2784⟩,⟨⟨(R Z550 u140 140),Z4065,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1419,Z2224,(R u57 Z2947 57)⟩,⟨⟨Z768,Z4129,Z768,Z768⟩,Z1564,(R Z2378 u112 112),(R u64 Z3273 64)⟩,⟨Z1004,Z1751,Z2651,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1077 6),Z1828,Z2677⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1346 u59 59) u155 155),Z2016,Z2811⟩,⟨⟨Z580,Z4085,Z580,Z580⟩,(R (R Z1480 u89 89) u125 125),Z2252,(R u123 Z3050 123)⟩,⟨⟨Z880,Z4149,Z880,Z880⟩,Z1590,(R Z2430 u112 112),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),Z1860,Z2693⟩,⟨⟨Z453,Z4037,Z453,Z453⟩,Z1383,Z2132,Z2847⟩,⟨⟨(R Z627 u69 69),Z4101,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,Z2304,(R u57 Z3123 57)⟩,⟨⟨Z911,Z4165,Z911,Z911⟩,(R u65 Z1670 65),(R Z2564 u178 178),Z3602⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1200,Z1905,Z2755⟩,⟨⟨Z493,Z4053,Z493,Z493⟩,Z1405,Z2170,(R Z2910 u128 128)⟩,⟨⟨(R u7 Z706 7),Z4117,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1533,Z2341,(R u123 Z3255 123)⟩,⟨(R Z976 u148 148),Z1727,(R (R Z2616 u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4005,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1291 u154 154),Z1958,Z2788⟩,⟨⟨Z556,(R Z4069 u112 112),Z556,Z556⟩,Z1423,Z2228,(R u57 Z2951 57)⟩,⟨⟨(R Z789 u112 112),Z4133,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1569,Z2383,(R u64 Z3277 64)⟩,⟨Z1032,Z1763,Z2655,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1093 70),Z1837,Z2681⟩,⟨⟨(R u65 Z399 65),Z4025,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u123 Z1366 123),Z2043,Z2824⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,Z1487,Z2259,(R u123 Z3087 123)⟩,⟨⟨Z889,Z4153,Z889,Z889⟩,Z1618,(R u64 Z2449 64),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),Z1880,Z2697⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1387,(R Z2141 u170 170),Z2857⟩,⟨⟨(R u6 Z651 6),(R Z4105 u112 112),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1516,(R (R Z2323 u105 105) u125 125),(R u64 Z3172 64)⟩,⟨Z926,Z1693,Z2579,Z3651⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3992,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1210,(R u6 Z1925 6),Z2764⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,Z1409,(R (R Z2194 u59 59) u171 171),(R u57 Z2917 57)⟩,⟨⟨(R u71 Z721 71),Z4121,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2361,(R u64 Z3265 64)⟩,⟨Z986,Z1736,(R u123 Z2629 123),Z3916⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1295 u154 154),(R u71 Z1988 71),Z2793⟩,⟨⟨Z564,Z4073,Z564,Z564⟩,Z1428,Z2232,(R u57 Z2955 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4137,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1573,Z2389,(R u64 Z3281 64)⟩,⟨Z1039,Z1775,Z2659,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3963 u112 112),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1100 70),Z1843,Z2685⟩,⟨⟨Z431,Z4029,Z431,Z431⟩,Z1375,(R u57 Z2067 57),Z2836⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,Z1492,Z2269,(R u57 Z3106 57)⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,Z1634,(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨Z161,Z3979,Z161,Z161⟩,Z1181,Z1886,Z2736⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,Z1391,Z2156,Z2892⟩,⟨⟨(R u70 Z668 70),Z4109,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1520,(R (R Z2327 u105 105) u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z933,Z1707,(R (R Z2588 u113 113) u122 122),Z3854⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3996,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1220 57),(R u70 Z1941 70),Z2780⟩,⟨⟨Z522,Z4061,Z522,Z522⟩,Z1415,(R u123 Z2206 123),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1553,Z2372,(R u64 Z3269 64)⟩,⟨Z1000,Z1744,Z2647,Z3922⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4013,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1997 71),Z2800⟩,⟨⟨Z569,Z4077,Z569,Z569⟩,Z1456,Z2236,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z856,(R Z4141 u112 112),Z856,Z856⟩,Z1579,Z2399,(R u64 Z3288 64)⟩,⟨Z1048,Z1783,Z2663,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1057,(R Z1820 u164 164),Z2674⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4018,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1330,(R u71 Z2004 71),Z2806⟩,⟨⟨Z577,(R Z4082 u112 112),Z577,Z577⟩,(R (R Z1477 u89 89) u125 125),Z2242,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z873,(R Z4146 u112 112),Z873,Z873⟩,Z1585,Z2424,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3968,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),Z1850,Z2690⟩,⟨⟨Z448,Z4034,Z448,Z448⟩,Z1380,(R u57 Z2078 57),Z2841⟩,⟨⟨Z619,Z4098,Z619,Z619⟩,Z1508,Z2276,(R u57 Z3117 57)⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,(R Z1639 u128 128),Z2560,Z3446⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,Z1194,(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z484,Z4050,Z484,Z484⟩,Z1402,(R (R Z2167 u105 105) u122 122),(R Z2907 u128 128)⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1528,Z2333,(R u64 Z3220 64)⟩,⟨Z960,Z1722,Z2594,Z3904⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4002,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R u70 Z1950 70),Z2785⟩,⟨⟨(R Z551 u140 140),Z4066,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1420,Z2225,(R u57 Z2948 57)⟩,⟨⟨Z771,Z4130,Z771,Z771⟩,Z1565,(R Z2379 u112 112),(R u64 Z3274 64)⟩,⟨Z1013,Z1752,Z2652,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1830,Z2678⟩,⟨⟨Z368,Z4022,Z368,Z368⟩,(R (R Z1348 u59 59) u155 155),Z2028,Z2817⟩,⟨⟨Z587,Z4086,Z587,Z587⟩,Z1481,Z2253,Z3052⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,Z1614,(R Z2432 u112 112),Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),Z1866,Z2694⟩,⟨⟨Z457,Z4038,Z457,Z457⟩,Z1384,(R Z2138 u170 170),Z2853⟩,⟨⟨(R Z628 u69 69),Z4102,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2306,(R u57 Z3124 57)⟩,⟨⟨Z913,Z4166,Z913,Z913⟩,(R u65 Z1673 65),(R Z2565 u178 178),Z3613⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3989,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1202,(R u6 Z1912 6),Z2758⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,Z1406,Z2185,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1534,Z2342,(R u123 Z3256 123)⟩,⟨(R Z977 u148 148),Z1730,(R (R Z2618 u59 59) u179 179),Z3912⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1292 u154 154),(R u7 Z1971 7),Z2790⟩,⟨⟨Z557,Z4070,Z557,Z557⟩,Z1424,Z2229,(R u57 Z2952 57)⟩,⟨⟨(R Z814 u145 145),Z4134,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1570,Z2385,(R u64 Z3278 64)⟩,⟨Z1034,Z1768,Z2656,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1095 70),Z1838,Z2682⟩,⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u123 Z1367 123),Z2049,Z2833⟩,⟨⟨(R Z601 u5 5),Z4090,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1488,Z2263,(R u123 Z3088 123)⟩,⟨⟨Z892,Z4154,Z892,Z892⟩,Z1621,(R u57 Z2490 57),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z1881,Z2698⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1388,(R Z2142 u170 170),Z2858⟩,⟨⟨(R u70 Z661 70),Z4106,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,(R Z2324 u105 105),(R Z3183 u190 190)⟩,⟨Z928,Z1695,Z2580,Z3661⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3993,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1212,(R u70 Z1935 70),Z2765⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,Z1412,(R (R Z2195 u59 59) u171 171),(R u57 Z2918 57)⟩,⟨⟨(R u71 Z723 71),Z4122,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2362,(R u64 Z3266 64)⟩,⟨Z990,Z1741,Z2630,Z3918⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1307,(R u71 Z1991 71),Z2794⟩,⟨⟨Z565,Z4074,Z565,Z565⟩,(R Z1450 u157 157),Z2233,(R u57 Z2956 57)⟩,⟨⟨Z845,Z4138,Z845,Z845⟩,Z1575,Z2390,(R u64 Z3282 64)⟩,⟨Z1041,Z1777,Z2660,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3964 u112 112),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1102 70),Z1846,Z2686⟩,⟨⟨Z437,Z4030,Z437,Z437⟩,Z1376,(R u57 Z2070 57),Z2837⟩,⟨⟨Z612,(R Z4094 u112 112),Z612,Z612⟩,Z1493,(R Z2270 u112 112),(R u57 Z3110 57)⟩,⟨⟨Z897,Z4158,Z897,Z897⟩,(R Z1635 u128 128),(R u57 Z2499 57),Z3386⟩⟩,⟨⟨⟨Z162,Z3980,Z162,Z162⟩,Z1187,Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,Z1392,Z2158,Z2898⟩,⟨⟨(R u70 Z670 70),Z4110,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1522,(R (R Z2328 u105 105) u125 125),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z939,Z1710,(R (R Z2589 u113 113) u122 122),Z3866⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3998,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),(R u70 Z1944 70),Z2781⟩,⟨⟨Z525,Z4062,Z525,Z525⟩,Z1416,(R u123 Z2216 123),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2374,(R u64 Z3270 64)⟩,⟨Z1001,Z1745,Z2648,(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4014,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1999 71),Z2801⟩,⟨⟨Z572,Z4078,Z572,Z572⟩,Z1457,Z2237,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z858,(R Z4142 u112 112),Z858,Z858⟩,Z1581,Z2419,Z3317⟩,⟨(R Z1051 u69 69),Z1786,Z2664,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R Z1824 u164 164),Z2675⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4019,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1344 u59 59) u155 155),Z2005,Z2807⟩,⟨⟨Z578,Z4083,Z578,Z578⟩,(R Z1478 u125 125),Z2243,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z875,Z4147,Z875,Z875⟩,Z1586,Z2425,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3969,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),Z1851,Z2691⟩,⟨⟨Z450,Z4035,Z450,Z450⟩,Z1381,(R u57 Z2080 57),Z2844⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,Z1509,(R Z2297 u173 173),(R u57 Z3118 57)⟩,⟨⟨Z905,Z4163,Z905,Z905⟩,Z1640,(R Z2562 u178 178),Z3545⟩⟩,⟨⟨⟨Z189,Z3985,Z189,Z189⟩,Z1196,(R Z1901 u69 69),Z2753⟩,⟨⟨Z487,Z4051,Z487,Z487⟩,Z1403,(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨(R u70 Z679 70),(R Z4115 u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1531,Z2335,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z973 u148 148),Z1724,Z2604,Z3906⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4003,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1283,(R u70 Z1951 70),Z2786⟩,⟨⟨(R Z553 u140 140),Z4067,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1421,Z2226,(R u57 Z2949 57)⟩,⟨⟨Z777,Z4131,Z777,Z777⟩,Z1566,(R Z2381 u112 112),(R u64 Z3275 64)⟩,⟨Z1019,Z1754,Z2653,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1089 70),Z1833,Z2679⟩,⟨⟨(R Z391 u137 137),Z4023,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u123 Z1358 123),Z2038,Z2819⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,Z1482,Z2257,(R (R Z3076 u59 59) u188 188)⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,Z1615,(R Z2433 u112 112),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),Z1869,Z2695⟩,⟨⟨Z459,Z4039,Z459,Z459⟩,Z1385,(R Z2139 u170 170),Z2854⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1513,Z2311,Z3158⟩,⟨⟨Z916,Z4167,Z916,Z916⟩,(R u65 Z1679 65),(R Z2566 u178 178),Z3641⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3990,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1204,(R u6 Z1923 6),Z2759⟩,⟨⟨Z501,(R Z4055 u112 112),Z501,Z501⟩,Z1407,(R (R Z2191 u59 59) u171 171),(R u57 Z2915 57)⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1535,Z2353,Z3257⟩,⟨Z978,Z1731,(R (R Z2619 u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1293 u154 154),(R u7 Z1976 7),Z2791⟩,⟨⟨Z560,Z4071,Z560,Z560⟩,Z1425,Z2230,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,Z2387,(R u64 Z3279 64)⟩,⟨Z1035,Z1773,Z2657,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),Z1839,Z2683⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4027,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u123 Z1368 123),(R Z2059 u112 112),Z2834⟩,⟨⟨(R Z602 u5 5),Z4091,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1490,Z2264,Z3098⟩,⟨⟨Z894,Z4155,Z894,Z894⟩,Z1624,(R u57 Z2493 57),Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),Z1883,Z2699⟩,⟨⟨Z468,Z4043,Z468,Z468⟩,Z1389,(R Z2143 u170 170),Z2859⟩,⟨⟨(R u70 Z664 70),Z4107,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1518,(R (R Z2325 u105 105) u125 125),Z3204⟩,⟨Z929,Z1696,Z2583,Z3749⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3994,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1213,(R u70 Z1938 70),Z2766⟩,⟨⟨Z507,Z4059,Z507,Z507⟩,Z1413,(R (R Z2196 u59 59) u171 171),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z726 71),Z4123,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1545,Z2363,(R u64 Z3267 64)⟩,⟨Z998,Z1742,Z2639,Z3920⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1312,(R u71 Z1993 71),Z2796⟩,⟨⟨Z566,Z4075,Z566,Z566⟩,(R Z1451 u157 157),Z2234,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z847,Z4139,Z847,Z847⟩,Z1576,Z2392,(R u64 Z3283 64)⟩,⟨Z1043,Z1778,Z2661,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3965,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1103 70),Z1847,Z2687⟩,⟨⟨Z440,Z4031,Z440,Z440⟩,Z1377,(R u57 Z2072 57),Z2838⟩,⟨⟨Z613,Z4095,Z613,Z613⟩,Z1494,(R Z2271 u112 112),(R u57 Z3111 57)⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,(R Z1636 u128 128),(R u57 Z2503 57),Z3415⟩⟩,⟨⟨⟨Z163,Z3981,Z163,Z163⟩,Z1190,Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z477,Z4047,Z477,Z477⟩,Z1393,Z2161,Z2901⟩,⟨⟨(R u70 Z673 70),Z4111,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1523,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨Z949,Z1715,(R (R Z2591 u113 113) u122 122),Z3868⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3999 u112 112),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),(R u70 Z1946 70),Z2782⟩,⟨⟨Z526,Z4063,Z526,Z526⟩,Z1417,(R Z2218 u105 105),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z732 71),Z4127,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,(R Z2376 u112 112),(R u64 Z3271 64)⟩,⟨Z1002,Z1746,Z2649,(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4015,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2000 71),Z2802⟩,⟨⟨Z574,Z4079,Z574,Z574⟩,Z1462,Z2239,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z860,(R Z4143 u112 112),Z860,Z860⟩,Z1582,Z2420,Z3318⟩,⟨(R Z1053 u69 69),Z1796,Z2665,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1076 6),(R Z1825 u164 164),Z2676⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4020,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1345 u59 59) u155 155),Z2011,Z2808⟩,⟨⟨Z579,Z4084,Z579,Z579⟩,(R (R Z1479 u89 89) u125 125),Z2251,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,Z1587,Z2427,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1142 71),Z1852,Z2692⟩,⟨⟨Z451,Z4036,Z451,Z451⟩,Z1382,Z2117,Z2846⟩,⟨⟨Z625,Z4100,Z625,Z625⟩,Z1510,(R Z2299 u173 173),(R u57 Z3122 57)⟩,⟨⟨Z907,Z4164,Z907,Z907⟩,(R Z1661 u161 161),(R Z2563 u178 178),Z3548⟩⟩,⟨⟨⟨Z190,Z3986,Z190,Z190⟩,Z1198,(R Z1902 u69 69),Z2754⟩,⟨⟨Z490,Z4052,Z490,Z490⟩,Z1404,(R Z2169 u122 122),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z704 7),Z4116,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1532,Z2340,(R u123 Z3254 123)⟩,⟨(R Z975 u148 148),Z1725,(R (R Z2615 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4004,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1290 u154 154),Z1952,Z2787⟩,⟨⟨Z554,Z4068,Z554,Z554⟩,Z1422,Z2227,(R u57 Z2950 57)⟩,⟨⟨(R Z787 u112 112),(R Z4132 u112 112),(R Z787 u112 112),(R Z787 u112 112)⟩,Z1567,Z2382,(R u64 Z3276 64)⟩,⟨Z1022,Z1760,Z2654,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1091 70),Z1836,Z2680⟩,⟨⟨(R u65 Z396 65),(R Z4024 u112 112),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1365,Z2040,Z2823⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,Z1486,Z2258,(R u123 Z3086 123)⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,Z1616,(R u64 Z2438 64),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),(R Z1876 u5 5),Z2696⟩,⟨⟨Z460,(R Z4040 u112 112),Z460,Z460⟩,Z1386,(R Z2140 u170 170),Z2855⟩,⟨⟨(R u6 Z650 6),Z4104,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1514,Z2317,(R u64 Z3171 64)⟩,⟨Z925,(R (R Z1687 u105 105) u113 113),(R Z2567 u178 178),Z3644⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3991,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1207,(R u6 Z1924 6),Z2760⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,Z1408,(R (R Z2193 u59 59) u171 171),(R u57 Z2916 57)⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1538,Z2360,(R (R Z3261 u125 125) u128 128)⟩,⟨Z984,Z1733,(R u123 Z2625 123),Z3915⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4008,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1294 u154 154),(R u7 Z1978 7),Z2792⟩,⟨⟨Z561,Z4072,Z561,Z561⟩,Z1426,Z2231,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,Z2388,(R u64 Z3280 64)⟩,⟨Z1037,Z1774,Z2658,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3962,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1099 70),Z1841,Z2684⟩,⟨⟨Z421,Z4028,Z421,Z421⟩,(R Z1369 u89 89),(R Z2061 u112 112),Z2835⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,Z1491,Z2265,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z895,Z4156,Z895,Z895⟩,Z1627,(R u57 Z2496 57),Z3382⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z1158,Z1884,Z2700⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1390,Z2154,Z2863⟩,⟨⟨(R u70 Z667 70),Z4108,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1519,(R Z2326 u125 125),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z931,Z1701,Z2586,Z3823⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3995,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1214,(R u70 Z1940 70),Z2771⟩,⟨⟨Z510,Z4060,Z510,Z510⟩,Z1414,(R u123 Z2202 123),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z727 71),(R Z4124 u112 112),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1547,Z2365,(R u64 Z3268 64)⟩,⟨Z999,Z1743,(R u123 Z2640 123),Z3921⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1994 71),Z2797⟩,⟨⟨Z567,Z4076,Z567,Z567⟩,(R Z1454 u157 157),Z2235,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z854,(R Z4140 u112 112),Z854,Z854⟩,Z1578,Z2394,(R u64 Z3284 64)⟩,⟨Z1045,Z1780,Z2662,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3966,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1105,Z1848,Z2688⟩,⟨⟨Z442,Z4032,Z442,Z442⟩,Z1378,(R u57 Z2074 57),Z2839⟩,⟨⟨Z616,Z4096,Z616,Z616⟩,Z1499,(R Z2272 u112 112),(R u57 Z3112 57)⟩,⟨⟨Z900,Z4160,Z900,Z900⟩,(R Z1637 u128 128),Z2541,Z3417⟩⟩,⟨⟨⟨Z164,Z3982,Z164,Z164⟩,Z1191,Z1892,(R Z2750 u125 125)⟩,⟨⟨Z478,Z4048,Z478,Z478⟩,Z1394,(R (R Z2164 u105 105) u122 122),Z2904⟩,⟨⟨(R u70 Z674 70),Z4112,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1525,Z2330,(R (R Z3210 u122 122) u128 128)⟩,⟨Z950,Z1720,(R (R Z2592 u113 113) u122 122),Z3888⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4000 u112 112),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2783⟩,⟨⟨Z527,Z4064,Z527,Z527⟩,Z1418,Z2223,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,Z1563,(R Z2377 u112 112),(R u64 Z3272 64)⟩,⟨Z1003,Z1748,Z2650,Z3925⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4016,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1321 u122 122),(R u71 Z2002 71),Z2804⟩,⟨⟨Z575,Z4080,Z575,Z575⟩,Z1468,Z2240,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z863,(R Z4144 u112 112),Z863,Z863⟩,Z1583,Z2421,Z3319⟩,⟨(R Z1054 u69 69),Z1798,Z2666,Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460099 ok2460099)
