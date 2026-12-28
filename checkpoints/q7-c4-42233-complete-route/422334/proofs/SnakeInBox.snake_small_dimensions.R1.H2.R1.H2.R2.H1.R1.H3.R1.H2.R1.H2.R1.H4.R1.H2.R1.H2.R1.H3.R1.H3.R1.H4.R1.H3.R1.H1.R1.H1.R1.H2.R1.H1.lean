import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 9445602264933327044768) (lf 7986667575) (lf 141841429446674)) (node (lf 6241361941) (lf 16040845519) (lf 3277079) (lf 6241361941)) (node (lf 89464347826477860678582308) (lf 14967038111) (lf 3539297) (lf 89464347826477860678582308)) (node (lf 855785096552431766) (lf 16175145189) (lf 1474612) (lf 855785096552431766))) (node (node (lf 148439304618014) (lf 56630151028807) (lf 2105567) (lf 148439304618014)) (node (lf 14966579351) (lf 679955) (lf 3424565) (lf 14966579351)) (node (lf 15906250925) (lf 6913040483) (lf 3285391) (lf 15906250925)) (node (lf 12953526455) (lf 7584194605) (lf 117660629778496) (lf 12953526455))) (node (node (lf 98966516703378) (lf 1646665) (lf 17248952545) (lf 98966516703378)) (node (lf 11208532131) (lf 53332287348761) (lf 3408193) (lf 11208532131)) (node (lf 62125695672361) (lf 108203214782563847118798918) (lf 3375485) (lf 62125695672361)) (node (lf 4094074925) (lf 132507192058063) (lf 126458199326806) (lf 4094074925))) (node (node (lf 118209782210711) (lf 5436448837) (lf 3547567) (lf 118209782210711)) (node (lf 56627600613411) (lf 794717) (lf 3490121) (lf 56627600613411)) (node (lf 93091568025198314593337380) (lf 62129454243881) (lf 125354526933016) (lf 93091568025198314593337380)) (node (lf 106115691372703) (lf 8892402629997261095088) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 13020446866) (lf 97322144410151951708749891) (lf 17181769944) (lf 13020446866)) (node (lf 12684894365) (lf 62127843418185) (lf 3473689) (lf 12684894365)) (node (lf 101716168335525) (lf 106390194929471084095537184) (lf 3457381) (lf 101716168335525)) (node (lf 31339772813353) (lf 16175145129) (lf 126455917625396) (lf 31339772813353))) (node (node (lf 13825851550) (lf 12027664488512367419458) (lf 17248805055) (lf 13825851550)) (node (lf 35736342749209) (lf 103367511405016791359471638) (lf 3359031) (lf 35736342749209)) (node (lf 3288719399) (lf 6913024035) (lf 3457393) (lf 3288719399)) (node (lf 12416622761) (lf 7315693645) (lf 131954281152576) (lf 12416622761))) (node (node (lf 47830433718291) (lf 99135754527527676485877768) (lf 141303419248833) (lf 47830433718291)) (node (lf 55528894275619) (lf 15101272279) (lf 3522881) (lf 55528894275619)) (node (lf 132504104607919) (lf 131407277777063) (lf 3473789) (lf 132504104607919)) (node (lf 35738221977629) (lf 16040911055) (lf 131956428636256) (lf 35738221977629))) (node (node (lf 84628054252200188107210760) (lf 15906513101) (lf 3195149) (lf 84628054252200188107210760)) (node (lf 56628540203047) (lf 1826911) (lf 3408215) (lf 56628540203047)) (node (lf 103366442524820) (lf 57731139051561) (lf 100066832859176) (lf 103366442524820)) (node (lf 12819292335) (lf 958563) (lf 12819292335) (lf 12819292335)))) (node (node (node (lf 11275534473) (lf 42336097181763) (lf 140753059381432) (lf 11275534473)) (node (lf 2214846487) (lf 123709085573321) (lf 3375401) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 123710025179297) (lf 3424615) (lf 8560118009301034123400)) (node (lf 31339772715033) (lf 7449698347) (lf 1490998) (lf 31339772715033))) (node (node (lf 10134659219) (lf 118211393167559) (lf 2105473) (lf 10134659219)) (node (lf 53330676293661) (lf 119311441649815) (lf 3506487) (lf 53330676293661)) (node (lf 11879702695) (lf 107598678076773038304280644) (lf 3424627) (lf 11879702695)) (node (lf 12416524441) (lf 1957999) (lf 126457259802696) (lf 12416524441))) (node (node (lf 47832447049751) (lf 128107132035271) (lf 3219847) (lf 47832447049751)) (node (lf 55528894341157) (lf 15101272217) (lf 3342661) (lf 55528894341157)) (node (lf 1080969475564880044) (lf 127558852591782) (lf 92369177608216) (lf 1080969475564880044)) (node (lf 1564735) (lf 111225898279995991999184976) (lf 1564735) (lf 1564735))) (node (node (lf 7969822186296669536392) (lf 7449731147) (lf 3244303) (lf 7969822186296669536392)) (node (lf 127005338427555) (lf 6376054863) (lf 3359067) (lf 127005338427555)) (node (lf 93696104730989123407855654) (lf 128108608659657) (lf 117659019165736) (lf 93696104730989123407855654)) (node (lf 96718788228421268288241712) (lf 811091) (lf 96718788228421268288241712) (lf 96718788228421268288241712)))) (node (node (node (lf 1417373) (lf 125907571876035) (lf 1711438234930348092) (lf 1417373)) (node (lf 86441664369572614550798358) (lf 1080987069898670284) (lf 3522857) (lf 86441664369572614550798358)) (node (lf 352291) (lf 8302034753247350751392) (lf 3359083) (lf 352291)) (node (lf 35737953443865) (lf 1941613) (lf 126456051843126) (lf 35737953443865))) (node (node (lf 29139004497941) (lf 127008023044291) (lf 70926084087873) (lf 29139004497941)) (node (lf 864779649745649816) (lf 118761685827734) (lf 3440955) (lf 864779649745649816)) (node (lf 16040583343) (lf 129757943210148) (lf 3252619) (lf 16040583343)) (node (lf 1414164371881738266) (lf 62129856897071) (lf 1867876) (lf 1414164371881738266))) (node (node (lf 118209782161559) (lf 8560262142083443769480) (lf 3416479) (lf 118209782161559)) (node (lf 810742502202319010) (lf 1558297154291384394) (lf 3375433) (lf 810742502202319010)) (node (lf 450611) (lf 62129454243941) (lf 109961363914776) (lf 450611)) (node (lf 35738356211743) (lf 132507192074449) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 253979) (lf 16040730831) (lf 3490067) (lf 253979)) (node (lf 1035923583082487970) (lf 123710025162911) (lf 3440993) (lf 1035923583082487970)) (node (lf 105015642742935) (lf 132506789404841) (lf 131952670539816) (lf 105015642742935)) (node (lf 106115691389089) (lf 958517) (lf 106115691389089) (lf 106115691389089))))) (node (node (node (node (lf 1335443) (lf 9445602263833815416992) (lf 17248887001) (lf 1335443)) (node (lf 10537361557) (lf 1712209) (lf 3375385) (lf 10537361557)) (node (lf 89464347826474012186542088) (lf 1008928926440472734) (lf 3375461) (lf 89464347826474012186542088)) (node (lf 104465886920854) (lf 15638241481) (lf 117659824472116) (lf 104465886920854))) (node (node (lf 1433759) (lf 56630687899719) (lf 2105535) (lf 1433759)) (node (lf 14966841503) (lf 1761367) (lf 3473717) (lf 14966841503)) (node (lf 12684992677) (lf 827491) (lf 3375473) (lf 12684992677)) (node (lf 12416639145) (lf 893029) (lf 123158187999296) (lf 12416639145))) (node (node (lf 1237015) (lf 40136939708425) (lf 17248952545) (lf 1237015)) (node (lf 1351717) (lf 48934106505241) (lf 3440961) (lf 1351717)) (node (lf 62126769446957) (lf 108203214782563847118798886) (lf 3391869) (lf 62126769446957)) (node (lf 4094074909) (lf 132507192058031) (lf 131955757547606) (lf 4094074909))) (node (node (lf 819742003801809042) (lf 100344827939109294114947140) (lf 3383707) (lf 819742003801809042)) (node (lf 56628003282983) (lf 6510321693) (lf 3457357) (lf 56628003282983)) (node (lf 93091568025198314593337364) (lf 57731273269289) (lf 126454038577176) (lf 93091568025198314593337364)) (node (lf 12953575607) (lf 9445818464106941382832) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 40134926082057) (lf 13356277955) (lf 17181769912) (lf 40134926082057)) (node (lf 14832378013) (lf 62128917192781) (lf 3490073) (lf 14832378013)) (node (lf 128104447402149) (lf 106390194929471083827036192) (lf 3539301) (lf 128104447402149)) (node (lf 31339772813337) (lf 15638012073) (lf 131953475846196) (lf 31339772813337))) (node (node (lf 1543675923) (lf 12027736546106405347394) (lf 1958111) (lf 1543675923)) (node (lf 53328528793625) (lf 103367511432038939215052822) (lf 3408183) (lf 53328528793625)) (node (lf 4228259887) (lf 811075) (lf 3482023) (lf 4228259887)) (node (lf 12416622745) (lf 132507057823949) (lf 1638472) (lf 12416622745))) (node (node (lf 30238650343447) (lf 99135754527527676485861384) (lf 3162371) (lf 30238650343447)) (node (lf 29140078370853) (lf 14564384969) (lf 3547567) (lf 29140078370853)) (node (lf 132504104607913) (lf 131407143297191) (lf 3506557) (lf 132504104607913)) (node (lf 4362575925) (lf 16040911023) (lf 126459138850916) (lf 4362575925))) (node (node (lf 84628054252200188107194376) (lf 15906480325) (lf 3244301) (lf 84628054252200188107194376)) (node (lf 100617059377319) (lf 6510338135) (lf 3424599) (lf 100617059377319)) (node (lf 101167217803412) (lf 62129453998121) (lf 105564391079976) (lf 101167217803412)) (node (lf 12819292319) (lf 958547) (lf 12819292319) (lf 12819292319)))) (node (node (node (lf 13423018121) (lf 55530236715075) (lf 140753059381432) (lf 13423018121)) (node (lf 4228128799) (lf 132506252353743) (lf 3408169) (lf 4228128799)) (node (lf 8560118009301034107016) (lf 141302345490641) (lf 3457383) (lf 8560118009301034107016)) (node (lf 35737953542185) (lf 1630363545496207434) (lf 117659958689846) (lf 35737953542185))) (node (node (lf 10403094675) (lf 127007486189767) (lf 8657969249) (lf 10403094675)) (node (lf 53330676293657) (lf 122609976533143) (lf 3522871) (lf 53330676293657)) (node (lf 16040468655) (lf 107598678076773038304280612) (lf 3473779) (lf 16040468655)) (node (lf 7084382990303170461848) (lf 7584211047) (lf 131954818023496) (lf 7084382990303170461848))) (node (node (lf 10256632915856673923090) (lf 119311039013061) (lf 3227907) (lf 10256632915856673923090)) (node (lf 125906229436579) (lf 14564270233) (lf 3211591) (lf 125906229436579)) (node (lf 3691421747) (lf 1071984270166769830) (lf 98966247473176) (lf 3691421747)) (node (lf 4362592311) (lf 111225898279995991999184944) (lf 4362592311) (lf 4362592311))) (node (node (lf 7969822190145161576584) (lf 7449862223) (lf 3260687) (lf 7969822190145161576584)) (node (lf 127005875298467) (lf 6376054815) (lf 3391835) (lf 127005875298467)) (node (lf 93696104730989123407855638) (lf 128108608659625) (lf 123156577386536) (lf 93696104730989123407855638)) (node (lf 96718788228421268288241696) (lf 811059) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 1679517) (lf 112163609419970) (lf 1711438234393477180) (lf 1679517)) (node (lf 10805829783) (lf 712787) (lf 3178801) (lf 10805829783)) (node (lf 3288703013) (lf 9445746397716005191840) (lf 3391851) (lf 3288703013)) (node (lf 106115288719541) (lf 7584194661) (lf 131953610063926) (lf 106115288719541))) (node (node (lf 1243008891927830546) (lf 127008023109831) (lf 2105585) (lf 1243008891927830546)) (node (lf 1008894837821505688) (lf 122060220711062) (lf 3522875) (lf 1008894837821505688)) (node (lf 35737416622121) (lf 127558718357668) (lf 3449251) (lf 35737416622121)) (node (lf 4362575925) (lf 7449927759) (lf 1884262) (lf 4362575925))) (node (node (lf 100615985488019) (lf 630859) (lf 3449251) (lf 100615985488019)) (node (lf 1026915284316102818) (lf 1558297154291384346) (lf 3408201) (lf 1026915284316102818)) (node (lf 3691405347) (lf 57731273498697) (lf 1245208) (lf 3691405347)) (node (lf 4228309039) (lf 132507192074417) (lf 4228309039) (lf 4228309039))) (node (node (lf 221203) (lf 16040714443) (lf 3195157) (lf 221203)) (node (lf 1035927981531652258) (lf 15101321423) (lf 3473761) (lf 1035927981531652258)) (node (lf 104465954168998) (lf 15638257865) (lf 100067638165556) (lf 104465954168998)) (node (lf 141300197744825) (lf 7852564533) (lf 141300197744825) (lf 141300197744825))))) (node (node (node (node (lf 1597587) (lf 4765294659) (lf 17248755897) (lf 1597587)) (node (lf 12684861595) (lf 53331750412361) (lf 3408153) (lf 12684861595)) (node (lf 89464347826477860678582280) (lf 1843297) (lf 3391845) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 15638241449) (lf 123157382692916) (lf 1515577))) (node (node (lf 1695903) (lf 56630687883331) (lf 17248936159) (lf 1695903)) (node (lf 8191210140627843104918) (lf 103367511432038939215151174) (lf 3506485) (lf 8191210140627843104918)) (node (lf 15906218149) (lf 843875) (lf 3408241) (lf 15906218149)) (node (lf 12416639129) (lf 7584194661) (lf 125357211287616) (lf 12416639129))) (node (node (lf 17044108140563) (lf 44535120453641) (lf 17248952513) (lf 17044108140563)) (node (lf 29139809902627) (lf 53332287234073) (lf 3473729) (lf 29139809902627)) (node (lf 62126769446953) (lf 108203214755541699262988326) (lf 3416479) (lf 62126769446953)) (node (lf 499765) (lf 16175194319) (lf 125359358771296) (lf 499765))) (node (node (lf 963857191877664914) (lf 14027432133) (lf 3227913) (lf 963857191877664914)) (node (lf 56628540153895) (lf 761933) (lf 3342673) (lf 56628540153895)) (node (lf 93091568007182266614972436) (lf 62129454227529) (lf 131951596797976) (lf 93091568007182266614972436)) (node (lf 12953575599) (lf 9445818463007429755056) (lf 12953575599) (lf 12953575599)))) (node (node (node (lf 145138219417609) (lf 111063963566275) (lf 17181638840) (lf 145138219417609)) (node (lf 12684861589) (lf 62128917192777) (lf 3408159) (lf 12684861589)) (node (lf 101716705222823) (lf 106390194929469984315408416) (lf 3359079) (lf 101716705222823)) (node (lf 35737953558569) (lf 8855486620552901755048) (lf 105565330604086) (lf 35737953558569))) (node (node (lf 3422724115) (lf 12027736550504854511682) (lf 1958079) (lf 3422724115)) (node (lf 53330676293663) (lf 122610110881991) (lf 3424567) (lf 53330676293663)) (node (lf 4228243495) (lf 811043) (lf 3359091) (lf 4228243495)) (node (lf 12953526441) (lf 132507057823917) (lf 117661166649416) (lf 12953526441))) (node (node (lf 47830836387863) (lf 119310502125765) (lf 3187075) (lf 47830836387863)) (node (lf 55528357437477) (lf 14564384921) (lf 3457347) (lf 55528357437477)) (node (lf 864788446912544936) (lf 130857454854342) (lf 3539325) (lf 864788446912544936)) (node (lf 106115557138605) (lf 1080995317645164718) (lf 131956697071716) (lf 106115557138605))) (node (node (lf 101715631349911) (lf 15906611405) (lf 3162383) (lf 101715631349911)) (node (lf 127005338443943) (lf 6510338127) (lf 3473751) (lf 127005338443943)) (node (lf 1499191) (lf 132506789404901) (lf 109962437656616) (lf 1499191)) (node (lf 864796144030826654) (lf 958515) (lf 864796144030826654) (lf 864796144030826654)))) (node (node (node (lf 13423149193) (lf 55530505183301) (lf 1711438234930479196) (lf 13423149193)) (node (lf 4228112407) (lf 1008921229322191048) (lf 3424553) (lf 4228112407)) (node (lf 368683) (lf 123709622460577) (lf 3506535) (lf 368683)) (node (lf 35737953542169) (lf 1630363545496207402) (lf 123157516910646) (lf 35737953542169))) (node (node (lf 84672462880915) (lf 127008023060679) (lf 8657969217) (lf 84672462880915)) (node (lf 123705863954585) (lf 122060287959238) (lf 3359035) (lf 123705863954585)) (node (lf 12819226791) (lf 107598678058756990325784612) (lf 3506547) (lf 12819226791)) (node (lf 4093992987) (lf 7584211023) (lf 1753174) (lf 4093992987))) (node (node (lf 10256777031044749778962) (lf 119310502109321) (lf 3326211) (lf 10256777031044749778962)) (node (lf 125906229469349) (lf 1008925627905540248) (lf 3227975) (lf 125906229469349)) (node (lf 434227) (lf 130857387475110) (lf 100065759117336) (lf 434227)) (node (lf 4362592303) (lf 111225898279995991730552880) (lf 4362592303) (lf 4362592303))) (node (node (lf 237595) (lf 14027448519) (lf 3326223) (lf 237595)) (node (lf 127005875364007) (lf 123710025162959) (lf 3375457) (lf 127005875364007)) (node (lf 93696104703966975552176150) (lf 16175145191) (lf 125355600674856) (lf 93696104703966975552176150)) (node (lf 96718788228421268019740704) (lf 13651122103079349665842) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 1679533) (lf 1630279) (lf 1711431637323710524) (lf 1679533)) (node (lf 12819112095) (lf 5839151171) (lf 3375413) (lf 12819112095)) (node (lf 11879686309) (lf 9445746397716005126304) (lf 3441003) (lf 11879686309)) (node (lf 101717107974297) (lf 925805) (lf 109964048269376) (lf 101717107974297))) (node (node (lf 99516339626131) (lf 963883583378350274) (lf 2105569) (lf 99516339626131)) (node (lf 1008911880453079196) (lf 1777753) (lf 3350935) (lf 1008911880453079196)) (node (lf 62125695688745) (lf 129757741613220) (lf 3187075) (lf 62125695688745)) (node (lf 4362575917) (lf 7449927727) (lf 1966192) (lf 4362575917))) (node (node (lf 118208171532435) (lf 647243) (lf 3482023) (lf 118208171532435)) (node (lf 1026919682631049378) (lf 1558296054108602394) (lf 3424585) (lf 1026919682631049378)) (node (lf 3691405331) (lf 57731273498665) (lf 117657945423896) (lf 3691405331)) (node (lf 4228309023) (lf 9445818464107210014928) (lf 4228309023) (lf 4228309023))) (node (node (lf 87421711769747) (lf 14966972615) (lf 3211543) (lf 87421711769747)) (node (lf 1384489) (lf 15101321375) (lf 3490145) (lf 1384489)) (node (lf 104465954168982) (lf 15638257833) (lf 105565196386356) (lf 104465954168982)) (node (lf 9445602264933595545776) (lf 7986798679) (lf 9445602264933595545776) (lf 9445602264933595545776))))) (node (node (node (node (lf 1597603) (lf 5033746499) (lf 15638143161) (lf 1597603)) (node (lf 10805813397) (lf 62128917192783) (lf 3424537) (lf 10805813397)) (node (lf 89464347826477860678565896) (lf 106390194929471084095537232) (lf 3424613) (lf 89464347826477860678565896)) (node (lf 35737953558581) (lf 16175145161) (lf 125356405981236) (lf 35737953558581))) (node (node (lf 1695919) (lf 56630687948871) (lf 17248936127) (lf 1695919)) (node (lf 1318945) (lf 103367511432038939215151126) (lf 3522869) (lf 1318945)) (node (lf 15906349229) (lf 6913024067) (lf 3441009) (lf 15906349229)) (node (lf 12953526453) (lf 62129722662957) (lf 126456722931776) (lf 12953526453))) (node (node (lf 30238247673875) (lf 99135754527523827993837576) (lf 17248821441) (lf 30238247673875)) (node (lf 55528088969251) (lf 123709622509769) (lf 3506497) (lf 55528088969251)) (node (lf 11216124835161333678124) (lf 131407277777095) (lf 3441021) (lf 11216124835161333678124)) (node (lf 499741) (lf 16175194287) (lf 126458870415456) (lf 499741))) (node (node (lf 84628054252196339615170568) (lf 14832771277) (lf 3178765) (lf 84628054252196339615170568)) (node (lf 56628540137507) (lf 761885) (lf 3359063) (lf 56628540137507)) (node (lf 103366442524836) (lf 62129454227497) (lf 98967321215016) (lf 103366442524836)) (node (lf 12953575583) (lf 974965) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 110512261243017) (lf 1613893) (lf 15571026104) (lf 110512261243017)) (node (lf 2214846491) (lf 12396716473473078771788) (lf 3440927) (lf 2214846491)) (node (lf 8560118005452542083208) (lf 123710025179345) (lf 3408231) (lf 8560118005452542083208)) (node (lf 35737953558553) (lf 7449894987) (lf 109963377180726) (lf 35737953558553))) (node (node (lf 82814444134824463330082835) (lf 127007083520195) (lf 140753462083774) (lf 82814444134824463330082835)) (node (lf 53328528777241) (lf 122610110881943) (lf 3473719) (lf 53328528777241)) (node (lf 7449468967) (lf 1876069) (lf 3391859) (lf 7449468967)) (node (lf 12953526425) (lf 131957301805228) (lf 125357748158536) (lf 12953526425))) (node (node (lf 47832447000599) (lf 119311039013063) (lf 3195139) (lf 47832447000599)) (node (lf 55528894308389) (lf 15101272265) (lf 3178821) (lf 55528894308389)) (node (lf 1080961229026328744) (lf 130857454854310) (lf 3383707) (lf 1080961229026328744)) (node (lf 105565801250972) (lf 1974385) (lf 131956831289446) (lf 105565801250972))) (node (node (lf 119307280507017) (lf 5302214727) (lf 3211535) (lf 119307280507017)) (node (lf 127005875314855) (lf 6510338079) (lf 3490135) (lf 127005875314855)) (node (lf 93694038668630720082395158) (lf 15638257893) (lf 1376296) (lf 93694038668630720082395158)) (node (lf 1581121) (lf 974931) (lf 1581121) (lf 1581121)))) (node (node (node (lf 147339658756124) (lf 1459221259950268482) (lf 1711438234930479164) (lf 147339658756124)) (node (lf 6375596055) (lf 1080978823360118984) (lf 3457321) (lf 6375596055)) (node (lf 385067) (lf 9445746397716005191888) (lf 3539303) (lf 385067)) (node (lf 31339638497305) (lf 1630362445313294378) (lf 125356540198966) (lf 31339638497305))) (node (node (lf 29138736029715) (lf 118211393151171) (lf 8657838145) (lf 29138736029715)) (node (lf 123708011454623) (lf 122060287959190) (lf 3391803) (lf 123708011454623)) (node (lf 16040452263) (lf 129757943210180) (lf 3539315) (lf 16040452263)) (node (lf 1414164371881738282) (lf 7584210991) (lf 1835104) (lf 1414164371881738282))) (node (node (lf 10256777044239291965458) (lf 8560262138234951729288) (lf 3350935) (lf 10256777044239291965458)) (node (lf 125906229502117) (lf 6241804363) (lf 3342663) (lf 125906229502117)) (node (lf 3557187603) (lf 1908841) (lf 105563317338136) (lf 3557187603)) (node (lf 4362592287) (lf 111225898279994892218925104) (lf 4362592287) (lf 4362592287))) (node (node (lf 2080595987) (lf 14966989007) (lf 3358995) (lf 2080595987)) (node (lf 819750800968704162) (lf 15101321431) (lf 3408225) (lf 819750800968704162)) (node (lf 105015777091751) (lf 132506789404873) (lf 126455112319016) (lf 105015777091751)) (node (lf 96718788228420168508112928) (lf 958565) (lf 96718788228420168508112928) (lf 96718788228420168508112928)))) (node (node (node (lf 13691617436) (lf 56629748359235) (lf 14020102020550485573692) (lf 13691617436)) (node (lf 12819095703) (lf 680003) (lf 3391797) (lf 12819095703)) (node (lf 12685025453) (lf 9445746397715736690848) (lf 3506539) (lf 12685025453)) (node (lf 12416639157) (lf 7584194637) (lf 1572928) (lf 12416639157))) (node (node (lf 85772108734610) (lf 1035941177416278210) (lf 2105537) (lf 85772108734610)) (node (lf 1008911880453062808) (lf 53332287348809) (lf 3375425) (lf 1008911880453062808)) (node (lf 62126769446959) (lf 1892455) (lf 3219847) (lf 62126769446959)) (node (lf 532541) (lf 16175194343) (lf 125358687682646) (lf 532541))) (node (node (lf 118209782145171) (lf 614467) (lf 3514795) (lf 118209782145171)) (node (lf 1368103) (lf 1810525) (lf 3457353) (lf 1368103)) (node (lf 1482805) (lf 62129454243913) (lf 123155503644696) (lf 1482805)) (node (lf 106115691372719) (lf 9445818464107210014896) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 4093911069) (lf 16040714439) (lf 3227927) (lf 4093911069)) (node (lf 26940786663461) (lf 14967038159) (lf 3514795) (lf 26940786663461)) (node (lf 101167352037526) (lf 128108608430249) (lf 109963242962996) (lf 101167352037526)) (node (lf 9445602264933595545760) (lf 7986798647) (lf 9445602264933595545760) (lf 9445602264933595545760))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b3602c817c83ef05140fb46cb8b3a06842c746c981ee001c06085ec8d8f16dc15f85aa8d8b05140c981f0882706bc20946c384fe08f2360c36f069904f609e83d48d7f0dd420546bd881a06840d285568d77069420645dd80f6119a268c37b081112a60a284a880030004268454f835e1032138c2710ba511fe23f847084df06840be422b84de08ac00084d68a8b16dc17585b489ff06ec27f453f82b205c213bc27704fa0962145c1d3037e07c2143c28b050e11a229dc3b3072514e61ce83a30b9914de0508064831b06342b4818f0aa106360cc818d0aa914d62cb852f0af514ce02f817c8a6307141d2852f0c42105a297c0cf0bf114b60b581690246036a295c37b081d13fe0aa8193019e0582279c1d3031a07c2278c383081d12a61ff84a883ef02cc0cc81f6895305640e9818d01ca05c425481f088e70d7423944bd886a1772000c4bd0001114e29c845288ff14e423f44658a72119223dc53f08f5123629d848c89df151429744e38a8a13ca25bc545096d11e62a7847888ab153c22a44cb8a9e13c225dc4cb097500be27f802e899b13fc27742638a56098a104c52b04110fd629b83f4891f14d41fa448d8a620fd223cc52d07e911de29983f484c7138c1314209899a082204cc48d013111ae2478098805f11e4017445588ee00ba00bc46b002d000622a800088a7114c000445b874a116a239c3fb08e5089e1fe82268bbb0fdc2ee468b88661a2a347c4010d1d13d61fc84f48cbf0d7432f45f987f217e235cc3830cb51ade059819503e51ad61ef827907c9146e0d68666894314ec250446d8a8a146a010c46d0041085e124824b040a085a359c08102c51ac61ce8416862b0c541f245298a5214ac27d46af82a61004027818b02ea12c415546ad85921032355c2cd08191aa61c2840e889f113c00046a785a61042352c2e108291a8e027855a8d430b4c207469f86a2037c0ba469d8712102a333c38508151436333850c83fb08040fe808901751a6e1c5865a8d330e2c20846978716103a34ac3d3082e0eb62a1852487570eb41d5469381de05ea348c0f303051a3e02782c305511a3621d84088d170a341d9835f073a0f42344c16b02ce023401f426984d20a52343c18d0d0b05640e981708cab0e24264452f8a5e0fd22f3c3250bcd191618082ff005114f60f4802888e7033c239865e8a431004240c6450caa1942236c53d08d911ce301816080a7008402984730a421202341c15502c119de1fe86768d030e8c20a467f828a0f5a22dc3f708660d9420a845b0665141e29d8506890f14ec243467d887e103233dc4450c2d19e6222850489bb14ec26e44b3899612ca33bc2a5068213b628984ec8ceb19bc2624657857e195a339c36f069d19c60e583f9083119be29585288cdb0e6c191833288e311c401044fd89fe13f2335c39d082919a61cc833889eb071420c44e789ce13d2333c54f0a4519962a184f68cc70694039466187660c941a0465f87f6033c2f9465d859a18aa26ac4d50041196e165840e8cb303941a14657851a0c1a22cc0e507ea0d0c22c852e895b14ec25645118a761442258c4ef09fe12c232ac4e90a8a14ba328c4010ca1194e0a281048ca3013c153464f828a0f4a326c433082913260d4840a88c31184264464b851a10cc1eb445b88b6141a324c19f02cd191e14683d0866310e414683d6842b0854198464582b20fd2227c53f089d11a623480208c87013c0ba464182a605ca226c0ad03b207d201cc03902c5112e226844a8c7f088c152463d8c060cca31dc26904ca0cda317c23b0c5d18e60038239069a18d61a883c301ed15d631a85750ada0d9c2d7457586d60d942ba463787860f8a31ac5cd0b660da42bc463384660d32318c3bf06990dde1bb834e89bf14ac26f462f87820d32316c2eb061118ae0d5840c8c5306ac205462781be05fa275c53b09d5139e2a784e68c4b0514083447584460d0222bc02108ae11d226cc50d0a9e13621d5c3ab003d12662308498892b14ec24a462383c6066a310c45b0941187e19083408c3b03bc1a7461b846a0d3230cc1350051185e1ba84088bbf067c2064505834e103224fc545093d12fe2a285048923177c248448b89fe122a254c4a90a9e12fa302c38b0c0918560cf817c892f06fc20c445d88ba125a309c3f5093a153c296461186fa06b420545438a8a150a307c2c9088e1022306c1a70815182e165840888b31164287419b833605f2304c2f7056d129e23084a68c0f06b40a581108c0b06a420746038a12128a300c2e1083112d60d0840a88c7118c25a44e18342103222fc36f081109ce22f84e0844f089c1528273068117fe0d3844508151356238853909a90bc61fe829b05e2089c15245fd833e05fa2fdc443081117e60aa81c502c117de24e85f58a9e14322f9c321066517c621e82d1081917be19d833904d60eb400f45ed86760ce4135821a827309fc09c45eb86460e6c1ca45198a9e146209cc139005117a61d985c68bcf05c41a185e5895e144e295851281cf039c07485d58baa0002284c45d0a11178e027817288df03940b8446988de114600b845108d117861d983428897112c00044678002005c225853d08cd177e2a784a88bbb0e942edc1cb082d176611a82b48baf0ff41a045d58042113c29f846e8ba711bc010445b88b6151a2e8c0590571) (ReplayFast.packedGroup 6 0x1f462d0859d0b4e1dc42d447cf82aa06ec0dc47cd804e07b23e5c20b04791f262c584350af91c9e1be87268f8f03942f047c58b7a10d42cf41cf803600740e746958b1a15a40df814507660e7434a46af8b9e15e42d9859b0aca1abc2e142ab809e0aaa3e1c2ad04791d6e1fb875a80e71dc4038c50d0d1501060388073010e01023e0c32506851efe19285ba8f7b173c11185b28f770c8c19285ca8f730fdc2dc47b78b6a156c16085b68f6b1ed420083ff0b811ed62c983fd0b3118c61ba86308f67033c0c981028f63076c0ee85d28f5f02ac184809700d1038e07183bd06851dde19287768f5b017415d47ab86e60d3a2eec0750bb91ace09686b28f53071420b84bb03711e9e0f580288f4b1914075818084670f241194379877e0de23d1c23900111e8602f82ba8dc7078437143e187c60f74090814c87570eac1f0474d828a1d3207ac0f5067a0aea02bc02b00ad1e7e0df86ed0982150c30041518222043c08e815081b71a2401f801901b51e7613a823c8f370f241e580288f3304c40a747978c5218ac169838c8daf10dc36b47958dfe180c297479383d203d40bd461389fe0fec19086128d870d3c361835086e30dc4319446984b611a23c8c3f707f2161a119c23306a51e3e14d82eb0c7d1d6e191875a84d7048c06e412781aa1c3419d826b024d099e18d831f04ce0a5a3c6c3ff0cc217940b9478b825a1d7a3bac17f06a21dd41a743d1875a0f42142c221050a09223c4c13701ed1826164860888fb0afc31f447b88f611f23a1c0e506c60d12276c1ad088a1d0a155c22305860ff43b884ed05551e1e14b83168f0b0b2415a478381ea0d3a3c0c1590af51c5638a84148a6b14d42b4477f8afa15ec2a9818f03a61bb23bdc3210ef51df62c583b30b111dee1a0835d06b215e23bcc2e10b6d1dde37386608eeb027c09c453d83d614f23b9c13700511d9e03082b68c9b0b84326445986c21162372c36f0dc91bfe1fd86fe88b30ffc22c474f874a1d3a399c4350e650fce1fd83f28ddb10dc37646e586161b92298c3fb0a611d4e21a87668e7f0c8c3a9422b83261cfa066c3f90199081e103822a8d030fdc340477186be175a27fc3fb09fd18ce31980288edf0694278476d8006034c3444627890e125403486270205041e0058199020d1dae344875d00061cda3b4c3810bfd1d9e0df84f2882f0fe40e284168e4b1c9428b476586de103a248c00301821a221bbc3bf06ed050e0ba8491020504fe09f81428ec70dbc205476180861852312c36b00160664312475f837e105a3aec16b00621a223adc3a306651d6609681f288e7062423945e389de12ac2f1463d86d2033c31e84fe8eaf0e243aac1a308151d4e1cd83928e6f05fc39b817c824f05ac0b3808d024d1d460b5816706720cec046826b024f049c00f474f87ee1d3621a86948e970fdc219853087530fa41cf825b072508561fb83a904291d2621f861088cf0d3c1a6822f01e600220b8c329080205c40b980e5009e158a194c5c107fe0ca20a1c14308d1047e08f8150883f19bc19840cd8396107a063c0cd018e119a3a0c3870e811d1e16784d08e8b068c3a1c38908211bce37985f88e830b3c204473f83760554239473d8262080239dc09b0401189e02186268e730a6c17582a68e6f04d407c4735826e03e2399c3f9028a072c34a412d8a861302094c12d025207c2398c4b105511cbe22186168e5b051414683d486f30de41a746718982150c33840518802054c0c381d900a205ca395c37d081d1ca6067845a8d5f039411186ae8e4f03dc1aa4725896605d2391c1af0be11c86111868e8bb30d9c2ec445987660c9422c40ad83ae02b20fac2eb0cad01fe0fa807f03e11c4e17587128e3f0b2438ec4470a091c6e08781130262054238cc1b1081904060a2810089e7051427945d784460c942eb47178802178a38ac4790a811c4e21c86568c7f0ff431f45d78766175a2edc3f90bb51c46276834489b31364124470f89660fd2254c1bf09511c3606a83388cdb0fdc0e58193019e0fca2ecc3fb0646176433643f38a0e128419983f302c11c2e0cf817a8e1314341e94707887e1aaa0abc03702ae058a374c4450dd1178619285e08e0b030c2fc4669818619a2381c44709c11c062a084cb05b112ee25d854c8dff0d9c33646fd830a1032336c0cf0cd91bee16485b485eb0be417a80288bb3142423b43d7864a13ba163c2c70bb1092e162824a828305041eb46f9833202cc0fa432981ca14fa070c32901c20d0a37bc6650619083e061820e810302c4040830889e30b4c27846f58a8612aa379c62109e91bc631081628ddf0b8427a8665060d1b5e17084f489a70dec30d422989a608a2295c2d30a55198e02c82cd0cc51b1616585d88d6706ec362428985120e7c1e8424b8016092436b824a838705540e1430b86e2186a0e1c1c30d650a1e143830a807305540e180388ddb06fc05981f2866b0c841ae83348dd7152c27e83088dd30e0425a46838d06070406284668dcf144c23b46e58d8208e42f646e383be00a2370c4790a060cca19ec23b0051083e107833c8dbf0b2c26846dd8ac216fc355c1af0d5507060e080cb0d0502b60dd80ad03e51b6e005824a8db30a3416283068daf081411646d580b20ada369c29f09dd175607180e10ba91b4619d8337024a0362367c63b0529)) (q (ReplayFast.packedGroup 6 0x1a8c41c84010e61143626682a8875f12dc3e7436d8a1a1962136c36d06990896320859080ff01fc2e941bd866e0ebc13640e7844a039a03fc07f037904f61db813c851f03bc3d5428985120a3a0dec13f08a206f40f8484f86de20fa1bfc19f0f2507ce1bf81f2909b17142c286ff0ae5212e3fe85bc8baf16d42de85ab0bae16ea119c0ef04651756288878e848b087412285d48cd319a42fc4603838a1622279c59d0b1e13cc2b644ff8b0a162c198857e86a713fc30186fe83e703b41a940b1816207ca3bfc43b0d7d054607781508ef7064c2a8477587fe1dea0fec1cb03f91cb63c085470a9a128423087750efd1436286872c9093169c2ab85a10b3a15ac392858c8eeb072c0b0426f83c609ba392c22307fa03940c8804f0e4a1d0a10dc23d107d03662f686d101b2007410d469381de068c3ba869281b7036c2964847835614aa05ec087017921160998131069d0c4e18783130811210e11d87848c87190c2da4139907e186409c834e9083068c349483f86a21dcc1a6483d869e09fc1a845f1835617c238cc275063d193e1b0864e8bef047c089411188860e2408885f70025049609280dc8de3001c368441585a21c641c68408875f0cec092833683fb054c0c386f083bf152420a41498292077c0fe426d84da0eba34ec1ad088a1a720bfc059034a05fc3664831871220aa14cc2590b6d09961d185b884b316ac162855a84af096412b8265053120be0d58836905706c441b418f8b3e156c0c785908c83167c32085808d2f068c34b48279062173c2bb836b0b61202e345859c8e7b068c33345d58baa0aea381c82b0b1519060c3864082ff18640bf46f18de2106237bc409035e0b522f7c4b3101513c60d784f08a6310ec32a40738b7601cc2de40198032035c2f743d5870a14c2147c28d027e0f52112c3fd044a0a3a066c6f701991b8e169838b105d1a861c386a088230b3c1c184108623069c22387030dc605ec188873d0051204e06a875101f7044c087813101f51bae28787428d33194425881ce89db02cc3754413835a1a621f1c389082504460d6811109d90f7e1f1826984d20f7a3aac38b0ea917ce2cf84370b6d0e9e1d380d10be5050e1fe81428977057c25d480f8006209a3f7c4350fdd1f0e1ad87c28f1f0d843c7444987961e0a0a1c35b02850446224811088eb0ff423a47ff886a204a3cfc4370f3d1fe63da87fe8977055425d47c787fe203a31ec3fb0c791f0e1fe87f88cb30ffc32c478f87fe1f1a071c32501c51d0e1ff87428d0f0ffc34343b9857e1e3a1aec1ef06b909f613e87c282530ee4094834281d30ef407487c0907712b441c47e98fd2166241cc5b50b3e156c0e78590906f0b34207483587ca1ad414a46a38d4616d2419c3ff02e520c6418836306be15e2418c5b306c215b23a8c0d30ea11bb621f840a865317042e1857106c20ca22fbc2d1082514c606a81a90ea1104e0d8841086bb05a40c78552862b034c2f6427b8aae074c2aa426b888e0b442094203833e102a0e7c159031e09ea088c14b0222044c060826b01ba080c092831482d3061c0c585568107173c2c5859b0af20c841ff852f06ba17dc32c403f8b7216042de85310add00ce2cf87df0dda164200fc03302d205ac0e7801e806700cc041803e905f06c4207482d86ba1d6a376c18f0dd920ae1cd8586905311843f3482780be1cda35dc2d30d7517961fd858086531ed43ff85e5065120860c481970aa91b9e1ce882088eb1b9c23a4825834e19f20f0c02303c2208e07c870a80e716ac2db80730b69136626c83408ebf10d43af43d187a21052410c56f0936167a40fc5b7086616f240ec2d10d75206e266848e828715bc2c887fb0b021fcc0a1855a903305642c848178ed6030c3ad4063847e027c002c00500c520561118776902706fc32783ad0835148e28c85228f9b173c2d4859b0d0e15e2091c5c10766170a042c0250f99007e0918085003d09ee0e98716841b09fc13d820c879b009401183cc9023127c341453b864a14ea407c6870bca1d0a406c7fb0a7e1642405c5bb0ff6190a239c159038a11ca404c3b1085d201e27f856e8113009401383c503da10ba043c087011205a2402c15508f1200e001803e8e9b033c3ad45d5808601a2272c04302fd126e0df874c851f0c9c1a0424788ae13941234261806e1752123c24704920984147420d841a00220a3c0210936051a400c09b04cd1ffe2b885c10b2603943e047fd8b6e0a342d547fb8ade03942c847f9864211d2336c66d0a8d1fde2db87e70b791fd62e284330b99190e2c886430ab51fce2c087f1819e15ba0a1c1890016013c0a147ef83961ac2357c5b30b86162c2b282c30d5d1fb62d381d30b311d3e0a2874e8d8f1b1c2da468781ca1a1a3f5c415073a125c2d443d3873a0f4a3f4c5c10ca2158a3dec5b30aca166c3de868e8fcf156c2b781f70b3d1f962c985a103a60ca23f1c58f0c7e166223ec5bb0b6a16dc23e85aa8fc316a40e9859a8fbf16440e9859e8f0305543c0477f8efe16123eec39d0b351cce1d9873289771f5c25d84f483f707e40fd831e8fb716f42db84390b3d1f660ac8458897712ec0db47d7838a06fc2be4035806a0022384c145086a0ecc1ce87088fab0fe42c047a982aa1ea2194c593065215c23e9c03d00690aae2da85910b5616ec2ad82ab0b79) (q (ReplayFast.packedGroup 6 0x84007859f000220bc42385b50b561de41ce87130cca01f2010c00106de1ee2007c001087e1ee41b7860d0fa900062dd800f013204ac2db800100420b2c169807308ce0e0c3dc4021887e209420483830f21000604c843f0b76003c04a85bd041e026409585b70ffa00042d5856f06c20f9c205840d071a0af419780470cc2178407180e10bae088410f80df0ff61aac043855b0b02002c0cb8021099e0114272819700d2019c0558260808b1214244846d09be0ea410b402187da0fac010844b0156011401b807700d211542414047812a16ec2de8099025616dc03885aa800316ac2b7836107da0fa41f38185035e069c0d0855b04b217942c085910ff6002c26c878f043e143c28a851708da09cc24c84b30752040c0ba8217018a011c000412b888e16ec007856f012a16f41b083ed07d60fa41f387230ab61f543dc81a70e3a1c7c20882bd025616d42d585150e4a088c26685910552078c3b04099812a16f4007856f0b76167c04c85910f1e145c25986868133003c2b780950b7a167c2dd8361041e02643bc839d0ffd026604a85bd086a10f42dd800f0ade02542de836104aa026429385110256177c3ea4255812a09161ce85bc82570b3c16485d6812b10ec04a840907021ee204ac2c10c660b242db82cd0ab6003c2b785bb04aa16ac15e83e90b22064404a87430faa1ee43bc87690b3e17cc059812b098e00ca095c48b09fa0c2418682e904890256007856f0c660b342ad8591032216ec3fd82550b56002c16485b706c60af41e783ed07ce145428b8273093212cc1428105020611bc0ba812b023602540e981468c6709542d5800f0ade16ec1f683e90b6a088c16085910e4a1d0c2ad851505a218ca160c7d50f720e041014255801e16ec16782d305960e1c2db807304061f52039c55b058215ba007c7b9001e068c1c281270fa9003e3ea83850352204c03981a901aa0e14409800f04a901ce1c280130a6220bc2f880728963156c2cf85b7016617cc3fb84c709fa1de431642c18ff616440c885910ab60fb41f385b50c8612c41604255870a204c354833b04aa004a31cc19f034e167c40f85b703520b840964637859a16d231ac37d10550bf617e80288c6713341dc85b68a1b14342474629907a0d4436187cb0de1184e0aa87768307027404d81828a7f0564387853e89cf037c3294107828a0dac33f8399020d07862d585b70b6a034c363871309ce18fa06bc439051a02a205dc19f0e6e008c04f8822810f0b34203876d06de100c3b581e101ae021c0f1870b0f320802043c08701750c9e17087010d490ae619386d281430ae405082b4860f0c1c2db4467887e12d202dc3570c3a184c2ba84670c6607ac02d817d0c2a06140d087c5007d184e1ab844883e70bfc180823503e600a2303c1590b2506760ce86cc8883110417b842e86970d2c18b40f7818203da119c1e903d608cc014452d870a1bb2221c28d08660b841e8434785ee057c21e82c910861e14204840d04ce0d1c1be81b303f210ba1d7c29b08e909de21e840884af057c3c881bb02c21fcc2dc420f876616f20ebc27704ad055e21983f7074a1a92083c107041e1b6a054c0b3058a0c3204cc3b30c9d012603c80a903ae0bcc02683af013100be0aa829b00f6012401b8157005e12921e1c1550c250e8624584cd00d20a9c05382e904cd0bd61c48606853b0a7419584ee858f08d41a68351058e04dc17a423d87be08f41f0426987e621141e1826881430acc050883e82830e840a0419b834e1c2c0cd842981e600c205ec1ab0cc61b3404e80bc87ab0df434943c18f160a2a1ddc6c107571e241a84377862e0c7c1a5c08b01710c4e0d186a8852b09741dd8392849f1b0411c830b06de1b94060810901b108be02e85b7045e0ba43bf81a9033e01741ba85ff08761a341df842f0c62021409c802307c2093c1ef823d852a00740a6422f86ea17fc00c823d062608bc34682bd0a9613f418480b30b3d0c4e3bf81ab0ab509b608b81b6849b030401840db8b4616540e7855e806314b401880da847b01743bc422f8d0216e202ec3750886080c264805d000e110c1ba83bf069e0c4c07b405d86ea110c20482cf099201742ff8631047a1e74013822e81a70a6c2da401980320efc136401988760dd400c80d30676001c204824d0bd908be1e083e0803310ec1ba867100320dd42648203075608bc31484090c720b5407b834b062704d41f98313085d00661ba83d5003210ec1018409075610a4167837688531e7411e83f301ee20f21bbc37507aa10ec10183ab081218a400c82d5049e0fcc07b837687e7211431b43ab8c6a09b200cc375001218bc35a8019107e00a43b98235108a017421d83de80fb06fc20d405d88860b24204401986ea18bc1ea80190bfe008c02e814d07e610a403e830b0d9e0eaa35ac3750ce30efc1a7407d80fa1f4a214c2f905920ada1f9c05d069603dc3d680a30c290b06027840105821ce21b3c0cf06ce0e941f943dd88521e9219bc37d08150c1e42583068607028418141d58ef2106209dc13b03aa1be2129c27905020c7a099c3e5066e009c099825307b90f9619b86b507ca094e12986ce8397072c0a284350ce207c2049c4170af50246049809102e50dce1b9870c825b16442de856f037e1d4c096841a8d470df426446418dce16f22e9c5b50b22) (ReplayFast.packedGroup 6 0x16ec21e83bf080610bc1ba830f07e5014e37d82c901a6000416782d1057a10f418283fd064a0eec0b68455049a06140cf81a10b3e16040aa8805037612740b1805306c616aa029c0010b560c941fe84770a26038c24784cd044e13bc111863f009a1434179802b00a5093619f86fb060a10f416482d1059e0eec22a80fd01a611a41ab838108de16043858615049a1daa237c32507fa00040aa880509de140c3a68561009a16ba234c43d08151156178856e87b7068c2b743bb864a0ff40698001057a0eec1ed848f07ea1334259859108aa1544390856c88ab1a7441c43db8f020564298856887770c941fe833f01a600041dd859101ca05642478477099a144c0e582e9085e0ec420583570f810eee07e832507fa0cfc0698001030a0eec0d387810bde0fd21ddc0fd064a0cfc1dd858d02b221221ddc32507fa00042c8821981ca086205cc60708b2164a00dc43d081a09dc1c684150036099c0d680b8868b162c0f281e90afa1f241dd857a86830b3c1c5827684df0df430e407f85c20a6c193838f0e29000e1ba8445034201fc0f1826f02f6087c07c842f00060f6c39d404d8016143c02642af8b5e15b42ce82af0afd0be617c8766825f0d14097834088331d6420c444d818e040a0bcc17906a910460f1870a880700cc217431d834a14aa01ec2cb0dbe08d4223803d002206b439540f3833e03cc18e43a78332194a18ec17b0bfa027c001430186d619fa04ac37b01290136071804c80830b3402042ff870217ea178c43b0ead0136161822305360ff426d84e905520bc40268246858f10f420a42af8cda176a14ac2f705690a26165860500220dec11a82c7007909b60ac8453089e11c43d8826c833b0c840ce40d78c4a035c2b9425588720a2204cc7b501310106051804082d305a4396423783de0c720a9c3fb02a508c600081d483fb000432041cb854610420cec3fd04a9064e3ed87f6819b10dc066416186d2058207ac193039503ae1fc81fc81d30d8439940dd80021932043c325052901c61ff846e80cb0d641d3406187fe03a202fc3f90fdd000e0018064804b00042dd820f0c810026004830105fe18640be82af0842177a004c0df033a0024012805f0186021c0be806100521dcc3c9842f0d7210ec0ce807101ba0a62038c19d0ab603d44138431000203ac2bb85b10b9e19ac118843f0a8e152414680710b4d03d606e877881d7209c218800101d615e42d980dd087e002c2e487eb0b52151c05981990c4d03ae413800101d603d4118c0dd087e17a42d18101873a126a07ac0dd0ae503ae4138431000210fc3f585470a92152c24a866f09fa202c06b856d03320402043c1eb0c31017e3ae876b02fa07ac07a402581aa03ac3ae87a702f900260ce876d004a009c00482310f42021c34480d501f100260138025033a1db4201805f0eba002406a823701f21e6c3604403833a004c01380250eda188c15b80f50e6e03540b386670a62100c2fb419d833a01640f48645059a0ada1d6c3ad0c95112e21f84e088231ed43f487e3054e18fc0278558863b170c21a831c87db04b42cf418d831a155c2b581910b190c7618e8592877705141e0431d8b8215c425485a0863300042ad859f0f3e16da159c319080a0c7211cc2c30d31010602c81a5002a203c05e804082ff0ffc19283d70dd5054e0a980cf0dc1001e00382390775028e0d282cd0daa174405185330565028e16685d104761b54051817e85671e8c1598690824b028c09c40dd887a1ab200ec12501ba007441a416982d215542bd81950b190f962ca82eb0b25025604a861a8787068c39543ab84720d321d4c6e308290e7e22c856686db10e41b6437387021a321b8c06d04cd0d7606185ec86970c5413cc25304f20d2a1a8c315013a099a19ac58b0fae159c3a7858686630cc42ab877b0aa50cc61988197032a15aa198c57d0332159a18ac267003602e217ec0010b7a15bc2dd84590b2105a61ae81690af90b0612e846885030fec0aa848e84c315842a886bd0786154a12ac2230e2218fa121c7250b05087e0be817b043e14da110c065026e087e00180f88433074c29f421785a218aa106c7bb09dd05861fd84af0a26117425584bf064203943a180cf0f66090c19a414d8b7e160c2d08571078617020a4c5af0afe15b42ce83c30b6104ce2dc856f0b7616041e1859e82570fd4259883882430c8c2dc411d8b0615c411585a0818b05542c040a18af6165c2b480cf07f6058204cc0010b6a16443df848080330f9400c8338812b0b2c1bd82350d8a0a04050408b828a0f3c2bf836b09fd006e133801b01161e1a043c00900520dc410c820c80ff008c0a4407787560d32039c1d3095e12b433784c3066211341cf807e808b06a406a8373022604840224071892a1374337810680cf0b2413b404581aa1c6a01ec1d7056900860038314803304cc08e814c801f00f400440018002003c2de87d500321ee2007c00f0b3e10d4010403385f60bf2010c7d500020084019843d099215bc2f8855b04ee0b3c2d5800b06d6102c0c2820305920af4007859f07d6174c41c821d095e0d4422e84e6806716dc007859f079e0004022855b016600cc2d587b90ef20e7403e86390a961ae427e80478b6a1edc31640338b3e16dc2ad8033098e13f43bc80d68067156c2cf803307aa06fc3f340458b6e)))) (q (q (ReplayFast.packedGroup 6 0xadc217804303a20ad410e878c8203033c199850b094e17e2073c7910682003413b8387087a10340c283570b7203e4391810105461ed429c87bb0f220a6c23c848d08ee140c28e85130666033c2bb85510ad215e40e2810907661784043802f03ba039a080c5890af6162c14d839e81f314e43dd8791020103ce0628077087a16e400687bb0f2209dc20684e1103a0d5c0c281a301e607a421782e905ee03f407c83870a72040604b829b0b7a04043ca857682030ff423c85030a82197c25e856a81f313840d180f901fb17041d1811c81f30a6c3c887bb0b7613841fe8261091e052416184cd0c7d03ce019840303d600a41bb829305220e3204bc57d0efa0cd203bc43d001a01dc270840d030a1d1c39785b9012e14e4079857d0f2a16a2079c3230b020d4c31e85b280ef164403b8097801a09dc1be856e80ef05b42dc800d087a025c03b86fd01e60034397809d087a1d1c006872f081a182417b884306e20d1a079c00d0b061cbc30482f70e06027c4218791068a00a203bc581080216e400682770e5e0d5c03b40978b72003421e842f05ee09dc206872f06ae06142c0809d0802025a04ec7950b85025e2dc80778a720a6c191815280a707940f380290066003414981fb0cf9008621a86b300bd0036010800d087a03e4351805303a20b24069800105a21bec03b81e30ab616442b785b9064605640c8810880ef003407c805d059e10f4351802105920b4403b819f01e600c42fe80df0b3e14e42ba85ab0ab616f42b7800b012e124c1d3408d82b21c5a03bc2bd05920b440698053001a174c10e8077011a02140f6861907960d52046c0530046101c006843d01f21a8c168809d085a0d5407b816702d60234401409d885a1c9a03bc0d300ee10b41a64077843a174a010c00d01f2017402982cf059210f43b1836f033e069c01080850272049403b87cb013a06f415940f9801a014c167843d01f2078c0f481eb00520f24137859f01fa1d8c0bb867281fb09942b785ab0b720c8c31e858081f303e43c0800d00a6074416480d3087a03f419b81010b22042c0c8818b0acd042e2da80010242042620085e281fb03e400682c9020216d415e8185080e03f2080c2d10ab503f62c8878101a600040278121049903e6006805305920b3c168843d0ec603e404281b3020203f42de410186de0efc1bc86c102121f2c19d40f986de0794308810080ef18ec14b400d859200342da404d800216ec2d587bf0b0205541d7400d80a600340f481eb005210f40f182c901a60b3c168830500ee03e41e78293078a0f841ab8381080e156c2dd85ab0b7215bc1fe804d08de160425f881681f3209c01240bb904e173c2b285b30af20ff402640778e7a0bc403b85390b7a025e2a180010ebe167a03bc50f0b7616ac03b820f0f8501de3b885cc801b014c0e882c9059e0b4421e800d00ee12ac2748591012e146c41c409781a6025c2b685510e4215da04bc1590f6a034c0b88185031a064409b840b0ed2158c2de855906ae042a03bc5910b760b24069800102b21ed41eb400d85921ed40698001059e0b4400685af0b96165c2b0822302b21a3c10684e8801b164418282bd05920b44167805303a201dc2dd800d0f6a034c0008159041900361e780d30956136c274850f001a15642c781cf02b2167438b869d032215b2006c7b503960c84000822306b60aa40978227012e11c412384650b22088c0ac817f0d1e003203bc5bb0592000406987b5064216440ac84ef05920b4416780d3000203e43da85cf0b3601dc1908159103501de3de85c280a71bec16480d3059e10f402980770176066c2d581cd0b760ff411180010c2616020e6c3cf104e0d941af873d0b95066e06987b50f0216ac0cd835f0b75066e2d585bb0217000440a40bb80ee014c16782d1059210f405d80fd0ec60cdc085814f8ade04de4108553032215ea085c10b0add03f60c2840701fa15bc30887d70b3e10d400088390dea1ac207ec0fd021603c63148101004e008c078821b109e082c368410b8b721e542c041018d9218a205dc05300020b3c21e80bb080e06842cf83db02160ec42d5836b0201042e3c18402817710f4205817b0f2602ea03bc6fb0216100402982d1059210f41ce80770d46053c25581371072080c0cf861501e60dbc01841378d4604da0a7c6a30002150c3af859f026f069c3b1814e80ef01dc2dd410b80ee16ec029810b09d210f416882c901a61a8c0008543073a1d7c09b832f064613bc2cf8159029f066c2c8413780020e743af85b9039a167a085c43d057a0b4416480d30df6042c2c880770b760b240698053029e00042a1839d0ebe056427783230b3e10f430681a705a204dc3b18560829f0b440a7855a839b069c3b1414f895610f415e82d10592034c37d810b00ee16ec09b860d107104de21e82bd05a20b2406986fb021604dc21782e90ca2164209bc40706ae10f43518053079e0ec41e583c9005207f405b81ff040207340a7410b8e16080c0cf861500861d74153810b01820ba4018842f0ec61cd205dc349080501de02986fb0592034c16783fd00ee02ec07cc50f0ee216aa05dc00110320f5a03bc33f00a60f3c168843d0e16080c0cf861506ae1d7408580c1017603e40138137085e0c4401240218d46008403b424d88020fd428684b3043a1a7a029c5bd00a6) (q (ReplayFast.packedGroup 6 0xb9419584a50d05018e21e800d00360bfc13b8383000a014c011844b0e3a1e040f7840d030a0e141ab845f04ce0c6c12982df085e074403180670b1201342c5406787f207143c0818500ce173c2bb8599073a05c437a841c80cf01342de406382460ca2029c2f7056a1c6413340058046003400d844b0e3a07bc13b838507060d5c21e840d08be0bfc05381f9016e014c21783b100c60ad415b827f0009018e3c080630b8617042b885830ff20e740e283f90a1e00cc05c846d05ae14ea031c5bd0f6a1e040c2804d0b62158c2bb85990b12180c1ce800b0586013c1fc8069005e12142a1849f053a10740e182e50d05014e21e800d0036008c22582770706117c17f82e905ee0aaa026c325076602841fc8325053611d42b684590d9500ce3da8325073a02841fc841d0a8e1444246829b0ff100a63da85c10b62158c2bb85990b120a6c1ce800b0586013c1fc83a10a961072011c01b001a09dc1c1843d08be0bfc01182f7005202141e6834a80530bdc00d800d04ee0e0c21e82ff05f21e1418a827506ed008e01480330036003413b838507060d5c21e845f05fe01342d4859d0b421f442ab856b0766088c14d83fd0a2a002c1618677099a1364174868f050616341bb8023079a07ac201404d8036003413b8385070610f420682ff009a15e42b8856d0aa21dc4111829b0a1e14542a184cd0d1e15a40cf805f0acd01362da801b001a09dc1c18357087a0bfc02685b30766051402884350afe0f4c2ef85270baa163a026c2230066006c0068277070a0e0c1ab843d08be0bfc18287c704460134029858b0bbe166a029c7090ee101360aa83f9009901461ce80e8809b0ff414d877707ae02ea019c01b001a10f422f87be805310f4006801b08be16ea00dc00d087a01441d8801b0e3a09dc2068357035200a402e81fc8053006c21e800d081a06a413b85df0be21c74029806300a216e41c683c707b200cc18b82df04ca0fdc2cf81bf083a20ec2a3401b80a6018c02883b10b72003421e842b04ee0d5c033801b078e0f141c483d900520c7c05b804d01f9006e033843d001a103413b80510856014c163838d079a06b413c801a80cf10f4006840d04ee01442158053077e0f2c1e4834906fa099c0148183016a02dc0d9405380c616e4006843d00a61c74209840d0e82134422581850f02039c2c1809d0ae1014e03185b9001a10f413b840d0e8213441a08357030a019c2f885df00a5019e07e80f902aa025a031c2f7001a0adc03b834100ce0dec21e800d00a2018c206818505ee0ec42dc83cd0a721e1410e8251062e0c7c16f806d06ee1c7c22587910b0202240e28083083a151c28883670eea15da044c5690f2a166a03bc43d001a0144033806305ee01dc1e583c90c1220040144077887a0034028806700c60bdc3c2827f079a006a031c2f7078e0f141ec8029063e026c15b4051801a10f4028871d0be2177c03b809f05ee10bc3c2808501120adc02e8062800b001411f409f887a003402885df0b2201dc028843d001a10340d4818504ee177c2f8871d0b72027c062805d010a0ba4064859d0aae1684161829b0646000429040c9887a003402885df00ee1c742f885b904ee10340d48185013e031402e83f704ca034414d80c881a315c42e18145086a0f02064c3f702b2100406483230aa216f427784c10ea503260e9815906460422062c1590f6a17042d385630536073c25583f70419027e0ac8357067e0c8442481d307ee027c2a885710536042204fc1bf07ee074c1ff8321067e05640728171043212ac257829b097e12dc22e85ad0aba08540dc829f0542002c03a844c80ef10f400680510e3a177c13b8357081a06a43a0837b0be201dc2dc818500a5023614d82fc80ef10f400682f7085e1e1415b8251013e0dda029c3f700a61fb43f0807703a610d434a40778ad616342d0829b0fb1014e3da83f700a615ac2d3858d0b42039414d83210a7d014e3da83f7046e014c03b859b0af2173c14d8321043101de1fb83a50ebd014e0df85470a9a12b423087cd086a07c40a28569011a1542028c0770b76040421e800d081a061413b80f3018a01dc2dc832100a21c8c0d6838d00a61e4422080a10192163c0a1859281931ed4064857104ca11ca064c32105360a0423b8479099a144c24e80c90a5e15b2064c2230d1e1d0c2a840a18af615fc2a982430acd01462dc83210202003413b80f300a215ec2bf857d01420e242b387c7043a088c14a8582814315f4080857f01e615ec03b843d001a10542a9808505d20bdc2c1829b047101462dc8101087a003413b80f3018a01dc02883890752021417b80d30f6a0fec190812a810b10bc042835080a316e41fd8101087a0034206818504ee03cc0628077071a032402882f70882182415a81d100860874050856b0b3a05fc2c640a187f606ec05084ab04ca08ac41985688143127c10683ff0141032621e800d081a06141f7829b019211040e8880d0ade16442cf81610b5503262d687e50b42164c0b0857080a30c843da83fb06ae0534246847709de11e40a484b90a12144c255849d044611d410a85f90a5e14d409780c901a215ac0e980510f9e01d42ee8451042609c410441018f220d040068277070e10f4206818506ae03cc06280770b721eec29c80e7021604042c0410b8aee15a42bc857105ee) (ReplayFast.packedGroup 6 0x640188028803300141c080190dda00d619c81850e0900c62a184f5000a0c940184029807a150c0e283f9083a0e6427a802f000a00d424f8155008600a42fc80c306720e0440f4043859a034c3da84ee807b150c27a8431000a146c2f94035838a00d41e780050a860fe440f800503a900d601a86e90b7900d600285b70b3e150c36b402f893e150c0178409081e10c40c28669082d00be002854307f2071401783810f8a0752017c005087e10241c0881f005d00c62e384330b9d00be0e283f9000a150c0ea402982be04dc2b4818b0aa1008e2ad8023032e15ba011c7f10bf100861c1860a803f1244018401181660664034400f888e146a006c005001a16d40118029001e0044017800d0b7a007c01480110e92167a00fc77901a600040198241067e1b8c3db8021003d00be008800f005216f401187490f8a00bc019c233108100be3a486e300021de43358547095a036a008c2450b6e008c008802f08ce167a017c5bd0b220bac20084330002056403f40118b7a0e7400885bd0ef210d40964021886a0e74017401f886a0f942aa84ed0cd50046014800f063a06fc0f7800d0f6e12c2007c00d0b6a16dc00f800f0b7a00a400680110f8a0cfc010858f073a0004363802f85d61004352807f064e151c0ae815b09d6081c1524021876216f4014800f0022008c3e2801f00420b84389802f09ee0f9c20085430fba1a92017c2bf05d60b8438984f909d60a9410e834c8043168c2ce82e10b1a0bac15f81f5080213e427b84eb0a860a94340821d0d82169200fc00d01a500461d88029001a003c13785bd0f8a16dc3bc8001002216842ce82eb0cae199433540118b561de4000856f028a0dac1ce804e801f0034011843f0dee1bb2006c0050052003400881af004600f400781ad0aea069c0c2833f0b7a000414c856f0b560edc1da801f0abe15843a58552803f00cc031401180461bb4006400f8762008c014800d069e1bb40d3824e801b00a401183b10756004400787630eca0b243bc834f0dca03040618431106e0c2c00980010b7a1fac2cf839d003e0364004800c803f0a3c0228168801b153423085490cde10c40b481bf024e0034279855f0aa20a34180400f8022008c207802907620b3416484d30b7a003c29c877900a1003e01480110046102c1d8834d0562134c1d5827d059a0b241a78491003e00d400780bf0862108c3bc853902fa029419e80ed07d900460148023076200bc02f802f000a1de401080290b7a0ec429c8011008601462c085b70532156c2cf87fd01660332021c1f30d89004601080050f8a00bc29c8043005216f401183b1002206cc02d884d00a608d416581d70d89010e3bc80010a12077a017c7c5004216f41da83b70052008c1d8802f0352067c00287790d821b941a780c301ee04d40218421055a1022021c34f01be0c2c0d4819f000a06142178405001a0adc0218050805f06a400280210b7a00a414485b70aea00ba028c55f0aae15642aa855104f605640a2836b00e605ba006c00d073a0142006c59d0ad60dac0064051837e01f42a3854b0a9a125427e846101ae13ca010c3b10052134c0d881ab004616f400287c50042168c2ce856b073a0dac028805f849e0d3a010c0050b6e16f41ce80050f8a06ac0d883b10052134c05183b5030a1f5c03380210ada15a42b382e1051a0fe402f84bb0f5210641e085490a820e4408c808f00f601d409f846304da08441314021873a051401081f10cea022a033c1d30ad2024c2c781450a920dac20f404d834e1bb2011c02906fa15bc026843f000a00a41b78539067e008c1ab806707d20fc4191838f0b5e17343fa85c5064e0ed41db86a5051a0bbc175854708ae137426b824b0db9019e01185ab009a0014014836f00ce16f42db85b905c210cc21f815708b6152c06784fd03ea16042ad865d0b69019e2de83b5076e0dbc036800100cd01b600282bd058a2094031c5c500c61612033c005067e0d5c01985b680c7065c3ca4033801610cc14682e10cd6151c2a584dd09fa092436d81f50db20814019822c809b001402685bc80a715bc028c2e100a216942ce857d06461ca2028c791028a0abc027c3ad0cd50136014836f00460df41ab85b7005f15bc3e28539005e167a019c2ef09a900be06e85490cde1ff433f4029841e16ea011c0230b79009e002844b0342078c21f82cb085e087c0be80270605008e1bd83b30b75006e27b8306800f0dbc003400d887610c42d185a9051a0b8400683b1073a00041e8400d8b460b842d4828d058a15ac00586c1043a092426d84df09ba150c271846d09f6149c36c830d05de02bc3f5839d028204f41f483eb08360b0416e81b5072d001621e800d00360bfc13b840d07060014011860900da014a011c01b087a001440e800d05fe085c13b838508be008c3c0808c8047006c21e8005042e160c0068277070a15c422f85c1081a06bc2d082ff00a216f2002c43d001a006c206818504ee0e141c1835708be0bfc011871d08961e04002805300c60ba435780290b8215c42c18593024607141fc878f08b200cc287829f05420b9c17288108053003400d82ff087a117c206827706ae0e0c1c2802303de1c74225800500a6018c17486af05f61ed43c08185053601342d885630aee16642c4860300160b0c02783f9005214841d0802f05ce))) (q (ReplayFast.packedGroup 6 0x1f5c11887df0b02167c2a3854d030e03ac2568461015a00aa012c5bb0002009400a8031005a00da003c00706b900c6008863500a500962cf8025005b00442c881d3002a002403a82e10b7a160407a856e804b0004151800900221e042c8801500ea01a43e287d705c218042a3854d094212b423087df0b7616042cf83ff030e058c01a802a802300b400a800900ea001400880250b021f6c2cf85bb02aa06ec05183d5012a156c12c83310fce15bc2d5884b0986131424a84a109ba19bc0838256804b00542de4011802a16f400485810b3e01d421c8025051a00b40088031000a156c3bc801909ee02a2018c1a300b20b3436a83dd081900460128241067e00440164025867e00b400a85bd0b560b2c34b856f06c20054012402d802a002401681550062034c01985bd0b6a16ec1fe803b0b561dbc3718132807716ec1fe800104460d7c3bb4033802a00143ed8031005a001401981a300760c4c02782d48077167c2da802d037600143db803101a60554000801500ea0bac2de85bb0ab61eec2dc83fd0166065402483f508ee12341ac84a708c2142428984f902c604a40328070806701d400a85bd01a60554000859f0b6a16ec2ad856f03760ff40fb83d7098100c603a85b505d600c400a80050fb6212c36386ef005900c60028779000a0c743db837b005a005403a85bd0fb6167c2a2855b037602cc1848501006620a2016c0090b010056018801506ea1a34016859100a6100431b4031802a1dfc0c2807505c2002400285810be6167c00c86f309561304016859100a61a1414581b101fe15ba016c0150efe01d417081a5008e025402d40158012001400085810ef217cc2cf849702aa151c250843b002a014c2ad8195005a0dcc3a28256805b167c00280090b0217cc3bc8001092e151c2508015008e014c21d82cb0eae004200ac01909d2005416682d301a6151423e401588760dcc1f188070b71002603a8005001200540d5802d0d4217cc00087790b7616ac2cf84970a8e13ac1dc85b510620042016c009002a06ac01682d3081e0d5c3718024805b00143bc8009002a16f4002802d105e00c2016c009005a0d5c00680150b7a01d4002803d008200ec2c8403d8012001401885bc805b0d5c1c285bd00ea006e000800d0a72110c2d5401580ee011400487bb001a01ac03a859f00360bb4177802d0b720b8c2dd85ab0b7a0d6c1cd82550a460052016c005001201ac03b804500ea167c00687db0b7616ac425855b0b7216f4054835b073600f200dc06b00ee011403a825900ea00143e285390ef200b400d40778a6201da022c077035201ac00983850ea2011203bc00900d6004403a82e1008d01ae035819f009d01ae004800500f206a4302869b0ab60af406985450131014e0c78076809f000400287790be6167c0df84970a9a1184023869b0cb60e1c0c94047800200142f9859f092e152c27e80750ab602cc02340318b76167c2a281e0802b0e540278392801300c42da8053000a01ec1be801500d602f4004406b80f60df41b7806b0f8a01d417085bd0b720e941f6407b80ea20bc03d80010b3e156c3ef818f0f3d01ee417800880f3063403b40378b5201d4006803680ef00143ef831880d7016c029c84700a61b7c1448431045d014e2da803180ea001415180010ef200c42cf85bd0fb606fc03585470a96153425684fd08c207d42d588470326014c41c406f82b206fc1ce82e100de106a029c1a300a60cda03ac0050b6d00462dd82a3000a00042cf85b70be615bc2d582e106c6125c2a3854b0a9a121c25684dd09fa118434385910082156c14c819900160a143d7801080e70ffc2f3404b82b202ac02581dd00f205d4256846a80bb021c14282730a3d015629c87790b7a207c42583d0807716ec3df856f0b3e0db42d54031845e01742f9402b8b3e16040c38225006200ac35b803b08f6015201ac09103b21062016c543006900ae016802a80e30204143406f8a8e150423184cb05b60b6403c807b0002097c12e848d065a09b2028c0e506c601440c8800b095612bc25b845d0a2606e40db810501c601e408a814680db153c2be402b805605ca031c36f0c1e018c22384b480d710dc24b40698dbe0b2c11a82b5084a07ca02bc05703ce079419e8630806f167401b806680130dfc32280090a7a0f240344009833e0f5430a870b001210a2034c53d047605e415d4003887e1d540014067873a110a031c00f00bf0dbc078402787361bfc2ec850305360a7c15085f50a32187c0708087089e08a2001c02703c610fc002800280b710ec0028375077e1dfc317834f04d20f7c086823c80af10ec1df8617085e0ab4318405386fa10ec0d1844901de0f0c0198151002601bc137842703010046005813b08fe0042001c6bb0342119c3aa800302f605f41e68220808b03541c281a9021e044c0988045023e192407d4051832201c2008c0b30332004402b806a809f045c08a82c0808706b4296403d8a52191a01bc56b0b3a0dac2d4403580021a92018c1c9016100be08181050236051a00bc017006e114a00ec111003900a622286be803b06b4222814b07120bd432a81130182007200cc0190a8607141fc80050ef2099420e4019800a1de424f8543038a0fe420e84f5073210c400c876306de00d200cc49f005e07142a183f9083a0e6427a8431007a) (q (ReplayFast.packedGroup 5 0x1da42ff86550cf21dfc32e8357057a151406985b90b6a16ec0ce80df08221fea000c009000e069c006877f0ab6000c22286550ade002c00287790b7609042ff83570ed216e43dd83cf0b6e0a6400081ef04ca017400785910ff605641ff819100220ef400984930956040c082880d023607740a3401384ca000c25f8543041a0ae44168215083a0a840e380c68023056400481ef0cb201cc28b81db03ba1264017400f8012001c22286550ed2069c311801f0821003600285b70002001c00180090b7a01341ab8020800f00140078011000609040048749001a16443bc8581103e15bc0c4802b0de60dbc003805e801b002421f800f0022068425a876306ae003400780010006090402a400f801e00440018241001200a433d81af00ae0b52007c011000609040048063001200441ba826b0006003c2b785810b721fcc0118369094614243ad400f80060904004801106ea09ac009800f00390046001824100ea0c142c085bb0022005c00a82e905da00642dc835b004a006c2de40258b7200240008779038a0994383869d083a1884011401980121efc21f81550b76000c0f780430e0e15bc2ad8363004a0f3c37485910ff600640e283ff00a2143c1a181d11011009600185bb06c600042de8021801a019a00bc075060a16040088003048200243838258802b01d418285810b7600040018009002a16e43bc8019038a1494132868b083a16f42a385070cbe1a742b7401580ea0c142c080110b761604001800903de006424984db0a1e149438380430ab615bc34583630016065c2de82850dd216443fd83ff00c2012c08281030196051a008c1550b760004001824101a616d436385450c7e0ff41eb84e8800716ac004843f0022164435d800903421bb4225837b0596000a008c021001210fc002801107160dec1c38015004a20943cb82bd0a8a005a012c02100220e1c1c58009087e0014015816d029e0b4c37e4015804200441c3838b001210fc00281ef0596141400a806d005606242b7401580120b2c33e802100220e1c004800d06f610fc165850507160d5c0ac8185002a0ffc2dc856f0b02009c2de4011801210fc012860b002100ae40f803e804b00240d786a68023034c004804d000a0042010c009087e13c41c180210012001402680d308ce1644008c7b70a8a16d42ad85810022194200bc0d3000216d42ad87bb0a41005600685cf0b96158c2c48577019e0fec37f85030a161464253873f0bd607040b2803904be096c08c80168023006427440098b3e0024008859108020a6c03a82eb002a16f421c806e801316d400a87c5004a00442c883ff0546002403a80050ef2) (ReplayFast.packedGroup 0 0x2400381a700060014000800d088a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  intro h42 h60 h63 h106 h123 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u127 := (R (R (R Z4122 u42 42) u63 63) u106 106)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u29 := (R (R (R Z4079 u42 42) u93 93) u106 106)
  have u45 := (R (R (R Z4114 u42 42) u106 106) u109 109)
  have u53 := (R (R (R Z4118 u42 42) u106 106) u117 117)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1638,(R u57 Z3015 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z651 6),(R u71 Z2004 71),Z3427,(R u6 Z651 6)⟩,⟨Z973,(R u127 Z2427 127),Z3764,Z973⟩,⟨(R Z1373 u123 123),(R u124 Z2684 124),(R (R Z4052 u42 42) u106 106),(R Z1373 u123 123)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1752,(R u127 (R u125 Z3240 125) 127),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z730 71),(R u57 (R u45 Z2083 45) 57),Z3566,(R u71 Z730 71)⟩,⟨(R u70 Z1099 70),(R u57 Z2490 57),Z3823,(R u70 Z1099 70)⟩,⟨(R u124 Z1408 124),(R u53 Z2757 53),Z4092,(R u124 Z1408 124)⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1799,(R u127 Z3298 127),(R (R Z472 u66 66) u106 106)⟩,⟨(R u65 Z821 65),Z2230,Z3615,(R u65 Z821 65)⟩,⟨Z1176,Z2615,Z3873,Z1176⟩,⟨(R u29 Z1486 29),Z2838,Z4126,(R u29 Z1486 29)⟩⟩,⟨⟨Z519,(R u6 Z1918 6),Z3339,Z519⟩,⟨Z902,(R u62 (R u45 Z2332 45) 62),Z3658,Z902⟩,⟨Z1291,Z2654,Z4025,Z1291⟩,⟨Z1566,Z2908,Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1661,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z673 70),Z2023,Z3436,(R u70 Z673 70)⟩,⟨Z979,Z2458,Z3780,Z979⟩,⟨Z1377,(R u124 Z2691 124),Z4057,Z1377⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1768 u3 3),(R u127 Z3247 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z745,Z2194,Z3572,Z745⟩,⟨(R u7 Z1116 7),(R u57 Z2503 57),Z3829,(R u7 Z1116 7)⟩,⟨(R u124 Z1416 124),(R u62 Z2770 62),Z4098,(R u124 Z1416 124)⟩⟩,⟨⟨Z478,Z1824,Z3310,Z478⟩,⟨Z854,(R u124 Z2255 124),Z3619,Z854⟩,⟨Z1198,Z2627,Z3877,Z1198⟩,⟨Z1493,(R u127 Z2849 127),Z4143,Z1493⟩⟩,⟨⟨Z552,(R u70 Z1947 70),Z3373,Z552⟩,⟨Z916,Z2382,Z3718,Z916⟩,⟨(R (R Z1318 u89 89) u122 122),Z2663,Z4033,(R (R Z1318 u89 89) u122 122)⟩,⟨(R u127 Z1578 127),(R u57 Z2916 57),(R u127 Z1578 127),(R u127 Z1578 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1694,(R u124 (R Z3103 u123 123) 124),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z691 7),Z2042,Z3508,(R u7 Z691 7)⟩,⟨Z1002,Z2468,Z3787,Z1002⟩,⟨Z1383,(R u53 Z2716 53),(R (R Z4066 u42 42) u106 106),Z1383⟩⟩,⟨⟨(R u65 Z396 65),Z1777,Z3264,(R u65 Z396 65)⟩,⟨Z755,Z2205,Z3578,Z755⟩,⟨(R u71 Z1142 71),Z2562,Z3837,(R u71 Z1142 71)⟩,⟨(R u124 Z1421 124),Z2806,Z4107,(R u124 Z1421 124)⟩⟩,⟨⟨Z493,Z1831,Z3320,Z493⟩,⟨Z863,(R u124 Z2268 124),Z3641,Z863⟩,⟨(R Z1213 u72 72),(R (R Z2644 u113 113) u123 123),Z4015,(R Z1213 u72 72)⟩,⟨Z1534,Z2880,Z1534,Z1534⟩⟩,⟨⟨Z577,(R u7 Z1974 7),Z3385,Z577⟩,⟨Z937,(R u45 Z2393 45),Z3733,Z937⟩,⟨Z1344,Z2676,Z4038,Z1344⟩,⟨Z1609,(R u57 Z2926 57),Z1609,Z1609⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1722,(R u62 (R Z3181 u61 61) 62),(R u70 Z277 70)⟩,⟨Z709,(R Z2061 u72 72),Z3515,Z709⟩,⟨(R u53 (R u29 Z1022 29) 53),Z2483,Z3801,(R u53 (R u29 Z1022 29) 53)⟩,⟨Z1392,Z2753,Z4071,Z1392⟩⟩,⟨⟨Z433,Z1786,Z3284,Z433⟩,⟨(R Z786 u72 72),(R (R Z2220 u105 105) u123 123),Z3593,(R Z786 u72 72)⟩,⟨(R u71 Z1156 71),(R (R Z2589 u113 113) u122 122),Z3854,(R u71 Z1156 71)⟩,⟨(R (R u29 Z1451 29) u61 61),Z2813,(R (R Z4116 u42 42) u106 106),(R (R u29 Z1451 29) u61 61)⟩⟩,⟨⟨Z510,Z1850,Z3331,Z510⟩,⟨(R Z892 u66 66),(R (R u45 Z2297 45) u61 61),Z3652,(R Z892 u66 66)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2648,Z4020,(R u57 (R u29 Z1229 29) 57)⟩,⟨Z1540,Z2891,Z1540,Z1540⟩⟩,⟨⟨(R u45 (R u29 Z596 29) 45),(R u71 Z1994 71),Z3408,(R u45 (R u29 Z596 29) 45)⟩,⟨(R Z947 u67 67),Z2415,Z3760,(R Z947 u67 67)⟩,⟨Z1365,Z2680,Z4044,Z1365⟩,⟨Z1619,(R u62 (R u57 Z2953 57) 62),Z1619,Z1619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1639,(R u124 Z3095 124),(R u65 Z31 65)⟩,⟨(R u70 Z664 70),Z2011,Z3432,(R u70 Z664 70)⟩,⟨Z975,(R Z2430 u109 109),Z3775,Z975⟩,⟨(R (R Z1374 u89 89) u123 123),(R u124 Z2687 124),Z4053,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u71 Z311 71),Z1754,(R u127 (R u125 Z3241 125) 127),(R u71 Z311 71)⟩,⟨(R u71 Z732 71),Z2170,Z3568,(R u71 Z732 71)⟩,⟨(R u70 Z1100 70),(R u57 (R u53 Z2493 53) 57),Z3826,(R u70 Z1100 70)⟩,⟨(R u124 Z1410 124),(R u62 (R u53 Z2758 53) 62),Z4094,(R u124 Z1410 124)⟩⟩,⟨⟨Z474,Z1803,(R u124 Z3307 124),Z474⟩,⟨Z845,Z2232,Z3616,Z845⟩,⟨Z1178,Z2616,Z3874,Z1178⟩,⟨(R u29 Z1487 29),Z2839,Z4128,(R u29 Z1487 29)⟩⟩,⟨⟨(R Z521 u67 67),Z1926,Z3341,(R Z521 u67 67)⟩,⟨Z905,(R u45 Z2333 45),Z3675,Z905⟩,⟨Z1292,Z2657,Z4026,Z1292⟩,⟨(R u127 Z1567 127),Z2910,(R u127 Z1567 127),(R u127 Z1567 127)⟩⟩⟩,⟨⟨⟨Z161,(R u65 Z1670 65),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z161⟩,⟨(R u70 Z674 70),Z2025,Z3437,(R u70 Z674 70)⟩,⟨Z981,Z2460,Z3783,Z981⟩,⟨Z1378,(R u124 Z2693 124),Z4059,Z1378⟩⟩,⟨⟨(R u1 Z370 1),(R Z1769 u3 3),(R u127 (R u125 Z3251 125) 127),(R u1 Z370 1)⟩,⟨Z746,Z2195,Z3574,Z746⟩,⟨(R u7 Z1118 7),(R u57 (R u53 Z2505 53) 57),Z3830,(R u7 Z1118 7)⟩,⟨(R u124 Z1417 124),Z2791,(R (R Z4102 u42 42) u106 106),(R u124 Z1417 124)⟩⟩,⟨⟨Z480,Z1825,Z3317,Z480⟩,⟨Z856,(R u124 Z2257 124),Z3620,Z856⟩,⟨Z1207,Z2639,Z3878,Z1207⟩,⟨(R u62 Z1494 62),(R u127 Z2850 127),Z4147,(R u62 Z1494 62)⟩⟩,⟨⟨Z553,(R u70 Z1950 70),Z3375,Z553⟩,⟨Z929,(R u45 Z2383 45),Z3719,Z929⟩,⟨(R (R Z1319 u89 89) u122 122),Z2666,Z4035,(R (R Z1319 u89 89) u122 122)⟩,⟨(R u127 Z1579 127),(R u57 Z2917 57),(R u127 Z1579 127),(R u127 Z1579 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1696,(R u124 (R Z3104 u122 122) 124),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z694 7),Z2045,Z3509,(R u7 Z694 7)⟩,⟨Z1003,Z2469,Z3789,Z1003⟩,⟨Z1386,(R (R u53 Z2721 53) u61 61),Z4067,Z1386⟩⟩,⟨⟨(R u65 Z399 65),Z1778,(R u62 Z3278 62),(R u65 Z399 65)⟩,⟨Z758,Z2214,Z3579,Z758⟩,⟨(R u71 Z1146 71),Z2563,Z3839,(R u71 Z1146 71)⟩,⟨Z1422,(R u53 Z2807 53),Z4109,Z1422⟩⟩,⟨⟨(R Z495 u3 3),Z1836,Z3321,(R Z495 u3 3)⟩,⟨Z880,(R u124 Z2269 124),Z3644,Z880⟩,⟨(R u57 Z1220 57),(R Z2645 u123 123),Z4016,(R u57 Z1220 57)⟩,⟨(R u29 Z1535 29),Z2881,(R u29 Z1535 29),(R u29 Z1535 29)⟩⟩,⟨⟨Z578,(R u7 Z1978 7),Z3386,Z578⟩,⟨Z939,(R u45 Z2395 45),Z3735,Z939⟩,⟨Z1345,Z2677,Z4040,Z1345⟩,⟨Z1610,(R u57 Z2927 57),Z1610,Z1610⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1741 u66 66) u106 106),(R u62 (R Z3182 u61 61) 62),(R u70 Z278 70)⟩,⟨(R u71 Z717 71),(R u57 (R u45 Z2076 45) 57),Z3545,(R u71 Z717 71)⟩,⟨(R u6 Z1069 6),Z2484,Z3803,(R u6 Z1069 6)⟩,⟨Z1402,(R u53 Z2754 53),Z4073,Z1402⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1789,(R u127 (R u124 Z3295 124) 127),(R (R Z443 u2 2) u42 42)⟩,⟨(R Z787 u72 72),(R (R Z2222 u105 105) u123 123),Z3596,(R Z787 u72 72)⟩,⟨Z1168,(R (R Z2591 u113 113) u122 122),Z3861,Z1168⟩,⟨(R u29 Z1482 29),(R u53 Z2818 53),(R (R Z4117 u42 42) u106 106),(R u29 Z1482 29)⟩⟩,⟨⟨Z512,(R u53 (R u45 Z1860 45) 53),Z3333,Z512⟩,⟨(R Z894 u66 66),(R (R u45 Z2299 45) u61 61),Z3653,(R Z894 u66 66)⟩,⟨(R u57 Z1231 57),Z2650,(R (R Z4021 u42 42) u106 106),(R u57 Z1231 57)⟩,⟨(R u29 Z1545 29),Z2892,(R u29 Z1545 29),(R u29 Z1545 29)⟩⟩,⟨⟨(R u45 (R u29 Z599 29) 45),(R u71 Z2000 71),Z3413,(R u45 (R u29 Z599 29) 45)⟩,⟨(R Z950 u67 67),(R u127 Z2416 127),Z3761,(R Z950 u67 67)⟩,⟨(R (R Z1370 u89 89) u123 123),(R u124 Z2681 124),Z4048,(R (R Z1370 u89 89) u123 123)⟩,⟨Z1620,(R u57 Z2955 57),Z1620,Z1620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u1 Z1644 1),(R u124 Z3097 124),(R u65 Z32 65)⟩,⟨(R u70 Z667 70),Z2016,Z3433,(R u70 Z667 70)⟩,⟨Z976,Z2435,Z3776,Z976⟩,⟨Z1375,(R u124 Z2688 124),Z4055,Z1375⟩⟩,⟨⟨(R u71 Z312 71),Z1760,(R u127 Z3245 127),(R u71 Z312 71)⟩,⟨Z735,Z2191,Z3569,Z735⟩,⟨(R u70 Z1102 70),(R u57 (R u53 Z2499 53) 57),Z3827,(R u70 Z1102 70)⟩,⟨(R u124 Z1411 124),(R u62 Z2764 62),Z4095,(R u124 Z1411 124)⟩⟩,⟨⟨Z475,Z1806,(R u124 Z3308 124),Z475⟩,⟨Z847,Z2241,Z3617,Z847⟩,⟨Z1181,Z2618,Z3875,Z1181⟩,⟨(R u62 (R u29 Z1488 29) 62),(R u127 Z2840 127),Z4140,(R u62 (R u29 Z1488 29) 62)⟩⟩,⟨⟨(R Z522 u67 67),(R u70 Z1944 70),Z3353,(R Z522 u67 67)⟩,⟨Z907,(R u62 (R u45 Z2337 45) 62),Z3696,Z907⟩,⟨Z1293,Z2659,Z4028,Z1293⟩,⟨(R u127 Z1569 127),Z2911,(R u127 Z1569 127),(R u127 Z1569 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z1687 u105 105) u113 113),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z676 70),Z2028,Z3462,(R u70 Z676 70)⟩,⟨Z982,Z2461,Z3784,Z982⟩,⟨Z1380,Z2696,Z4064,Z1380⟩⟩,⟨⟨(R u1 Z376 1),(R Z1772 u3 3),(R u127 (R u125 Z3252 125) 127),(R u1 Z376 1)⟩,⟨Z749,Z2201,Z3575,Z749⟩,⟨(R u7 Z1127 7),(R u57 (R u53 Z2506 53) 57),Z3833,(R u7 Z1127 7)⟩,⟨(R u124 Z1419 124),Z2792,Z4103,(R u124 Z1419 124)⟩⟩,⟨⟨Z481,Z1827,Z3318,Z481⟩,⟨Z858,(R u124 Z2259 124),Z3627,Z858⟩,⟨(R Z1210 u72 72),(R (R Z2641 u113 113) u123 123),Z3879,(R Z1210 u72 72)⟩,⟨Z1518,(R Z2855 u117 117),Z4149,Z1518⟩⟩,⟨⟨Z559,(R u70 Z1951 70),Z3382,Z559⟩,⟨Z931,(R u45 Z2384 45),Z3721,Z931⟩,⟨Z1322,Z2674,Z4036,Z1322⟩,⟨(R Z1581 u93 93),(R u57 Z2918 57),(R Z1581 u93 93),(R Z1581 u93 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1705,(R u62 (R Z3179 u61 61) 62),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z703 7),(R Z2059 u72 72),Z3510,(R u7 Z703 7)⟩,⟨(R u53 (R u29 Z1013 29) 53),Z2479,Z3791,(R u53 (R u29 Z1013 29) 53)⟩,⟨Z1387,(R (R u53 Z2722 53) u61 61),Z4069,Z1387⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1780,(R u62 Z3279 62),(R (R Z417 u89 89) u105 105)⟩,⟨Z772,(R (R Z2217 u105 105) u123 123),Z3589,Z772⟩,⟨(R u71 Z1153 71),Z2565,Z3840,(R u71 Z1153 71)⟩,⟨(R u29 Z1436 29),(R u53 Z2809 53),(R (R Z4113 u42 42) u106 106),(R u29 Z1436 29)⟩⟩,⟨⟨(R Z496 u3 3),Z1840,Z3327,(R Z496 u3 3)⟩,⟨Z886,(R Z2271 u106 106),Z3645,Z886⟩,⟨(R u57 (R u29 Z1223 29) 57),(R (R Z2646 u113 113) u123 123),Z4017,(R u57 (R u29 Z1223 29) 57)⟩,⟨(R u29 Z1536 29),Z2884,(R u29 Z1536 29),(R u29 Z1536 29)⟩⟩,⟨⟨(R u45 (R u29 Z590 29) 45),(R u71 Z1991 71),Z3390,(R u45 (R u29 Z590 29) 45)⟩,⟨Z942,Z2413,Z3758,Z942⟩,⟨Z1346,(R u124 Z2678 124),Z4041,Z1346⟩,⟨Z1612,(R (R u57 Z2929 57) u61 61),Z1612,Z1612⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1746,(R u62 (R Z3183 u61 61) 62),(R u70 Z279 70)⟩,⟨(R u71 Z720 71),(R u57 Z2078 57),Z3563,(R u71 Z720 71)⟩,⟨(R u70 Z1095 70),Z2485,Z3805,(R u70 Z1095 70)⟩,⟨Z1404,(R u62 (R u53 Z2755 53) 62),Z4090,Z1404⟩⟩,⟨⟨Z453,(R Z1794 u67 67),(R u127 (R u124 Z3296 124) 127),Z453⟩,⟨(R Z789 u72 72),Z2223,Z3613,(R Z789 u72 72)⟩,⟨Z1170,(R (R Z2592 u113 113) u122 122),Z3866,Z1170⟩,⟨(R u29 Z1483 29),(R u53 Z2819 53),(R (R Z4119 u42 42) u106 106),(R u29 Z1483 29)⟩⟩,⟨⟨Z513,(R u53 (R u45 Z1866 45) 53),Z3335,Z513⟩,⟨(R Z896 u66 66),(R (R u45 Z2301 45) u61 61),Z3654,(R Z896 u66 66)⟩,⟨(R u57 Z1232 57),Z2651,Z4022,(R u57 Z1232 57)⟩,⟨(R u29 Z1546 29),Z2906,(R u29 Z1546 29),(R u29 Z1546 29)⟩⟩,⟨⟨Z607,(R u71 Z2002 71),Z3424,Z607⟩,⟨Z951,(R u127 Z2418 127),Z3762,Z951⟩,⟨(R (R Z1371 u89 89) u123 123),(R u124 Z2682 124),Z4050,(R (R Z1371 u89 89) u123 123)⟩,⟨Z1635,(R u57 Z3013 57),Z1635,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u1 Z1653 1),(R u124 Z3098 124),(R u65 Z33 65)⟩,⟨(R u70 Z670 70),Z2019,Z3434,(R u70 Z670 70)⟩,⟨Z977,Z2456,Z3778,Z977⟩,⟨Z1376,(R u124 Z2690 124),Z4056,Z1376⟩⟩,⟨⟨(R u71 Z313 71),Z1763,(R u127 Z3246 127),(R u71 Z313 71)⟩,⟨Z739,Z2193,Z3570,Z739⟩,⟨(R u70 Z1103 70),(R u57 Z2502 57),Z3828,(R u70 Z1103 70)⟩,⟨(R u124 Z1414 124),Z2766,Z4096,(R u124 Z1414 124)⟩⟩,⟨⟨Z477,Z1823,(R u124 Z3309 124),Z477⟩,⟨Z849,Z2254,Z3618,Z849⟩,⟨(R Z1187 u8 8),Z2626,Z3876,(R Z1187 u8 8)⟩,⟨(R u62 (R u29 Z1491 29) 62),(R u127 Z2841 127),Z4141,(R u62 (R u29 Z1491 29) 62)⟩⟩,⟨⟨Z551,(R u70 Z1946 70),Z3372,Z551⟩,⟨Z913,(R u62 (R u45 Z2339 45) 62),Z3716,Z913⟩,⟨(R (R Z1317 u89 89) u122 122),Z2660,Z4032,(R (R Z1317 u89 89) u122 122)⟩,⟨(R u127 Z1570 127),(R u57 Z2914 57),(R u127 Z1570 127),(R u127 Z1570 127)⟩⟩⟩,⟨⟨⟨Z187,Z1693,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z187⟩,⟨(R u7 Z688 7),(R Z2035 u8 8),Z3463,(R u7 Z688 7)⟩,⟨Z1001,Z2466,Z3786,Z1001⟩,⟨Z1381,(R u53 Z2712 53),Z4065,Z1381⟩⟩,⟨⟨Z391,Z1775,(R u127 (R Z3262 u123 123) 127),Z391⟩,⟨Z752,Z2203,Z3577,Z752⟩,⟨(R u7 Z1129 7),Z2541,Z3835,(R u7 Z1129 7)⟩,⟨(R u124 Z1420 124),(R (R Z2803 u117 117) u126 126),Z4106,(R u124 Z1420 124)⟩⟩,⟨⟨Z484,Z1830,Z3319,Z484⟩,⟨Z860,(R u124 Z2266 124),Z3632,Z860⟩,⟨(R Z1212 u72 72),(R (R Z2642 u113 113) u123 123),Z3881,(R Z1212 u72 72)⟩,⟨(R (R Z1531 u93 93) u126 126),Z2859,Z4154,(R (R Z1531 u93 93) u126 126)⟩⟩,⟨⟨Z562,(R u7 Z1971 7),Z3384,Z562⟩,⟨Z933,(R u45 Z2386 45),Z3722,Z933⟩,⟨Z1343,(R u124 Z2675 124),(R (R Z4037 u42 42) u106 106),Z1343⟩,⟨Z1587,(R u57 Z2921 57),Z1587,Z1587⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1718 u2 2) u42 42),(R u62 (R Z3180 u61 61) 62),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u7 Z704 7),(R Z2060 u72 72),Z3512,(R u7 Z704 7)⟩,⟨(R u53 (R u29 Z1019 29) 53),Z2482,Z3792,(R u53 (R u29 Z1019 29) 53)⟩,⟨Z1389,(R (R u53 Z2725 53) u61 61),Z4070,Z1389⟩⟩,⟨⟨Z424,Z1783,(R u62 Z3280 62),Z424⟩,⟨Z775,(R (R Z2219 u105 105) u123 123),Z3591,Z775⟩,⟨(R u71 Z1155 71),(R (R Z2588 u113 113) u122 122),Z3841,(R u71 Z1155 71)⟩,⟨(R (R u29 Z1450 29) u61 61),(R u53 Z2810 53),(R (R Z4115 u42 42) u106 106),(R (R u29 Z1450 29) u61 61)⟩⟩,⟨⟨(R Z500 u3 3),Z1849,Z3328,(R Z500 u3 3)⟩,⟨Z889,(R u45 Z2281 45),Z3651,Z889⟩,⟨(R u57 Z1226 57),Z2647,Z4019,(R u57 Z1226 57)⟩,⟨(R u29 Z1537 29),Z2885,(R u29 Z1537 29),(R u29 Z1537 29)⟩⟩,⟨⟨(R u45 Z593 45),(R u71 Z1993 71),Z3401,(R u45 Z593 45)⟩,⟨(R Z945 u67 67),(R u127 Z2414 127),Z3759,(R Z945 u67 67)⟩,⟨Z1353,Z2679,Z4042,Z1353⟩,⟨Z1613,(R u62 (R u57 Z2951 57) 62),Z1613,Z1613⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1749,(R u62 Z3184 62),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z729 71),(R u57 (R u45 Z2081 45) 57),Z3564,(R u71 Z729 71)⟩,⟨(R u70 Z1097 70),Z2486,Z3808,(R u70 Z1097 70)⟩,⟨(R u124 Z1405 124),(R u53 Z2756 53),(R (R Z4091 u42 42) u106 106),(R u124 Z1405 124)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R Z1795 u67 67),(R u127 (R u124 Z3297 124) 127),(R (R Z469 u66 66) u106 106)⟩,⟨(R Z791 u72 72),Z2228,Z3614,(R Z791 u72 72)⟩,⟨Z1172,Z2594,Z3868,Z1172⟩,⟨(R u62 (R u29 Z1485 29) 62),(R u127 Z2837 127),Z4125,(R u62 (R u29 Z1485 29) 62)⟩⟩,⟨⟨Z516,(R u53 (R u45 Z1869 45) 53),Z3337,Z516⟩,⟨Z898,Z2329,Z3656,Z898⟩,⟨Z1269,Z2653,Z4024,Z1269⟩,⟨Z1565,Z2907,Z1565,Z1565⟩⟩,⟨⟨(R u6 Z647 6),(R u71 Z2003 71),Z3425,(R u6 Z647 6)⟩,⟨Z952,(R u127 Z2425 127),Z3763,Z952⟩,⟨(R (R Z1372 u89 89) u123 123),Z2683,Z4051,(R (R Z1372 u89 89) u123 123)⟩,⟨Z1636,(R u57 Z3014 57),Z1636,Z1636⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
