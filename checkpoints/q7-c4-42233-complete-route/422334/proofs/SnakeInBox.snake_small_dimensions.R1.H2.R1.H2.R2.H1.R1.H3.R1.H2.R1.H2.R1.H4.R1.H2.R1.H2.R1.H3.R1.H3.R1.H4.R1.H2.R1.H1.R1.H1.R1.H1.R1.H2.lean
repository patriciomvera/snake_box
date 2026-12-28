import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2398691 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362001480) (lf 286739) (lf 286739)) (lf 846776247694688404) (lf 8120868889) (lf 3227907)) (node (lf 29139004497941) (lf 106115557187765) (lf 123710025195735) (lf 3359063)) (node (lf 12819095707) (lf 141300197744817) (lf 62129722712109) (lf 917509)) (node (lf 4094042157) (lf 7449862223) (lf 8389615675) (lf 14362001432))) (node (node (node (lf 1351813) (lf 119861129461846) (lf 1351813) (lf 1351813)) (lf 35737953558569) (lf 121510733439131) (lf 3211535)) (node (lf 819742003734659206) (lf 7084401006900703232156) (lf 9371954918371161194702) (lf 3441009)) (node (lf 3422871587) (lf 945866985711370435) (lf 69826572574799) (lf 12886007872)) (node (lf 4228243499) (lf 123159329734800) (lf 140754468700348) (lf 983080))) (node (node (node (lf 647215) (lf 138553498501216) (lf 647215) (lf 647215)) (lf 12886417588) (lf 68725718605901) (lf 3211559)) (node (lf 102815008776339) (lf 69823216705591) (lf 7181459491) (lf 3391869)) (node (lf 1368103) (lf 58829174317131) (lf 13577380161132323242032) (lf 17046757502)) (node (lf 62126769446959) (lf 1744981) (lf 2105473) (lf 105565330604086))) (node (node (lf 1450129) (lf 855787295844155546) (lf 139103053766813) (lf 3424567)) (node (lf 14832345243) (lf 140200551866551) (lf 109412288176133265261609034) (lf 327685)) (node (lf 102816082665643) (lf 1053955576194228418) (lf 8389599349) (lf 14630920282)) (node (lf 12282388627) (lf 118211594469526) (lf 70926621089889) (lf 128655343566906)))) (node (node (node (node (lf 1597573) (lf 917576) (lf 1597573) (lf 1597573)) (lf 93696104730989123407855638) (lf 8120770585) (lf 3449251)) (node (lf 117108525670547) (lf 103916399665325) (lf 123710025162959) (lf 3277149)) (node (lf 14966841503) (lf 141300197695649) (lf 68727060930605) (lf 16912523388)) (node (lf 11611234469) (lf 14966972619) (lf 8255266907) (lf 917528))) (node (node (node (lf 319495) (lf 14362280022) (lf 319495) (lf 319495)) (lf 66524279136281) (lf 999920078253867210) (lf 3326223)) (node (lf 2214797335) (lf 9298010295745849426076) (lf 9371954918370892693662) (lf 3391859)) (node (lf 11476983971) (lf 14295802051) (lf 17114718443) (lf 14228185172)) (node (lf 7449600047) (lf 6107619411) (lf 69826438225983) (lf 102266661453876))) (node (node (node (lf 1302663) (lf 138554169589866) (lf 1302663) (lf 1302663)) (lf 94905178115550791936065562) (lf 68725987057693) (lf 3506473)) (node (lf 837756402579759250) (lf 69823216672799) (lf 1613989) (lf 3506557)) (node (lf 10846928735012479320070) (lf 58829979639883) (lf 1007733) (lf 12080783412)) (node (lf 97318457409680) (lf 121510330785941) (lf 70927023841345) (lf 123157516910646))) (node (node (lf 5570256915) (lf 35738222026805) (lf 139103322218701) (lf 3506491)) (node (lf 14832345237) (lf 140200551833759) (lf 131407546245323) (lf 12214255621)) (node (lf 129205167038635) (lf 7315628109) (lf 8389566517) (lf 983057)) (node (lf 1482805) (lf 5839167561) (lf 141304359002337) (lf 139650460008506)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 855785096552530070) (lf 51133398212635) (lf 3383707)) (node (lf 954848892909928580) (lf 139100906021021) (lf 140202833862815) (lf 3195235)) (node (lf 123708011454623) (lf 9445602263833815416992) (lf 15906726061) (lf 1187975)) (node (lf 12684992677) (lf 16040845519) (lf 114852675792889672658419804) (lf 12080021544))) (node (node (node (lf 1630343) (lf 128657491050586) (lf 1630343) (lf 1630343)) (lf 31339638497305) (lf 990912328639266970) (lf 3162395)) (node (lf 50031738724379) (lf 35738356244527) (lf 123710025212065) (lf 3408249)) (node (lf 1351717) (lf 47834058006599) (lf 140203773485231) (lf 15033171975)) (node (lf 11745452199) (lf 14698586323) (lf 141304358887647) (lf 117659824472116))) (node (node (node (lf 1695903) (lf 17046683760) (lf 1695903) (lf 1695903)) (lf 103916399648939) (lf 123709890978005) (lf 3309867)) (node (lf 6241361947) (lf 140200686117051) (lf 1958055) (lf 3408255)) (node (lf 819750800901554310) (lf 120410282221763) (lf 1007735) (lf 12886089792)) (node (lf 3959857203) (lf 117112082825364) (lf 70927023743073) (lf 138550679928886))) (node (node (lf 10403111059) (lf 68723570860085) (lf 9298167940976408625308) (lf 3408193)) (node (lf 6375612447) (lf 9371810785588751483038) (lf 130857723322570) (lf 12885991488)) (node (lf 129205167022243) (lf 15906480331) (lf 8121147447) (lf 17046839422)) (node (lf 93091568007182266614972436) (lf 8120885321) (lf 141304291885280) (lf 119859653066816)))) (node (node (node (node (lf 1089541) (lf 14227996756) (lf 1089541) (lf 1089541)) (lf 35737953558581) (lf 122610379350227) (lf 3260685)) (node (lf 47832446984211) (lf 139101174472877) (lf 140202699612367) (lf 3285391)) (node (lf 2617548835) (lf 13624713411) (lf 16980484269) (lf 1105960)) (node (lf 1433647) (lf 62127843418185) (lf 141304224522429) (lf 589864))) (node (node (node (lf 1679517) (lf 139652607492186) (lf 1679517) (lf 1679517)) (lf 66524816023577) (lf 68725987057755) (lf 3178789)) (node (lf 102815008792731) (lf 35738356211743) (lf 9445746397716005126304) (lf 3539321)) (node (lf 11611185315) (lf 14430101703) (lf 62129856946257) (lf 1106032)) (node (lf 16040452263) (lf 14430134467) (lf 140754603065566) (lf 12080578612))) (node (node (lf 270353) (lf 105015911211163) (lf 121510733455565) (lf 3424565)) (node (lf 6241624093) (lf 140200686117039) (lf 1925227) (lf 1105925)) (node (lf 1400875) (lf 129206509461699) (lf 1007667) (lf 14228267092)) (node (lf 12148170915) (lf 103367511432038389123694614) (lf 70926889590849) (lf 116560715481146))) (node (node (lf 7748434236364146507923) (lf 35738221977629) (lf 69825364451415) (lf 3490121)) (node (lf 10805829787) (lf 96718788228421268288241712) (lf 130857655943338) (lf 14362386518)) (node (lf 1053944579064422562) (lf 15906611405) (lf 13872528070710259515448) (lf 12482723864)) (node (lf 103915996881045) (lf 8120967253) (lf 3162371) (lf 12885884992))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630469704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 846777897163456660) (lf 8120967241) (lf 3293443)) (node (lf 46732801155093) (lf 106115557187757) (lf 123710025195727) (lf 3359067)) (node (lf 14966579355) (lf 141300197744801) (lf 68726792478797) (lf 1089648)) (node (lf 7315267629) (lf 100949364644900102929465414) (lf 8523833451) (lf 14630469656))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 35737953558553) (lf 121510733373595) (lf 3244303)) (node (lf 963857191810515078) (lf 9298023808194401697964) (lf 8265145767599913156766) (lf 3457393)) (node (lf 6644129827) (lf 1613893) (lf 69826572574767) (lf 589831)) (node (lf 7449468971) (lf 5839167571) (lf 139104060407996) (lf 16912449576))) (node (node (node (lf 9961593105864873607174) (lf 139653010145376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1531963) (lf 68725718605853) (lf 3227943)) (node (lf 120407194820755) (lf 69823216705583) (lf 1594332548849745954) (lf 3416479)) (node (lf 30239321546787) (lf 50032947060803) (lf 13577380161132323012656) (lf 196625)) (node (lf 62125695672361) (lf 51132995624981) (lf 70927023841401) (lf 12214403126))) (node (node (lf 1712273) (lf 846779546229620890) (lf 123709890928845) (lf 3359035)) (node (lf 10805813397) (lf 140200551866543) (lf 109412288176133265261609002) (lf 1089576)) (node (lf 129204361732267) (lf 1053962173398221003) (lf 8121131093) (lf 15033573472)) (node (lf 12550824099) (lf 122060220711062) (lf 70926621089857) (lf 12483166266)))) (node (node (node (node (lf 1204359) (lf 983112) (lf 1204359) (lf 1204359)) (lf 101717107957911) (lf 1794139) (lf 3482023)) (node (lf 117110136283283) (lf 103916399665309) (lf 140202833862871) (lf 3318163)) (node (lf 53330676293657) (lf 7121298999747529801888) (lf 13429734148749316948012) (lf 17046683653)) (node (lf 12684992683) (lf 16040714443) (lf 8255266875) (lf 983064))) (node (node (node (lf 581639) (lf 138552827412566) (lf 581639) (lf 581639)) (lf 35737953542185) (lf 8191345281055680184474) (lf 3195157)) (node (lf 2214797333) (lf 9298023808193998979228) (lf 1843297) (lf 3424627)) (node (lf 12013854883) (lf 14295867589) (lf 16040943823) (lf 14362001415)) (node (lf 11879702695) (lf 6107586627) (lf 115457138711704186634747998) (lf 105565196386356))) (node (node (node (lf 1433735) (lf 139653681234026) (lf 1433735) (lf 1433735)) (lf 94905178124557991190806554) (lf 68725718556749) (lf 3162411)) (node (lf 981871590655615122) (lf 106115691405495) (lf 15906414757) (lf 3539325)) (node (lf 11745419427) (lf 58829979607107) (lf 958563) (lf 12214255633)) (node (lf 105564995960976) (lf 121510330671253) (lf 70927023808625) (lf 128655075131446))) (node (node (lf 10134659219) (lf 68723839311931) (lf 139103322218653) (lf 3522875)) (node (lf 14832607389) (lf 7084410014100092207262) (lf 131407546245291) (lf 12214902838)) (node (lf 102816082649251) (lf 100344827939109294114947140) (lf 7852433461) (lf 1187960)) (node (lf 93089501971846011145191444) (lf 8120885333) (lf 141304359002305) (lf 12885491776)))) (node (node (node (node (lf 1597587) (lf 119860995244116) (lf 1597587) (lf 1597587)) (lf 855785096552431766) (lf 104576584825608357357961290) (lf 3178765)) (node (lf 1237015) (lf 106115557138605) (lf 122610245099727) (lf 3391851)) (node (lf 123708011454621) (lf 6644359235) (lf 139104127639757) (lf 196615)) (node (lf 15906218149) (lf 8781650092566125297862) (lf 114852675792889672658419772) (lf 12214255656))) (node (node (node (lf 40134926082057) (lf 14630649946) (lf 40134926082057) (lf 40134926082057)) (lf 66524279119913) (lf 999919527894007962) (lf 3195163)) (node (lf 50031738740763) (lf 35738356244511) (lf 1153045214564942032) (lf 3424633)) (node (lf 29139809902627) (lf 118211393151171) (lf 17114718415) (lf 15033491552)) (node (lf 12819226795) (lf 14295916739) (lf 141304358887615) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 16912449656) (lf 1695919) (lf 1695919)) (lf 103916399648923) (lf 123709890977997) (lf 3522861)) (node (lf 2214830101) (lf 106115691372719) (lf 1630375) (lf 3441023)) (node (lf 26940786663461) (lf 129206375243971) (lf 974947) (lf 589841)) (node (lf 3959873587) (lf 990909030104334484) (lf 70927023743041) (lf 139650191573046))) (node (node (lf 12013723795) (lf 68723570860077) (lf 1826911) (lf 3440961)) (node (lf 4228112411) (lf 9371810785588483047582) (lf 130857723322538) (lf 1089608)) (node (lf 837765199746654370) (lf 14027432133) (lf 8523800663) (lf 327704)) (node (lf 93091568025196665124454420) (lf 5839069209) (lf 141304291885248) (lf 123158187999296)))) (node (node (node (node (lf 172037) (lf 14228062292) (lf 172037) (lf 172037)) (lf 31339772813353) (lf 122610379350219) (lf 3293453)) (node (lf 47832447049751) (lf 139101174472861) (lf 140202699612319) (lf 3342703)) (node (lf 2885984291) (lf 14161584323) (lf 1957999) (lf 12080701492)) (node (lf 3288719399) (lf 62128917192777) (lf 139104127525053) (lf 14227767336))) (node (node (node (lf 1679533) (lf 128657893703776) (lf 1679533) (lf 1679533)) (lf 66524279021593) (lf 53332555816989) (lf 3227941)) (node (lf 120407194837147) (lf 69823350956087) (lf 1153045214564843680) (lf 3187075)) (node (lf 12148056227) (lf 963883583311200390) (lf 62129856946225) (lf 983047)) (node (lf 16040583343) (lf 14430134419) (lf 140754603065534) (lf 138550545711156))) (node (node (lf 401425) (lf 102816351084699) (lf 139103053766869) (lf 3522869)) (node (lf 10805813403) (lf 140200686117023) (lf 61030211084363) (lf 1089553)) (node (lf 58827831877675) (lf 129207314800843) (lf 111830139851395718072385586) (lf 14362001425)) (node (lf 12148170899) (lf 122609976533143) (lf 70926889525345) (lf 117660227125306))) (node (node (lf 1220629) (lf 68723839311925) (lf 69825364451407) (lf 3490125)) (node (lf 10805829783) (lf 96718788228421268288241696) (lf 1941613) (lf 15033171973)) (node (lf 3020251173) (lf 8707854109071898132676) (lf 8523849851) (lf 12885426200)) (node (lf 846777897163571364) (lf 6510256153) (lf 3187075) (lf 138551351017536))))) (node (node (node (node (node (lf 1204357) (lf 15033172040) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 6510157849) (lf 3350935)) (node (lf 46732801187861) (lf 106115557187741) (lf 140202833862875) (lf 3391835)) (node (lf 12819095703) (lf 106115557171361) (lf 68726792478765) (lf 983045)) (node (lf 7315234853) (lf 14027448523) (lf 8523833435) (lf 15033171992))) (node (node (node (lf 73735) (lf 128657222615126) (lf 73735) (lf 73735)) (lf 66524816023607) (lf 122610245066955) (lf 3260687)) (node (lf 963870386419851398) (lf 9298023808194401697948) (lf 9371954918371161194654) (lf 3482023)) (node (lf 11476967587) (lf 42336097181763) (lf 13503521126143666798638) (lf 1105992)) (node (lf 4228243495) (lf 6107603027) (lf 1153060608667254972) (lf 17046683688))) (node (node (node (lf 1302673) (lf 15704391786) (lf 1302673) (lf 1302673)) (lf 94905178124558541550665770) (lf 68725987057749) (lf 3424553)) (node (lf 120409073901723) (lf 69823216705567) (lf 1941701) (lf 3441021)) (node (lf 30239724216359) (lf 58829979623499) (lf 13577380161132188794928) (lf 1187864)) (node (lf 62126769446953) (lf 6241820693) (lf 70927023841393) (lf 116560447045686))) (node (node (lf 1812111379) (lf 855786745484361882) (lf 139103322218709) (lf 3391803)) (node (lf 12684894365) (lf 140200551866527) (lf 109411845445267746617638954) (lf 12080021509)) (node (lf 102815948431523) (lf 1053962173398212802) (lf 8121131061) (lf 15704342545)) (node (lf 12550824083) (lf 999917328870719638) (lf 70926620958785) (lf 12483231802)))) (node (node (node (node (lf 1335431) (lf 16912449608) (lf 1335431) (lf 1335431)) (lf 105015642742935) (lf 52233044189211) (lf 3514795)) (node (lf 117110136348821) (lf 139100906021045) (lf 123710025162911) (lf 3375457)) (node (lf 87046200935750735069642768) (lf 9445602264933595480224) (lf 16980484331) (lf 17046741118)) (node (lf 15906218155) (lf 14966972615) (lf 8255135803) (lf 16912449560))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 35737953542169) (lf 999920078253867162) (lf 3227925)) (node (lf 3825410069) (lf 1564735) (lf 106390194929471084095471648) (lf 3252619)) (node (lf 12013887651) (lf 954875284410613892) (lf 16040943791) (lf 14362402902)) (node (lf 12819243183) (lf 6107586579) (lf 115457138711704186634747966) (lf 12080185396))) (node (node (node (lf 1695879) (lf 983152) (lf 1695879) (lf 1695879)) (lf 105016045559979) (lf 68725718556701) (lf 3195179)) (node (lf 2214830107) (lf 106115691405487) (lf 15839297700) (lf 3359103)) (node (lf 12282290339) (lf 113813212455107) (lf 958547) (lf 12215001142)) (node (lf 1466419) (lf 120960574963908) (lf 70927023808609) (lf 12214730806))) (node (node (lf 10403094675) (lf 33539064504365) (lf 139103053717709) (lf 3350935)) (node (lf 2214846491) (lf 9371810785588751548590) (lf 130307900137643) (lf 12483338298)) (node (lf 129204361715875) (lf 13758980293) (lf 8523817079) (lf 16912621692)) (node (lf 93091568025198314593337380) (lf 8120967255) (lf 141304358772929) (lf 116561118134336)))) (node (node (node (node (lf 1597603) (lf 123159530176596) (lf 1597603) (lf 1597603)) (lf 855784546461073558) (lf 104576584825608357357961242) (lf 3195149)) (node (lf 30238650343447) (lf 106115557138589) (lf 140202699612375) (lf 3457387)) (node (lf 864779649745649808) (lf 6644392003) (lf 139104127639725) (lf 1105944)) (node (lf 15906349229) (lf 1712209) (lf 114852675792889672658288700) (lf 12482723880))) (node (node (node (lf 9887797121271134814212) (lf 14630715482) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 66524279119897) (lf 1810525) (lf 3277083)) (node (lf 50031738707987) (lf 69823350956091) (lf 1013431976714698912) (lf 3449251)) (node (lf 29140078370853) (lf 13893165251) (lf 17114718383) (lf 15704580202)) (node (lf 16040452267) (lf 14295916691) (lf 141304358756543) (lf 128654940913716))) (node (node (node (lf 927837191354318982) (lf 17046683768) (lf 927837191354318982) (lf 927837191354318982)) (lf 103916399583387) (lf 139103322218715) (lf 3375413)) (node (lf 6241394717) (lf 106115691372703) (lf 16040648871) (lf 3473791)) (node (lf 10920724719606218145800) (lf 129207314784459) (lf 974899) (lf 1187912)) (node (lf 12282405043) (lf 120960574849172) (lf 70926889590897) (lf 105565599039546))) (node (node (lf 12013756563) (lf 68723570860061) (lf 69825498701915) (lf 3522881)) (node (lf 6375596059) (lf 9371806279240076607646) (lf 1071986469458493610) (lf 14227767301)) (node (lf 1053937981860438178) (lf 14832738501) (lf 8523800631) (lf 12080021528)) (node (lf 93091568025198314593222676) (lf 8120885273) (lf 141304291655872) (lf 128655746220096)))) (node (node (node (node (lf 303109) (lf 138552693194836) (lf 303109) (lf 303109)) (lf 31339772813337) (lf 122610379350171) (lf 3326221)) (node (lf 118209782145171) (lf 139100905971885) (lf 140202699579599) (lf 3375473)) (node (lf 6644080675) (lf 13624729795) (lf 69826572574827) (lf 12214919222)) (node (lf 7449485359) (lf 101553310987325458780586000) (lf 140754468831452) (lf 14362001448))) (node (node (node (lf 918828892453732484) (lf 15033303136) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288719541) (lf 51133398294605) (lf 3309861)) (node (lf 102814874558611) (lf 69823350956079) (lf 1153045214430625952) (lf 3219847)) (node (lf 12148121765) (lf 12101424440460528091144) (lf 62129722499121) (lf 1106040)) (node (lf 8781505959783715651750) (lf 14698569923) (lf 140754602934462) (lf 139650057355316))) (node (node (lf 663569) (lf 855787295844221098) (lf 121510733455517) (lf 3359031)) (node (lf 10537361557) (lf 105015911309487) (lf 59930565173291) (lf 1187973)) (node (lf 10994520702001000833058) (lf 129207314768067) (lf 1728691) (lf 14362484822)) (node (lf 12550856883) (lf 122060220809414) (lf 70926889525313) (lf 119859250413626))) (node (node (lf 29138736029715) (lf 68723570810925) (lf 69825364451359) (lf 3457359)) (node (lf 14966595743) (lf 96718788228420168508112928) (lf 68727060930667) (lf 15033475168)) (node (lf 7315234859) (lf 1695823) (lf 8389615723) (lf 589848)) (node (lf 846777897163571348) (lf 8120868937) (lf 3195139) (lf 139650862661696))))) (node (node (node (node (node (lf 1335429) (lf 15704342600) (lf 1335429) (lf 1335429)) (lf 93696104730989123407855654) (lf 8120967193) (lf 3416479)) (node (lf 83418980732527781374738436) (lf 139101174472891) (lf 123710025195679) (lf 3490139)) (node (lf 14966579351) (lf 141300197728441) (lf 68727060930637) (lf 1089656)) (node (lf 90673421238059478307651620) (lf 13893198023) (lf 8523833403) (lf 15704342552))) (node (node (node (lf 188423) (lf 14362214486) (lf 188423) (lf 188423)) (lf 66524279136297) (lf 120410684874907) (lf 3293455)) (node (lf 18143619768341) (lf 9298023808194401632412) (lf 9371954918371161129118) (lf 3539313)) (node (lf 12013838499) (lf 13758931139) (lf 13503584176538449985582) (lf 14227767303)) (node (lf 7449468967) (lf 5704933443) (lf 2089087) (lf 100067638165556))) (node (node (node (lf 1695889) (lf 15704457322) (lf 1695889) (lf 1695889)) (lf 94905178124558541550665754) (lf 68725987057741) (lf 3457321)) (node (lf 120409073868947) (lf 69823216672815) (lf 1941669) (lf 3473789)) (node (lf 10846892702916925472774) (lf 50033081278531) (lf 974965) (lf 327697)) (node (lf 106114751783085) (lf 121510330785989) (lf 70927023841377) (lf 119858981978166))) (node (node (lf 5570207763) (lf 1548349) (lf 123709890928797) (lf 3440955)) (node (lf 12684861589) (lf 140200551833775) (lf 109412288176133265261412394) (lf 12080685108)) (node (lf 129204227498147) (lf 6241787981) (lf 8389566549) (lf 917521)) (node (lf 6863008549520194945170) (lf 6510272597) (lf 70926084087873) (lf 138550948364346)))) (node (node (node (node (lf 1597575) (lf 17046683720) (lf 1597575) (lf 1597575)) (lf 855785096552530086) (lf 51133398278171) (lf 3547567)) (node (lf 810733704834072708) (lf 139100906021037) (lf 140202833862863) (lf 3514795)) (node (lf 123705863954589) (lf 9445602264933327044768) (lf 15906726093) (lf 1105937)) (node (lf 11879686309) (lf 16040714439) (lf 2072701) (lf 17046683672))) (node (node (node (lf 1368199) (lf 123159932829786) (lf 1368199) (lf 1368199)) (lf 66524816023605) (lf 999920078253801626) (lf 3277077)) (node (lf 1269787) (lf 35738356244535) (lf 141302345490653) (lf 3375481)) (node (lf 801734203301724323) (lf 43435608825923) (lf 140203773485263) (lf 14630469639)) (node (lf 16040468655) (lf 14430150867) (lf 115457138711704186634616894) (lf 116560312827956))) (node (node (node (lf 1433759) (lf 16912449648) (lf 1433759) (lf 1433759)) (lf 105016045559963) (lf 105180088500219139439820828) (lf 3244331)) (node (lf 1946378261) (lf 106115691405471) (lf 1958087) (lf 3383707)) (node (lf 12282355879) (lf 120410416455883) (lf 958515) (lf 12483436602)) (node (lf 3691421747) (lf 120960574963860) (lf 70927023808577) (lf 12214796342))) (node (node (lf 12013707411) (lf 33539064504349) (lf 139103053717661) (lf 3375425)) (node (lf 4228128799) (lf 9371810785588751548574) (lf 131407411765419) (lf 12885426181)) (node (lf 129205167055019) (lf 14832738507) (lf 8121147479) (lf 17046683665)) (node (lf 93091568025198314593337364) (lf 6510272537) (lf 141304224555201) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 128657088397396) (lf 873787397950718084) (lf 873787397950718084)) (lf 1515577) (lf 104576584825607806998102042) (lf 3244301)) (node (lf 47832447000599) (lf 139101174472885) (lf 122610245099679) (lf 3342701)) (node (lf 1335331) (lf 13356277955) (lf 16980484301) (lf 327687)) (node (lf 8707709976289488486564) (lf 62127843434569) (lf 141304224653533) (lf 12885426216))) (node (node (node (lf 1417373) (lf 138553095848026) (lf 1417373) (lf 1417373)) (lf 66524816023593) (lf 53332555817045) (lf 3277089)) (node (lf 10404368998033204142098) (lf 35738356211759) (lf 1153045214564941984) (lf 3473785)) (node (lf 10773096719422698307588) (lf 14430036163) (lf 1144045712696787118) (lf 917511)) (node (lf 12819226791) (lf 14698602707) (lf 140203773386943) (lf 12080513076))) (node (node (node (lf 139273) (lf 139654889193596) (lf 139273) (lf 139273)) (lf 105015911276699) (lf 123709890977949) (lf 3391797)) (node (lf 6241361941) (lf 140200686117047) (lf 15973531814) (lf 3539327)) (node (lf 10920724719606218129416) (lf 120410416439491) (lf 1007715) (lf 14227767313)) (node (lf 12550840499) (lf 1761367) (lf 70926889590881) (lf 12482838586))) (node (node (lf 14161240211) (lf 35738221977645) (lf 69825498701903) (lf 3547567)) (node (lf 6375596055) (lf 1581121) (lf 129758144315562) (lf 14228168788)) (node (lf 1053944579064430763) (lf 15906480325) (lf 7986667575) (lf 12214255640)) (node (lf 103915996995733) (lf 6510256201) (lf 141304157438144) (lf 12885819456)))) (node (node (node (node (lf 1220741) (lf 139652204838996) (lf 1220741) (lf 1220741)) (lf 66524279136309) (lf 121510733439179) (lf 3162383)) (node (lf 118209782210711) (lf 139100905971869) (lf 140202699579551) (lf 3408241)) (node (lf 2886000675) (lf 14161633475) (lf 62129856929871) (lf 12483354682)) (node (lf 3154468903) (lf 114912791199888) (lf 140754468831420) (lf 917544))) (node (node (node (lf 385055) (lf 15033368672) (lf 385055) (lf 385055)) (lf 12886417590) (lf 68725718605909) (lf 3162407)) (node (lf 120409073885339) (lf 69823350956063) (lf 7181459523) (lf 3375485)) (node (lf 810742502000967812) (lf 1663051) (lf 13577380161132323242064) (lf 16912539772)) (node (lf 62125695688745) (lf 14698569875) (lf 140203706269886) (lf 102266795671606))) (node (node (lf 1319057) (lf 855787295844221082) (lf 139103053766861) (lf 3408183)) (node (lf 12684861595) (lf 105015911309471) (lf 58830516477995) (lf 1089560)) (node (lf 10994736874783114616866) (lf 981897982156300482) (lf 1720498) (lf 14630469649)) (node (lf 12282388643) (lf 122060220809366) (lf 70926889394241) (lf 123157785346106))) (node (node (lf 46732801122323) (lf 68723570810909) (lf 69825364418639) (lf 3211601)) (node (lf 10671579287) (lf 141300197744829) (lf 62129722712141) (lf 15704563818)) (node (lf 3288703013) (lf 7449747535) (lf 8389615707) (lf 14227767320)) (node (lf 828761849185206420) (lf 5704851481) (lf 3219847) (lf 14227767368))))))
set_option maxRecDepth 524288 in
private def p2398691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196e307865a914b0a6401e48a38d5e228636786cc913f1acc35a86a0913b12541f2489b88721652321c6a50d6d07d6356864283d707ac2a781f48cf30914331c6110cc519262f5859c8c1b19243068678913314342cf485f90be195a44bc1d104e207b2448c5c30af1222e149803c910b0dbc44540a7839e1b3436986110c121954337866103de0bec053820886b30e3c1ac487b8a6a0e3c02a487782e213e220fc56d0b590d660dd805484ab15a413d85c90b2502e605c883b0b1215f4417884106b2107c12a8877017220ec2c4882f10f620fa12ac0b9107609541ac883f0b1220bc216887b876e21ea20fc255083e0d6405c883b0b06210c2be88410b1220bc3b187330dfa0a44147803d112210bc1a788850b7d224605c883b04aa107c2c18843049e16fa43bc8770b45095605c883b0b06210c2c4882f092a0954411441f817220ec2c18843083e1ccc3b18589105e14d4448441f817220ec2c188430a66107a445c3710b39107e05c883b06b21624417841f085a0ec4437c3b710b1107e05c883b0b06210c2c4886f105d0d6605c883b0b06210c2be88410b1220bc3b187330dfa117c230803d051e107c442888b0b7a0d642df488b912210740b08260910b0b94171805486b302e441d8589105e15f442083590b06210c2ae859703ca1ccc37e81e3002e117c3b18461007a0a3c2d985b1110a0984219818906321332442c0b91076162441785831086107c437c7330ec6031429a8054883f0d640f287330dfa078c00b855d017220ec2c4882f0afa210422d8583108612641ab843304ae16fc1c784ea86b302e441d857d10821624417845f0ec61bf4230803d051e0d64437825e86b30d6405c883b0afa21042c4882f08be1d8c37e8461007a0a3c2c188430e660b8c448841f04c621be210855e90cf14cc2dc485f8d861ac2310c86f0005107e0b282590c4210ca1acc0b910761624417841f0abd095642f883e84a304c426640b984a2221442180b904aa2164277816f02e21d8c39986fd10ce0d4c02a838706b20e241f2801700e6157a1a9c2e5093e16fa128c88b1082095405c81690ec61bf4128836f08de00f2128c88b108202e412a84ed02e21ccc37e85a306a6094400b8895876a157a442c88b1082095405c816f02e205a43b187330dfa1614442882f06ba0d6c1aa8621002e015401e80c703ca1184446488b84aa02e40b7817102d21d8c39986fd0af615fc421882f06ba0d6c1aa8621002e015401e888b018e079417280eb04bd223612f81090859222e12a80b902de05c43b187330dfa15ec2bf8843105e0d74448801704b7031c2164255817205c439986fd04aa1884417857f1082096c4454513812e082212dc6fd0e6602e40b882550c42144a12ac0b904aa096c2af425584aa10cc417857f1082143427882550866144e41785850a52210a275c3dd10b1095612a80b902de05c40b48513105e16142bf8843108213ac445c50d09e113ae27585b10b3d144e3b187330dfa10c444888430af6210444584610079095605c816f02e21d8c39986fd04aa22344218513108215fc41786210866224624d849900a9144e44688430ec61bf4289888f8a5213c2446c0b904aa05c40b487630e661bf42bd8585108220bc148803d1117117c2188621877e0ef400b40bd88be00f205cc0b90ec61ccc37e80bd1086222c31084f9111a098c13081e303ca224400b488d8e661d8c05e88431116188427c84f301721bf42898353108215fc417835b00aa0b8c4438264911702f442180b90ec61ccc37e82e504c209942ae81e303ca005c1a984f70a2621042bf882f093610ca289c2910a250d4e3b186fd06ba0d4c417857f10820a44147803c817b02e43b187330dfa15ec2c28841105e02f41ae888504c6221e0f181e5002d22162bd88410522221a05ec4f70a260a4423082630aba10c205cc7630e661bf405c80df017a03144418621108615ec44388410a2613da441c4f309f206541b8803c817b02e406f87630dfa20bc445857f110502e63b186fd0172031c0f280bd105e09742bf888d1082144c27940b98ec61ccc37e80b9018a02fc442801703c6097444684f309f2144c1ad884100aa15ec44740b98172032c070882f0afe2104444c50d0b4502e6417857f1082161442186fd0ec602e42898888910b1d8c39986fd018a02fc440835d0a2613e4420857b1109224e0db812e91231d8c399835d06b220bc02a8585111f0b8c421488d82021d8c39986fd03760154297838b108613dc2bd8585108220bc05f8512911720bc2c28843111314a427948878ec61bf42bd8585108220bc14783550079221642186218a6214bc02a46158c4217fe01a85ff0c29220e28988408bf317e4001488186ba13da43fc003006a17e435d861290fb081c35788798d9e197243bc0bf0ec61bf443b8583108621e4214849510b121e62c18843076220fc43c8429092a21ee42f882290f31d8c05f86fd10ef0dc428ac5190079144e28a8513007921d62b281ec90e715d416085ac90e309ec2c9486f808617f435e862090db1884021486b8c121b12434c31909e1219e1dc83bb002d2196200878490c708bc3e0486190c2208c201880090c30fb442fc3f11009217642d87c1045e1e9a42dc21f044a1eaa42cc85910b620441f6881490b70fe41f5882290b3206c41483e7107d) (ReplayFast.packedGroup 6 0x1a3a342c6f30d151a0e37386868cfb1b7c342467b8dc61a0a33bc6ed0cf919b636e867a80ab1b6c33b4019803219b2007c00f00a9003600680548017002c02a40178e72005a35dc72d002d1ad639480168d5b1c8400b46ab8e3a005a354c73f002d1a9639980168d331cf400b46918e82005a347c735002d1a2e39280168d0f1c6c00b46858e2a005a341c719002d19f638f80168cf71c4400b46778e1e005a025c04b002d01260248016806300c400b402f805e005a336c6d9002d01360268016805b00b400b40358cda00d2021c68b0085000e34580028c331a6430c46038d32180a300c6ad0c0118ee356863a8c5b1ab431644c38d7a130a326c6bd0c9918ae35e862a8c971aec325463f8d7618fa2adc6b50ab519ae36186a88ccb1b0c34246538d861992313c6cf0d05061e33b81868c4b19dc335436b8d1e0daa30ec68f0d0d0e0e35283828ab71aac2ad44c38d22130a1c1c67d07050dae33d836a830f194c0c340438c4e010a30cc625008500d630e80348c2f185c01a46038c3200d2001c603000518063008002814f087405340818ad2020245dc56911c122462b68890912f077c48f43118ad20c4243dc1d71175044e2f7811290e715a444b410d806221ea02cc0590219021e00d8086828f161c4394137803a04da014c029028d05260148148873b01741ce42558af609521d0c02311b101ce0168072867700c419d439f80c60e820e4c063073d023e00f808e8123007c048406180c207220e5c0610395045602f811486b300c41ac40a3805a028a052c02d014905460178150865b008c196413f804204fa484c36d1211042e085822d05f5253601d82aa92970ce426b494986b613c24a3c35b0a5613c234ac6a50d29196635a86588d271b0c34949458206097a30fc61f0085250e0c681748893112413f8594835306a40d382068103020413f81ee9283035c0f7493f927e1ffa30dc0350d16186a49fc4090efd24f62be893b89fa164a49cc439102524de1338926926724cc3bf49358af6164a2fec5fd000524ce2038814926305bc12e492f825604a412e492d82e20972495c4950b7d24a640883f50efd249e2a08593115e1a7a492c26504ba037c441492390e616b4490c2b50f81247e0a68214923b0ec422d85a101420bbe214819501be221401e42ed85de013c17648f991f221ca48dc85f10e92466237846d007911a6234846b0079245e18382ff041d245601c803b0541244e15782068d531aa42ad48c9805e2322488c01f00460f42487c2e90b7924360e881cf0f7d242e1d783ce863f10b4217831f06c1187e35d861e92130c641b04907803e008c1e949058b7e16e416885f691ff07440f648fd8af616422a2c1c50a8923c62c185ac914701d406448878a5216e23b8c8a30b551db63a885ae8ebb075c2af47558ed61d1420487548eb309ec2b485948ea3228c2bc474f8daa150c351c6a50d451b361d783dc8c8f0ad42d646238c46010a308c57d09fa1642304c07b07a1011e1d8855e808b1dac02280470eb90c462c082710b29082e2c08646808f0fd43a2404591fe1dc4022876d008e170c3b540478ed60c44105874d008e23fc022876d0ee21d64239843511e20ebc2b0857b00c2017c38886dd11fa184436685af0d020ab416087510e9e0c3413382810b2a1d2436281cf0c1219640f7807b07a20ca4443855e91fb1584357889091f314fc34ec6cd0d9e1a72478c2290e891b0646985948c0f234c2d543118ed612bc47c420b91fe01143b6876b0ee2011c3ac83af08e610d438886dd11fa12bc188855f03be07841058017066e0f82188c5610b8615ec1d7806100be0c4435f86c10c22181c36686b10b5e0ab4187875111e22242188c56100c2017c2ca826706221d44470855f03aa1d2247cc8f90ec5240e0ee855e808f23fc3b8856d0ed501163ac8047008a116c23284a69203077c2af48ff891623f63b188f90ed523ee0e781ec91f3101c3a248f78116080247ac1d50abd23b62c188ec8eb31d643b548f3840e1b4c330c6b50cc11d663ac84010e8923c611c87448c5318a435748ef838a1502476c51d0b5523ae22d842891d3053426b467586c210ca307c60f0ce9239e2f3839b0a8917f635e85fc8c2b185402148e5839e0822471c08103dd184e11781d104d221d22fdc613006917e62fd85f891c309ec2ec8594916b020c0f742a5876e22d2151c2a5006e0a8a050c3b1085901ce03980a0914b0a6c45248dd91ba237e23485170b39237628a88dc8227044c23584b691bb16742cf846b1149236e442835e91b30dd419642998532145c28c80bd007a0a6c2d042998b3a167c14c80bd88c202f246bc2d70b7923560a084d691a7228435f46818aea0aec2d746298d9e1a02302c0430c0a18a2468c271048d23161db88c4919f0a342d148cd852e1682322c6b50c8921ae435865891970774170825e8d1b16ac450868c919306dc02a48c78ce2195e3618656918b12041ef465d8cba1b3c33746b38c121aca318c6bb0c610e062d783810b59230e0eb825e9183122c2de46338d7a18ca45fc30704bd22f645185ae91770a3412f48b983f2133245bc32b0079191e13585948c17182c32348b589260d6c21948b38b2a22c635888af8d861b02456c1d5047a0842321c6430c8d22ae24b83e4914f0ec445348a986ba10ca453c4510859)) (q (ReplayFast.packedGroup 6 0x2284476880708121e1a022c045034d007e00f80230dee11941ea404580be018c02284bc89771194485443d909a09b640484090f11070e23c891d1069069e02f80630975068e20b8413016a02c421e887e830f09b409a81c302b614040c3415791320a6c35d40cf8b0e074437c89df13b6010e4f08043019e055c39d87690ff20ad44e741578af21ae430789c713b1033e02189db0b0e0744067873b0ed21fe440582b504d20714019891f0ce619c433786450cb2194c450815702aa25a41238245070216b409981a701ea269a067c5790d72183c06789d513c5033e15a89e28087276c2c381d1109a1cdc38087670fee0ad413485790d621abc32b8653114225a430981ef048e09141c085ad026603d403280cf0346010c30c886d0bfa194431a815f12aa02da4f0c9db13c2279c3fc89e50ef5279e2c382b513aa22442d749e58b0e1db44f1c4090fd527862c3884d0eda1fda4efc5ef13bb203442984090f19276e119822b0ff127664ea877a93af0fac3f649cf923e09a433986710cde196432988a112d223fc12389cf0489275613488e0923f1fe4134891e8e9f148c0df874e84e709cc4e9c5090b25149616182c50b0e181439f869b04e6149428285928e9f1d3c2d6423b84761dd24e8c6b30af118de1d8845b079d016631b8058930f048c4c349998cb207ba4c5c44b089a1cfc1e2898a865f186c328827103a22662118c2c3058a09c40e88231138a020443981ef1342265c30b813300fa0e5c300832f068d273e1c085ad026603d40d189a790da14744d348b5846222d2435c86b03dd27262908788933321cc4cc89c8939b006c00e81f29397056428d852302be194430d84f30ec92726124813302bd271e15a877a938b08c447189690bfd270e15a879784d21e5a4c5c1d104da262a4e0c9ad014126ce4d98428937f206c1fdc3fb107d26f645883109377133436784f693730efc0f0855e936f192c0af43478bfe17ec43685f90a420d1c1c149b5873213fc29f49b3820610c24d8c4070f1118de30c8636935f053c26b49ad81ba01b404749ab8ca619c24a0c1d104de25024d4c3690bfd269e326815e91c7074413788e2934b09244d1c15909e51d06291874093430b14161886c8f6724843d947498e92002c007800d0d05267e1a18412894b12944214939888a24e23b8c7710d69019e3298066933b2654188499b862210d41e744a5894a1e3a4ccc0f312fd019e0328067049219ac0d089868cf3074413883110b260da433c899701a2035c12381ef0cb2199a4cbc44f0c061a224cac6c50d661ad24c9c65b0d721ad24c8c00d0cf5263e006868e8cf3074433c498d846a1dca4c5c13503e5262603d890a930f13740af49859036260e1d883ce93030ca41e6497f83a225a40f7860300ca18d405b497d83a209c430c861f0c6a25f41888593089611342fd867992d205f433c865492fb074436286bf0cb2198c4be824687f70fe41fd497d83a2259c0f7807f016d0dde0af824885df116c2ce85a107620ddc177497b8f6a14743db44bf8b4212fc2cf4979907a147441d497784621e3a4bac7fd055e1f4a4b9c1df03c21a2a4b8c23312df08c43c5496d876e25ac0a683e50926258a4b5c14d0672258a48ec707123925a6136813511fd12fe28c80bc874f0e9c25f855a92cf07441378085810a07ba4b2c63b026d258e007800b005d1e4e19b879292bf253c42946338c6619340af824900ca02da48ec76b05310dde14d88a5110a0ddc218895f07a50bbe2d0859d05de10b2483c45b0b4216740ca83b1120e24742868517007a037c073843107a625861c4890892bf01b4386495d832204fa4adc6250dad237611981d111b90fee1fd878a875b0eb4300476d856a08dc3b649598736147429f49578806200a4aac4bf075619aa4a9c8430806203a4a8c7710af1253e201880c9243100c3d6491f8f421e5c42648e1838a0be22d2c3cd0b4a0cac45248dd84da04d443a48db82ae055408c814891b3143446c89190b39236628c859f0322062c26684f309ee0ca41c588da912b006c00e81f09123183c36b4797838a08ac17c479387660ca41904741837e150a39fc2c50586185239ec0b510fd1ce629488248e6b1cd411b822f0f211cd63cb82330f551cce399822704661e9a399c791043e1e4a384c1d3040d1c0e3818708887320fc21c88348e5b127424f800e8e5305c449241fd811a0a540fe472586561332390c1b5037204ba38fc14b09ad1c76029838909f21b640b9471b8b0215f43f04719806200b41f047158afe15f44184711856a0b043e047038b5e1c0c490470f8e061f3447687ca8e1b040c06447098faa1a043df47038aea0b042d744a5880a203a250c4a10722129c08384cf07c11286252805109411bf62c0857b0fd11be637886f9080610243c246f9900a101c3be46f1907e1bb63c584051015084e43082128dd707642af46e78e0e1dac01e46e383b6225236ec57f0b021f721f6c69107da1ab2109c83f10520fbc3c541e783ce00b401782128db700c401784d68d9f04943674221855e088417c46d989e2063427c46cf831204fa361c65d05f11af6434832b06be13c235dc5ef11b91ad62b08890802f1c0c00b46ad8df21aea355c6f70d691aa637886ac8d4b1bac35546998e121aa2348c6fd0d491a3e38386988d171c3434846878dfe) (ReplayFast.packedGroup 6 0xc442c989410a0e180c39f868908f600ac227404184e2161c0e882330af21ac435b86af115e195c32986a311420c442c98273139a21d4125894109f6141c27e8133008209144e585ac808325040e88271139a161c2d4805d0bf60cbc325840d06ed00ce40d802b916a1e2a012c81908021e22011c01f04e2161c0e886f90956061c01180250b5e1b4c36886450cb21acc45786530622164c1398245048e141c27e897101a2074413889cd0b0e21cc0f7857902661da42ff85fb0c0619fc325862f02be00fc02081bf0e9e067c4bf839d02aa10fc0198322804b25c416182710b0e0744015889503de25a403d80250da61b4435988af0ca615e418885930ed220a421a89410a0e13f4197843f1216206a012c1d104e200ac0f7807b05860b0416285870b5623b401287690eb6015c2bc82310d620ebc457899a804b14840e8827103de01ec4398133112a161c012873b10522684405878b010601f44e2881b0bfa141c1cc8325075e033c2c983cf106a1b2421a834306d50096290896903a2225416182c104e2161c2bc86b10d6e22bc30583110b262504283853b0c2e1cfc0fa802511b5008e37c801f030e25c40114067889a112c39f405b8882110c39f402384e2161c0e8802b03de008c02d85af0da61b4435988af0af20c441e2881a80b7016c0a483a90462019c36986d10d6622bc2bc8311087e206a118c7690eae15e421f89bc80cf161c2d5852110e604cc4b481d104e207bc44a89a100ce15e440d896700fe10fc39f85fd06220d0c35f86270825019e2c385ab0a42268432688ed05860b140e8827103de225435886b7115e19ac188859309860c4c4a084410a72019c1a34149858625a40e8889504e2161c0a486d30da21acc45786530af20c442c987691036113422584fd065d052616182c1058a016c2c388ed00ae08c202dc73b07d61c9a02bc873026625a43b480570af20524358805b0c8108c62c385ab0a4223b416182c510e604cc4b481d104e207bc44a89a100b61ac42bc881b12ce262c319831103871894365405b83a209c40f788af0ca60c444a08632805709c42c381d10caa196c33188a10d961ae42d785ab11da0c442c982730af2146c290884709f6141c382873b0ed21cfc06889a4804709c42c381d1095607bc03d80cf004616bc36986d10d6622bc32985790622164c122843509f613f40ac83cf07aa211c1d9832b004f13dc279852b06bd008e0e8827103de21cc0998969112a0f042c380230da61b4436a86b3115e15e418885930e761da441a8941088217ec301864b0c5e202c0338231010d008e16182c110e604cc4b481d104e207bc1e085870b5623b4290802303860ea418a86410292015c4d0802b004e1cec1ec86290af1015e02b805b0ed215e43218154862b18ac326815f0646092433386690ab618742618315082d0c8e05a80b1010d070e439813312d2074413881ef106a070c2bc89411379008e2c385ab0a4223b416182c510e604cc4b481d104e207bc44a83d7010201f40e183a900461b1435f86b30c4e15e439d87690c461cfc3008441133d008e0e880810a42146c13881ef00f6161c1888593086a110427d853b0a720f3c1ea83b50766008c36d832312d20b0c0e8889505820ab41cb89c50e7e190401580250e46236c306833c872f1d943a586bd112e014405141c385860b142c388350e5e1d7c2bc89a10d62194c31941878b0e213439b87010ece061c41381c310320e5c32a865b11421b2c2d785ab062211342258401139214921cbc27103a222d43c441c3846609c40e883af038607bc03d83cf086a26720e1c2331325061e1f888088227070417c40cf876211441e7405f863a0e1c19d404588d61682021c22b13cd007e00f87a10f3210243b9402187d61e6a00fc01f13b6161c0e88042803f033c21e89dd0df20114239801f0e0e1dac40581c31052044c40d83ff0f15007e0c38755046615e435788a10d62195c46e86b70d46161c0e880210a3a16b4162801f00ba017c4da83a5072e115414c85a10dee099c45a86de80bb017402d8542874b11ec11985790d5e228412586b10cae074444a83fd0e4e21b44e2877e872f0ff4409405f8ffe10043be401f8782007c28e84730eaa074444a829902261d6c3958801104226d423d873f11c61e02010c47300be0084031c80707fa205a02fc465072e017c03184b8872f008441286ff0225092e2c382c3034f148c2d641138b4a044c0d1c5170a29061e2398479030e068c14c83f10de5068e23c83f11005061e02f80630ec2115425c40458df2011440581a710521dac3838157108e23b436b81870ed61c1c0ab88470a3a23b436a86a3136a161c14c883503a21b444aa86650ca61b4c3b4873b0e0a0e5c30c881b074a156c260887f034617ec39f84df0bf202d412546198ed61c1c23284bb0b4a13ec28b85190a7e1b9c1ca80e309790e5e3b58707053220d40ab88470ed21cec3828397069214fc27d85a510360e940d184c10ab5169623283af0b49069e37c804510161da439d876b0e0e1c142c381d102ae0a64423883511da14741d486d30da21b5436b855b0ca619944aa86a3030e13044da81a710fe1cfc2fd85f9016a1864125487f83a209bc05882490c33137c20b41a7872e0cc41a48382808b069c022802182ae143401080230999069e11985790d5e))) (q (q (ReplayFast.packedGroup 6 0xaec0aa412b82560542380c17109e518161db889c8a4f1814293408f8026023a37fc3af12051bde22685948de7183c17e425b877e096a373c58104d6164a048c0910401144e15d85128dc30d7421446df8bd2168236dc0c704c50e3e06384308643143c19384f1071e0c82364c5cb0b55088615781d3044226ac12246bd82e213da35dc1d703f61a6e144828b00791816302869a832713a40c988930c5509d62c885950a0e09d42fd43ad86f203ac01e43ab87560eb235ac28f0b3d1a2616d85bc8cff14d416c85ba8cfb1d34006800b001e1a920cec5ad070203c40ce886c8cf319b43fd85cf10ad19b62e185d90ff919a63fd87e712261f42160c2c1028e081c28d88d4868f0ec41a380a08ccf1d14006800f001619f20aac1cf0432081a002c00502a90cbe002832e81eb001407a41a3800a068a1a1c0050685061e0028186897f001425f465b800a25aa326c00512c5191e002896c85df00141774645800a2362321c0050e51012e002804a80930014024402d800a00b2026c005009900be002802e8c83001438c4031800a00c2319c005123118ae00289248533001414c4629800a1aea313c005114902f600280bc807b001401e43d7800a220a0f3c3d703ce157426283cc8b4b161423c85aa87af00140f3866d0a3224620f3c1f703ce1ab20fbc0050b49079e0f3846507ae1a420f3c5a30b3a079c35485c103ee1a3a312c36d06bd07de002855d0e320f3c35681f70c4a15bc34186570aca08bc35885788c4b099c0e6807b03ee1a0c2b2822f03dd079e002829705fe0c1c14381e68c47037c064461d82f2065a30cc0050db516a600285a888d3001401780310096013429b84d687b311a42f783d90d2111a600282970cda11a40d1859e88d3001433680370d1e19f44668469080e1a42306c21f0ae2073c48d85788c171aac1fc86908b53146c36d45a58aba1c620abc00502ad14ee2f4859c82af17bc0ab43c58a5a0f1229cc5290b75149607f80a28a2b027c10a44df85c216ea1f7c58508f216ba0d2c429072213c20cdc52f093216fa078c0ef01e216ba002c0050e0d04862b481c504f6249a088c1110969001e0d280068013048408c81ec800f066c17c40058012001c002867d07ea10041f786ac8987159c21f857f0b2909de0e2839b0a8504d613b813503d905fe13b81ed02fe0be223fc4450af622ea23ec16f04c911ae0b782e304c9113e13d82bb039e086436986d70cb2198430781ed040e054c21ec27b0b920be213cc577039e086415c809b041102162b582790109105e28e88f0882715a443585928593054426b40f78aea0b2410480f70b5d09f613e89d2881b0ec41e943ef8d560ebc48843d98d1e101c33e43d787de19f20d7c1af00c107062f485b8835307040d48540878b05bc27943a58b0e191a1cec4010cf90e5e084810304c10dde0e2822086d715dc2894347871210c21a1c5110a1e00f219ec56910e10cbe14e829f00790c9612f818b04c90c5629f889f0af105760cf811f02b90c4e46182630366250a125c2e104b908c605c87de83fb1d8c006800b0d2107d624e81bf8a6616fa0c3c3cf07a203ac45b415583fa222a0a4c4c709920dea07ac00d001e00b203ec3fd0ef9015e1ff880a808310241f98828805710043c6401f8df2007c011879f00561e8402b87170e8e09c42c381d100fa010436286bf0cb2198c4508245048e092c1c0814880831c5c370874704e2161c0e8831104e6112c22685ff01ea19644c6804081eb161c33386d3048e092c1c080f510d9048e42f81ee80fb015c370874704e2161c0e885af0da61b4432c88af0ca60c4413982450896113430d863d0245015e02b87a080cf046c0bd815e80af1c5c37087470b0e12ac03385af00ae1ac403e414981ea188c31d8123931a21d408d817b026d01f64c686b480cf09c40e886d30da2196445786530622164c1398245048e141c06886030c36265c317863d081e156c091813710ea07cc11a832280571e8403e879f131a00ac20087728057265438b86e10e8e09c42c384ab0622164c139850700ce00aa03ec7a10f3e263403e4133823a04da03ec9950e2e1b843a382710b0e0c442c982730ee2141c290873f00cf1ad442f894080af09c42c381d1115e194c188859304e6015c123850701a2265a020c3c503dd00ce035808e8057265c23d873e8047007c37c8023087a01044b78033087a01043b4873b0e0a09c42c381d1005611ec23e80570d8a1afc32c8663114221cc4b48245049616b409989a680af11f423d82710b0e07441888273081a110422182470bfe189443686d7049500ae21e80410ed21cec382827103a220d401586c50d7e196402b81ef1036016e03d80ce805710f402087690e761c14138858703a212ac33c80570caa00aa02bc2710b0e074433188a1048e092c1c080f512f900ce21e804112de10f402087690e761c14138858703a200cc32a865b0cc61b2c188859304e6141c27e8057106a11ec02d4057886a0b043e782c30ed21cec383870508e6161c02b844d00ce17ec23f864b10520edc46283dd085210b404e831d015e00b4124811702bd015e40d89c1130900ce02085a90ed21cec13884ab00ae1b1c351803308f626843b487050f162714283880b073214fa019c1d103de01ec41a80cf0065015e4b487690e761c14138858703a2) (ReplayFast.packedGroup 6 0x442a9819f05ce0ba44be419f8aa607842df84d5113900be19985bf1126027c44b899307ca067c2ae802f04290cce17382e90b66252c4be874f009a0ccc106c20d09ad0d662de85b905d2027c1ac83e28387070c123499f895e0f324cec7ad133710243ba4333801e0ccc0cf499587fa20024c9c3370061027e04f898a931f145410a889d1316249c016407d880201f228ac2e90a29182619486088adb15b407dc0fb0f1d249e19b84d69237207c200878e90ff175442848138016003c345463f829a075426b83910c76225c083881302761c8231dc391021206ec0064553813a0eec1f240f58ada03d42b7882d0f1e23d41d78401103d0c3e296852b10250a4e3fe85e310a103ee204880e81eb075407a82e901f6027c1498214861718ec30b429385d2127c2df81bf893e027c174804f112e13540cf83e50776012207dc0f505d215bc07d882b0c7e16f40c7c5e9042503ee07a82e90ade07540df87ef115a08f407d820f031e0a4c030898f061d063e1858061031e07ea0dfc56f01ea0ba43ce81d50aa606fc31fc4910425154e2ec856f0aa6151c2a8851b0e72209c27e81c5124e1504133826b0d3e1f6c349887f04b906fe07a82e90b7d03d60ea856f01ea1e0420088111236157a07ac63f037e0b9c07a848b12960f8c4bec3370672002c018494b829a0034299894a8c7f18fc10948b1801e002c00686ac8c7f06fc17380f5116216cc2da874f0672067c1f283bb0c7e135a458c0f5037e0b9c4be85b906b214cc0cf88b092fb06fc173849d0e5a22c60fe84070ccd19363f785e5104506fe0ea80f5042a06fc0a7889f0c9906fe0ea80f5042a06fc0a7864d093a084a0dfc1d501ea08540a781bf0c9903d6458898b01ea135c19c83db12fa204a4c8c03d06560f32071c03901c6196e0e484b481eb22c404e814f029a03d432d802d093a0ee41ee498f8bda084a458c56f100215bc2048780841722c4105498b8a6614d4409468d8bee16e20cfc72d07720f920bdc2e10b7d00a608c819f02f600a2256c68d09591d660ed81d90d1518e62ae84310852040c25440618356018214ac295052600f20cec19d085909561d880a1033b10a405f83550079054e13d800705f215a40f6817f02a600a60148639026d035613d85c90af619cc36286d3087a0bec12a87590306067406a89a8918f0be446381ec8dbf119436f4987930e1dec1128776930f08e411487c08fbb162c2c487dc92ff068c26280e707a925f61738892862b15842ea831491c70abc4714971844a15e20b6c16d001925b6232853a85370a6c0d1496b825205dc4b3c0530e42247e19d84d6879314d42dd429f87920a7414f891e8793157410089670792068c2d149678aba02341004963850a0a0c01e4955899a0cac1e389458b4624e61488925851e00f2491c5a10b3a0a440d14615868a185248fc03d03461c9248ec23f03f5246e1d787810812200244fc48f037d226e12c889e8eab102c36e889a875b1d541d646bb8eaa1aea0abc75502ad00163aa8004865f1d5419740f58eaa03d20d1c75503450d0e3aa8342830f1d540c344bf8eaa12fa483c755120d196e3aa865a8c8f1d5432342ef8eaa0bba322c7550c89190e3aa8642801b1d54006400b8eaa002a007c755001d1cb63aa872c8c671d54319462b8eaa18aa14cc755053118a63aa86288c4f1d5431340bd8eaa02f2086c75502190d663aa8358807b1d5401e43d78eaa0f5a48cc75508ba116401e49138eaa003c4c74911871a0e4447441b98b7606e410a48fd90a20aec3fb48fb8ad2007a471c2250bba15842b8811f0af11a6e3aa869a91bb1d54007899091b70edc21986050852236607088148bb7176c2ea85d71079176e41f85db109923562ea85d90fed2336084894491931d542318467007920e645d88570afe20e245dc57b0b0a20da45bc84f0af6214245ac4f709e206d40b948a58eaa0034005800f0ced227e0d981728cf319e4429489d813a085244cc0130145224e29a85be902b03fc40a488b81c604523a4c0bf04c518fe0a6804c8c7318fc31c470985d20b9c3a4411f8d72183c35788790d62194c457858104d6074c10586e704e61c24123824506d2034427e85fb000e047c4db4883820a01e2303c57b11fa15d4303487f82b2138a0c9c75506ba0d5405f80c7007a064c02548758f52074c3d3487186de0d8242fc10505d52086219842901c2032240ac0710191204e3aa800b01e91f7e49c8815087e20ba3cfc0e705551dce17387728f33127429785b88ee714c42dd47718eaa0034007800b0d3106e60dc864c8ed7027c1ef464d8eaa19323b2c755093e1cb4006800b0cfa00bc01682148583074c16045138446144a227c575089d1c3e3aa80dd00790b062ba82c082431774090401f83d2007a1a6c5870e1d0c861a683208a2715cc28947198b0e248a306c5dd0e3109f62b4827c845715943064135845604d2139c58104e51d8e2c489548e3b0e4438e47178b021c5a1f7c57307dd1d8629484d684970774125417d82fa261a3afc755001a002c00786a88a4b01c4292474f8eaa002c007800d0c311d363aa88c88c9b0034326474b850e16823a3c56904f6086447d474583c6157a227c569089d1b260ee82e1041d11de2b684770a421b22397c5c711f91ca62c0827108251c6613583768e2f15a413885928e0f)) (q (ReplayFast.packedGroup 6 0xcee0dd833a8407080c03684308677135c18b833b07b6231437c49ff93e20bd44e289e493f703d44e38854873b01d416985b713e20d1c1ce89f913f527f642c8483001e002c45883eb0d5527ee3e185378a6e1d3a4d4c7e510aa26a43d049f985a627561db89d4873b0d1c4fc83bd077e1a3c1ce86aa93f30d1c4f249f793ee1f9a3ffc3f107d61ffa178c2f1103d170e2e1885710a6172c42749f7803e1eea4bdc97b0f7927d61b68319065926964d2823d06da2784036842e93df1f9c42b88530f461eec07a80228b6f01d44f883470b6e27ae1d889d90ae116de16c89f10b6e0ef41db83bf0d1a279e35588b107d6244a2dbc9f113ca12642db874e90971f943dc81d1048d022e1e7808b01120a8c3d8c19700791aa63ed88fb0f610bc640783e9105901d64f8807505e206dc0dd805313de1aa424086f88edb158c2b0881c8e1311cc33689950fb21fb43b6879a8d5327c403a82f100a624241a389c5085e01b41e789ea8217212c27e885080eb27c41a382ad13ce0ca41d88571015e27942da8499090a241c2af871b039a01d402586a90d3219dc34882eb04d6177c47a82470e12194c33386710215279e4f889e713e712642db84950e9a27ba1f3c3bd077e1aac34883e70d5927c60288909129527ae4f3834705e2014c0dd81b7121210bc4f5807107be27be4e584d693db0744134824693d70bc40db81bb00960c5c26b49e7868e279c4f583bd077e271402482ea93d710b42148101121227a602982ea93cf0d1c17489e5077a0efc4f1889d085d27962af842d085201d44f1c909063201324f0c1d503fd0c0e4e689df12120e1418149df8762276421749dd8fa6087c3de49d980da0f3a4eac493001e002c32049cb862e0cea431c0710145216e42d87cf04321fe242dc85b10c526561f589948d1b0ef41df804c8b17162c2c385830fc1162e3f4858b1095171607a89cb10a9170e2e188550b8a2132036c06d0d19272e2b988288e371c6c3f3858b109127161de83bf0095244640e83f9108121fe01c803b054d0d1e1a38911139a003443f84c9138921fe1a38911139a00340d981bb09e6272a2e1c5c310fd273e4e789d38ac215a43dc49cf90a615943dd49cd8212040405049cb876200442b8868d079d272627e8716938f03d42ba87ce92230d1c00a89110992271400680c5021210bc4848355065927160f181b7138305ac097498785c60b940064813930e15e233cc8130cf124461a38910937b1bf42c387e6936f1f944dac7d908021de24d5c1bb036613ca4d4c0230f71269e3998578930715842b3881a8cf319e442b466d8cda207a488c015065a132401c836d1222252e0848101085d2446008800d0e9a03240d984310aba04ba470c2e905ce0032346c0dd019117362e688551296215a215c1df00a601440088947029a04bc4888177006e032421584d3870e0e2c47443478d1a134c0288011068e032406e898291a30744468468d802a23841a7832c860712cc18184b485af0b5c346498f876e0f72470c4d300a60144470898f05e9269614a823d03f5268600a8011076e2274215498f83be13240298015128e0534196812f007605da4a5c5d7108523862698051002a0044411889d819200e41964823893210ba33cc57b0b0621222e6c5cd1046214a2e6c5c30b9a21022e4c5c90cf1208e2e3883e902715ec2be884a89a7078c02384d309261f0e241885889a713240f18015065a134c1b6842f04b2134409742878b46167414385f489a713240f18015065a0db41b9842f07260964269812e8ecb176c42788530bc221022bbc0f50f9e15dc4144749809601240268913006200b41d883e107e21ab20c0c181132d1cf605f80e704c50de61bc84f08e731a6c3a4472d820a03fc132472b86c210a2370c03900760aa2336c3f907d6210c240882c8c530ef437040458bde0114314464d801a204a2b8c3b1068e2424218405b920e116c42a821f0aca0ec42b880f504ce0f3419586270bea15e4358865700b607ba2b8c5c10bc617543fe829910ad03d607a85710665172633687f90b9221522d8c5290b7d15be2af81d903b600c21acc3590f9115b6058873c8aab178c11b88e086b3100c3e143338f8610243bb41f78f860ff43e2419f83c2077c0f340f586b20ccc2b7819f0f3a209c2b681f701ea1ec4119872b0eb615542a884ab09aa16c424788b10332053c17385bb0bd217b441587ef04f60714326833d0242104c36386cb0d46183c2a282f905fa0dfc06980ab01de0162326c4fb09fa20943b084f1063a0cea2d8c5550a8e15442dc85bf02f607042f682ad0fb620ac3f7879704e219c44578653067a24ec12284fb1346209226ac2e9092216fa199c56f033e1e7441380f50f6215b42a8851b0a6614d439c88b105d20ccc2de83590bd217b441587ef07c713f40904359833e2182199c56d0ade067c29a85331162124443041f78b8207dc29985351162209c17485e10b7a124441141f78b8216ec2dc82e705ae0ba4326848f1161067e2b68571005f00bc24f849d033e16d42d8874f0373127c24e81b9029e07dc0ef899309ad07de0a78215131e0f6c38f41b983c2002c0a7889c833f00bc24e849f033e02740f0800b05ce06e20cfc02f093a127c0cf85bb05ce1d3a0cfc02f093a127c29a85b70e5a1d944a581f6805f067c0178358833f) (q (ReplayFast.packedGroup 6 0x452151c3cf111612f2023c0550dc2011c37c894713f6170c43f83b106560a540e489cf140226a435788a10552028423982a3079d0aa64a380df0552062c279852d022206b243fc32d13fe0dcc08842a38602099c03d80e70552062c279851b054626f44ee42a3921a048c3de40478dc221fc1518947065a0ec400c804686771bf4381870b0fd227ac428401983b2076c19d801893d71ff447187d28033012c00c46e180aa01d44f586e1052a075411e836d041e134427846e18b86273c37089ef065a0ec42af89f383be078434180f50d1d1a0e4b981df03c219dc47d86828223121c08849eb90fe0a8c47a83b10659060e12280f3016d05ce2a181830a7d015603a8055093616c40b946f3838a1bcc35c496b8e3e2832494ca0b10351c7e4ca892882bf092412381a102bd182e2c0860a82e7126c02884c9121210a42ae83b1076e0efc2df804909a20cb4097803b12d501560b9871f090a028403680ce8033244c00688a50ee21d7c33e801700320154471471f8e3e01d42d8889d892a084a372c8950dc91c7e4f581738e3e12144f983bf113a27d4217411f8eae1bd43ec88190f8a1fb40b9811e8e3f21bc38f49838aba1c844e2471f8e3e21623b6c9830eda214a4ffc9f502a627c4006439d89320e724f9c9f5065a157c218803911451c7e24a89f5085105ce0b987c48b671d3c38f861882471594091857880d701ac0164173855e1fb20b1c9f106aa16cc279816302e527c627881b509ed274610f82350eed26f64de85aa921b26f44a848bd885e12d407c80c890eb16fc3d8842890d3120436641158be612e407c81148f630e2c484478181ea2542182c6190e3e10a42438483001907fe0ff820110fe0c1c18284bc8efb1f5415d87be8c1709c412445b382da13ca0b3c16709ed0e7e07f80c3042a04a40244173807a05cc044804a820710a40818430872701b41004347855e1f42180c90d10e909662b886370207040c036424f842e27420fec78107e21df20d6c00b019101d60fe807506ea27fc1de8319062e1ec41a384c9049e02f422a828f097e06b4007839f072617d4180819704b210cc2498212872727cc2d98392849f27fc19484c903fa0ef43d88347062e0c6403a837510d227c433c85c3140627ec3058a0d0eda093a12bc483001d093e0098457007a0ef4156824f035a003c241843304ae024450441ad836606b40cb424f855a093c34d8433134e11cc45e871c9413269c38e86af1142107c03189951411182e240860a94070ef448149f1877a27cc305c60b086521a61de8471017e10cc4f888588f630c641de84f7135621a412c843302121ec24f9c2e30932003a4c7c16909ed1c764ca881e8d5b177c109434782120d1a2efc55f03ca078c32045d78bae210442985e50ff5175e2eb87f90bbe20fa2ebc5d70bb21fca2e7c495131d172e0eb86ac85db1f2c27e87cc83fb01d417689ab13fe00540fe871d0212003a2dbc9470abe14a44e5812b09ad07f61de81fc8677157c37581db009107f6009835d03f90bd62e785cb0fed0bb64f9833b06520c5c03a8a0309920dd44f882ed0d52115442c42ed8212106447a82ed0b6e0bd414a84a9036606b40cb8a0f88ae00f24f8c10909261d3400781bb09ad0cee03a89f108a2084c4f98a030212124c3a6833b0a6d27ce501810913e50e76025839c940701d44ff8013077a0c640fe46a9940627bc2e185c5135220b450386a9003e1ebc1f487ac93df170c4f74a0d903620a4505c3e91015282628e8818940f1f643eb83e90fb5281607480eb040127fe03a89f913e116de02885b693f3114437c49f1874201d24ecc5650ac61eba4e6c83f109a179c3fc48b5916a235646a884d0bba1fe245ac7fb10a6178c42743e38f4221343dc83e30ff11f0e1c7855e8f630e4400745b780a60bd21c7c1df03c201320fec1fd08650d1e0288101121210ca0fec0e10202032203ac34700ea0e3c4d581fd065227343d883030b6d1ec61d880a10c17095c2af41fd8c1604241c7807513560c0c1a389f509e20e4400781fc8c1701d41c789f50c151ab634d82008c1710bc12c84f6871f0e3c1948347139a01d44d5860b0e3a002c0fec685001607f2305c3b113b202821c7c07513560d1c1c781090e3a003c0a9439d8016244c24a89fc871f01d41a3862902a727d4196803b116901d61a384c900ea0e3c4f8815306520ec42b8839d018e16de34281fd809a1a3c1f88403116212040fe4153868e132403a838f13e216dc305830302a61f0c007460b8b6e096c1ce83bd02a516de1db839d0902124c007800b0c161a3a1cec25b13c610a21c7c053036606b44e2890905fe10c4025824f017e0c9c3d8430380160e2417fc3bf071d054e34786ab07d61ab2004c00902a501d603a83030b3a0bfc2d14303873a0cac19485b700ea27c42648347055a170c18182f513f6012c47b89cf13f211cc4ff8a0093931f944238853109a27243dc49f980ea0e741a385b713e20c0c17a80531212277a181c9f106060b4c29b89f90906084a181c2d3065227c429b804d140a0c0c109482d901e0fc44164a0592fa154a47bc29503b623da002c1d5047a00140fd4a03940620742b587ba940715a42b387ae940327ec4d389a893ff1c6c35886af115e22842d787e910ae1ef40858716873b0d1c2db839d13fe27c417a8053036e) (ReplayFast.packedGroup 6 0x168c34786850c32005c34386990aee1a44399851b09fa0e6c18a420b800a07ec4fa82ff136610a410582178abe078c234420b8abe078c1ce41ff91fa1f320fdc3b1076e25aa0b1c27b1275055e0b8826481b3036400283b10eb903661d084c9000a01d40b182ff119e075c3b6832d007200ec1b9819f02ae036443785df10b1036626485f30b86001417f80d90966222c2e284730906272c0fd81ff0abd080e4e0800c83ff16cc4c1853683f713c44f8851b11ba1dc43af891303f619320fec57b12a1055e3b6855f02ae07f42fb85bb0b7a0f241f38533093600320fec2ff090a227c21785b10b7a16fc44980c50b82146c00688dd0ee21d7c343801702ea07142be84fd126e09720fdc57b046e25420cfc1d7050202420c0c809109a0fc4413416383ae0db434d84c904ba230c2e580c70e1e05a40b289e2800b00144fc83a082af173c267892a80b7082c00f40558fb20fac3ed401f8af208dc00f4021903a0fac415401f80421e72002c6f900aa007c002859d0b46170403a85ef00b60ec42b8825908522424028806d0c6d016e13384c913ea0cb40a3803906e624542e2805b0fca211c42a884d0f421fe428e81c5056a0e9436b860f06ee0be43e7821703aa08444f0820f029a01aa02dc1470b8a281c0a382f100b6158c40b87ed10321e6c15a851d0aaa03e644883a480b7051c2c5805b0e1210a202dc58b077e016a02ec9d70fdd016e0a387091179007e02a800500ea007c3d0884d00b6055c37c405b90aa1f942c385a304ce16742e087f9038a016c1d8815313f601743e7405b8fca27d41cf84f70f9e0564110401f80aa001437c80f50b46099c2ce85c10bde03e41d8832b065e016c0a9801f0a9215943db87a90f561e443d381c500bb0ddc110866f02b22284279851b0e31007e39a80f5030215e435c860f003e01743ca4153833e157a00fc0f5003e1eac3c882b50aa9016e1d887e910a21ef40e8805b0fa625cc2af40f9928e27d4196815313fe00e41b98011090e22f202ec7d50f7e0aec2aa401983fa01041fa8800800b03e400c8055000a01740b186f90902277c48483870d99058e02e86f913ea051e1db84810851045610182170af21abc450870308e610bc0fd839281b317cc24084b280bb051c109832b076204544fd85c3099201743f2885310aa23ec3dc88f702c61a3c24181d9001a24244e5872106090176416822709560cac1d883c113f6170c205805d052a058c2398483008e2424369824f040501764fd85c30e360c0450089ef0e660a8c0c086b10d6e147445786570d461b9402e80d882c70cac47b816283f707644f24163852a0ec44ef81630e560e144f184b503b20c240fd4147941a084c255876d13f6170c38d840b05e2051c23980470da21b5445786a3132a018c3ab86f5103a036440c4047869a011c3f0414789920cb41b9803913ea10bc03688a303fe1aa208ac115065608f40a38212847b27ec2e187e5108e1e844298855109a1fe43e7851d074a22443064147828e089e2b0816790560fc44064147828e27ec2e1871b02ce11cc38186d30d66204a0b3c5f302c712cc11381c8828f1dbc38587e910a227ac42b4115865a0dcc50688590eda17cc4fd85c30e361c24259400581f2006402a8005076e132403a8115013a00b40ef842b121214dc39085b307b6277c4d04115822a191c29b838f0429022e48d8854800b1be400c80550b86171403a84c901f2051c195808b000a273c4d4882d076227bc341816302ce08f20c0c7e3003e1eda06cc4fd1276184428e85410a7e03641b3818085471f8400f87b4847b17142e18909139614dc0a784d7041e146c10b890d10c611cc2174163822a084429b848302c6089e1c289de82c7120c11384b2811701d42648055003203e40a383b10116058c0b38909095214dc31c842f029e259c0bcc0710059058e1d881150f8614da045c05500ea132400c80f9028e0cac1d8808b02c6059e215806b079d058e2f9814707620724151408b80ea132402a801901f2051c19583b1112e04540e5853702f2022c026414782ce051c35481d5047a22b44d289e109520e3431f806a828f0cb41b9803913ea058c3b685c50b8604540a388ad0a6e27bc34184830422089e18484b482cf17cc109832d06e600e44fa814702c720542178483139614dc0a784d7130610c20a3c1150a6e120c2594115912e053c02581e1042904464ba87e881fb0edc45540f980320144484805501f20ec44d940f980a224241968373137a044437c404791da1f8a00cc055099201d402386e1128e03e41d8832b01fa157c4a381c900320ec44fd85c3022a273c50089a90d5e1ccc4508879028e1d3c0b183ce828f14b4267867d114a0b04326411593f623dc37587590ade16cc33b868f0cf61a64352851b0ac2089c3a8814681fb132402a80470dc2251c03a80f90656072400c86f9128e07240884019876227ec2e18019139e28044f789a90d5e1bf445086f9022a11cc19d40198032247207cc9f5065a054c4ff84f102ce0dcc0d789bd022217c418680fd01f210ba4dec9b3076e17cc42c888b890e10bc07c84b8834b0d6c0d2487f838e065a19dc7030ede0cea370c0550b8601d41cf83b111ea157c4e789f313dd0e7e4a389f502a627fc27b81df112e0e7c083842e85531ef411787fc822b17cc05084b901b6))))) (q (q (q (ReplayFast.packedGroup 6 0x15e20b1c5dd02c5096622d82588b37125c4ea41b985ce06e22ccc5d31385165e4838644808b17bc02288df0c4d09d62c0827483ff169c0ff413f818e04fa226c2190899007e07a801e8afb161c47c44618b0e11822bcc33707b901560ea805482c715f40b1456f81ea204a12cc2590895048e07a81228a83273c4f741b98a6a06e2071c0e901c5064e27681928a7f17444ac431383ae0c4a011c1e9004502f605e844e854715a4151453781ea25c2101c1e3040513ae2cd897e8993125446d44b383a21ca21b3c0f506cd0e3e298838e87db12441f644b183a2182a238c58111a10bde07a857880b7090c02d422385ee088a0e0c4850381112e22d8346822b112c08a446983d2216a18cc3190c490eb60ca83ac82bf01940af4461856a0e944ad89ec88bf20443f6877f06d61f12111c21d04461dd220cc4190b7d0dae0e9822306d5087610c821d0ef5115e4cc80d4889f12fc223832e889b1b0c0aa444b8bc6179441e4115822a1fca223c51708be1672215c8450baa212210dc21b0f711086462841d88522364219441b85b20b6c0c041c383a6160413586e7055e070a05ec0bd0b2e04f4266419f881a067c0d188b90b45106602889e886d70abc1b544038bda235a1f6c5ed0d110f9e13d8554874314bc4a4439f86b61b62153c3d703160a9a1bcc35506f10c0e1728049077e0c0a11ec58104790e76050840d020201b212ac35b04a90e4e1358581115e194c373824509f6268a0d6c1ad001e19d21c7c2e30612012a0fec35d03f9067e01b819e871b16d444d843286eb05a41ba88810d150bbe3a582ee8207040c206437582d206ba1b9c0c70099095636c825486db253c4204367843e23921abc507088e1cba1a6c1e304c506ce0d9825e868f0ec41e642c192c60b0219dc04d06c10cb61ae86d8864f0d5435e431786aa03a401e413f83ca04fc441800a862b0c341aa84f6861b075c39c803c8613078c32141578d7a055c182c35512c50c0e0f2813e84ab246412a42f5865e168a160c25f04ba02fc16042318b0e08c2160c16900790a8e13f86f680fb01f449f4295828e20fa149c051090e0c7a148c6950da9095e226844b0bf5094632b88af0e2e21cc27d8250833f0ec4046819e847b09c40e88244847708cc11d422184422152105c9190141072e16f82dd001906be0f286da833f24641e9413f818e096c192825f0866246403a80eb06de11c200bc6cf002e04fa0c0c00b122502464d5893080eb114c507406386ae003a030c93307f2219202aca050121005e0c88260800b018c03080750b7a00142f580170b32116c05e85b10b7e1ec4299889309920e840e5801501921872002c07500c2018c2d885bf0f6214cc26785bd0b82224c00b84350302001446d832910b228342f680f500a9060606483a10d9a03f6228821281930ef400780c50865018e00b806308b611540c08005062e11841de8061063210cc40a8013019203f442c418180ea005c03180bd035e116c22a806106ea0cb418b84ea80c7005c0318451065200141d886ac80c71324030801706ea10d44fa832d00260ef418b843301c2018c40a80c901fa25aa031c03d077a004c3b685c31206263c4fd83dd035628340c0819f00c6269a0c0c05d003e018e35888af00c618440c041fb8ff209ec3dc405b8e22044202ac76d0356015402d805c835f15742108324832f0d1c3f34165900e100c41d4061802e018422a86f8822b17843fb40618df2005c21a8481090a17140cb81fb03560dd422b803d096212bc0b280610eda01d4506811500aa1aa402d805d038e0a541864115802e07ec08a8165090a115c243820a822b059400b841b13e2018408a819710b106ae0108852832f0ca40b2c01700ea00141ba832d083a106448c845102ca0c940f2868f0c820fb20b2c1e302ca099208ac493092e003a030c483090e003a00bc01700c20c641de84288117188c1c94061802e0c641de8013032e018421889b30c46168a030c1fb00c2121444e4061802e0c640cb81fd00ea004c18c83bd08621c344d98623062e13241948061011604540a386f8822b1db438d89b30b8a1aa447a81150479018621880db006e25ac0a385f1061a06bc03084d6832f005c18c83bd086202fc0d5819684a7093c42a884d0ba61fe2127c2f5052506ae19389250b45065e0fd801706320ef421880bf1366093c24c800f062e1324193803d02c2157c29a825309ae06ac0cb424f802e0c640fe83bd086202fc4d9820b877a13241948327120600f43ae820b0cda2152105c9fb0eda11cc10587b910a6211c40d87a10f9e213427e88ed0a3a113c30387f9088a0a0c1278257107d082e4fd876d0cf211cc4d386af114207fc1058283049d082e0078493052107fe2d7820b11da07fa148c01513f90a3e40c83eb104d093e0b0887e84431f3c15d87f8842f0fc43f7420b8fea1a043e541fd877a26cc0d289f1001d07ee2e184850ec9055e0f1892c81b3078c0ab401783f600143a281fb002e00141e289030416251c06c8889050e0a3c148819d007a1204243832b0606279a06cc1fb002e00141e289030416036410b84730b86273c4fd855f03ca1a3c34586990e6616a40fe421783f6001412d84290d0a1d244fa420b80ea14a449585b6802f07ec00280d900ea082c2b880c7042e031c481855f10ea094c0f18495090a) (ReplayFast.packedGroup 6 0x162c18089d910ba0bdc35886af0d72195c32988a110f2183c02387d302221ff43f487bd04aa081a001c05d08e6007c4fd8243071e17d425784810906121c146871f0e0a1cec3b4881b108e21543e782210ff220a40c087b911da160c28e83a3033215ac23481cf0da61b4436b855b0b960e9c32c86610d26183c260817f010a179413c8099000617f4300865110da185c0ae84ff0682018a038c01f0cd9017600f83b1120e17d4002899e80ab0fe41f5883d0902209a016c7ed0bba206200fc071003e01540ce87e5005a079c29781c10eda214c24285b90b8217b43fc819b0d96183c2df884d055a0e7c3d080750f2e0d3c3dc405580e2079c242888703ce01c4242810d00ba079c2f480550bda01c424285b110be231400f81e70bd201543f285ed0ff2214c3e780710b8200b43b681d3055e14a41c9865f04ae20a202ec01f0f9e007c0f385e900aa1f942f687f910a6213403885c1005a1db40e982af0a620e4c338860d0f41015600f80710606032200fc1e7090a01c44438071005a030c1ad819d00aa0a3c03880c306b606740f38055005a17b400f805c80ab079c24283b70841007e038802d03ce17a43b680c300aa17b42e0801e83371b9c27d83a0803f06740f3852f03360ab40168947073e13ec03a801f069e1ac435c88af0c1e1b9c3ca83e70f5101560f385ed00a60674028819b05d617a42e087fb033a14bc02a419d86b614bc0f3848510ee1a340ce8433065a0dca061c1e700e21214061810d8b620b9c19d40c380e2079c2f4802d0eda07dc0f385ed018600b41ce802d021a074c4da410d821a079c24285b1055a14a42e081ad07261ac429b41ad805a26d2086c1e70bd200b4015c02b1039030e0f3848506060b6a038c071036e030a02cc0ed019a0162038c071105201c40168928818701c40d681e7090a0604061810d04e62302086c02d00e220a40d681810186081422387e50f9e08dc38d88530eda211c0f383ed0ff2213446a826b09fa164c362866104ad030e0d680710302211c0f38485005a17042f685e9109a1fe43b6885309fa0a4c0868273015e03fc06180c50c0a1f944c981c3112e1f3a149c02d12d5095e1b5878a80e301c424c8071035a079c2428293076e230413982568833140c2828616871b0b842de4071852606b41c6810d076e079c2f6848500e2095c07f88c4873b1fac1fe87ec871b0a4c0f38485035a0edc08680c5036e095a1a7c05103ce121420c88f503aa26e4346813b09a60e32149c02d0e3d08de0f384850b7a1154080894b110a0a4a02ac1e7090a16fc15684d50fce00b43d1823705ee1ae430787970aaa1eec13381d511ea0efc34684d3027601541c641b78672173a086c3b703ce121408683dc835b06b40db83b700a6079c24285a9083a23120dbc1e7090a19ea0d6c1e7009e014c242867b0a6a224c0db81ac840b126c48741e7805a079c4df41bf837e1452038c051076e0ce4038834f099100be102802e84e70edc0828101021a181212bc00b0c71067e1398257033d05460948150871b022c411433b8b6214a4174874e85b716c429482e50b721d3c1ad8643073e0e3216bc0b7049106260c4817484ab09a43098797005209120d6c1ad123d07c62fb85bc83cf00b403041ad8026135c1de831d104104ae134844c822b07143d1410d88660e1c18e85f080c7018c27340fd8aca07c2064c0c9030100c608a89cc805b03f40168031092a0b6c22881ac806314a424a867b04aa0d4c3a7402d81fa00b424a83b1099e0f72016c3b10abe03f40188495005a043422e845908b604aa086c92b092a0b5a016c031092a241422d802c80e3125402983390832154c19d4031892a0ec446288a710d201c407f8339066e0434018841d130e24aa031c55709c900b61d88495085a10a433d825b018a018c01681e7001a14cc48242db8b620b5e002839c835b14a42dc85b11232116c1cf867d0bee0b6c3a740fd81fa0d1a095c67d076216fc16b8681025606b445185e309ad0d1e1a38005898a0012340c05102020ba42f88433002a0c74164467d8a6a224c2dc82d90bed079e2af81e303cd107620e83610be200e440a44198a661062081c9190652040a1e4c2e707910cee410806309a60cea305c27b0c15126624c8866863f15a418f467b85c6224a33bc04f0092079423546758af61b042d546478ff60aec3e8446b88d60992322c0391299190e1ad852b10ed04fe0d9813e8523160c270829111e118fe19c83dc8c73003c006802c8c4b0714226462392f2210a0d7c1b3035e078c02545af8af616bc46989348c3b05bc315461982d20d0c27b419d80ea0672078c0f105f5182e0e78219063d181e04181f2805b00c401683e4836706cc13145f1886621c4216459b8926125c006859a8bcb086447245e3870e10ca2f0c195055502460c880908b9723cc2d6431f90d61652189c35b0d1a10c217fc2ff0d150c36287830c851b0a3446781a30a2e146405f830d10f60c4c0b582f30212014418f45b7800a13321c6c4f90d1a0e32235c32502e9111e24d82e50b790e3e25f84471271032617280c886070e3c0f280c708d5032606280d9009e126c181835d01910e3e298816f071e0d7427c45b58b5e16ac156851b0611161e2c0858710ad16ce005800f001a1a1213ac2b313d9067e1398274817b02f40cf45a98772)) (q (ReplayFast.packedGroup 6 0x23bc09fc69d027d0af6246876a81e30afc07841f7893a07da14fc2d305aa002a009c01301fe0042009c17901fe004a10fc21f039e03da0c0c2bb03010a5e08182778182157a139c0e505b9080e101827284571f9c03c801f0db9089e0ec820082770a7c09d80ca8433148c15e85ac8407007c2c541e184ae16f20efc107061d047e0a680cb0abd015610c8054805b00b408f40638aea018a086c01f0219067e2b3819e8393007c1ba41118ac204420b1c5690c15052e2b586068093012433b41478bce09da09fc5730b4900862328020822b15a40b1410f83ba089a081c3b31301032e1d981028183077c06540498182012204ec09d0091031e063804880df01bc024407780ee0122081c3b50091032e0f080488027004c06540118022032a051c0110145032606487f081d308e43c640db83ca157a067c0e501b606f2052c64710ad003600686f880f3161c37e87e6801b144403a83430a1e01e4052835b09d203a400683b7090210b40e480db09690036006814b019d03a6052835b0a2201d41a1850f021e121c32d40a5814a144403a8146819f005448f40a58a2201d41a34089898e04ba03cc51100c20d0c02b807900920224067407987620d74081406181d20bac1a180bf003e144428685c300c2120403a84870906002c0b7813f084a0d7427481e5025a18ac113873d04ce1d3408a88550f7a1f4c1018049014a01e2101c203026208aa08ac0e900c2121c2418343017e144403a800b027e0d740f2816f09d218ac3a6850f025a258c133873d044e109400f84810b8a0bac28689cf0b8611cc174884f0f761f443fd8469014a01e402482030262045414b413f85de27142184061827e01844df42a580160a9442c4061827e0182177c0d90c7621da174c4fb06ba13b40f2826504c60ab413385ae827f0d0c05f851107622464218835d09da0794131873d030d03a61a180bf0a22082c07481bd01d610b41db8859068602fc07481bd01d6007c286850f12c617cc07284b681d30d0c05f81c103ca144428681d505d201241d680e9077e04fa175c343017e1444287869b05de06f427682eb086607041df804885d70d0c05f850f0d3606f40eb81b3119a0bac00542ef861a0c52175c1d70d1a157a174c1d50d1a0d6c21980e1018e00f4190804883cb078c0f2408b84ce022a16ec4b7097a123c0e44155909e15fc45b801f1065015602a815485b710d44c4421d81ea21320fcc21d0eee1e9c11687c08323039c0c881f905410a4e38a829310910a6649186330a321ad214bc1cf0576174c46342958ce21662149c589106d0a46470833911d1088e1ee83e1020e1284253838909e10876111821d0f550a3e1a48614851b01e402442738fba1f842c6883084d726343c8425b8a3a15f212cc4050f15076e26d88e683b307640ed804882b7152c2a4850102b6138a12bc48f0922002a0d7c5470a960a42096c1af036604b40f2c1e500910956114855e849f1b1435982f6846f13cc1c584f6846313cc27c837106bd08a61dd83b90091089e16e847c840b0b94171800a83ef127c00541e78a66002a0eac62904b601220e0c3bd115106f60b8834c82db002c0a5816d0a5a06f200cc01910521e2c1f9880a80fb015c0e0878b00fa0ebc020880a80fb07043c58057101601f402041c180ae00641d7807c817b23244c8407d8abe1b8c05e81c080af01f43c580571035051e0ea881b00c21ffc0a3881083ab075403087ff07fa051c40041d590160fa41fb82951051074e295852d0015070e167800a838315740ec899307c106de1df83bd009106b628e884c817702ec218419d903610fc41a419b90a619d442a40958bda19fa026c09505720822025c2e900150126026804b0092002a0ccc50d1375060607a822f01a9018e2b482bb0432073c031400b8b660604007800d0016066445883f30ccd06661d7864083030034007800b0d5616cc1ff866682ff1b7c23281950a75059623283ce82bb19a43f381d30fa102f60ea81d900e6264c05e411191660bda086c1fd05fd03762bf87d3003e1f1a02dc11100b61df2064c7fb087e1fb2061c3250f3e097a05ec10707b9022e09881ea810b1f7c41b8841086e2072031c27b08ad0176251801f0951015633080d4808f1f9425987b880431b7c29d80e70345000e00f80030b86008442a884d0ba2174c41f80450ff1008600f80030b86170414c824e8007000c0108853008e206c02283fa808f214c022845b003e112c31b82590ae20a1c06e81a280430084001884f008a26c441e4021800601542408047008a0082023c04702cd0156030836d0006015402e856500c61eca02ec47300c601741ac406388b60ec414b80bd0b460cac19489610ae2132c0d188f707b226cc05f81d90115017600f805d02ca160c28e8781043e248202ec62304621e04114878480ab007c4a940478bde1154177400380062134427805d00aa2062001c473003e27ec001885710a619e43e887fb03fe089436986b306da120411382f68007000c00f858b00ba11cc4fd8063103621543e787f90fca011c0e986d30da21b5c32c86610ca6183c04285f5090220a4289878a810b1f3c0e987f9003e08844fd84bf089e099c3dc824506ee15ac23481ed00520552031c05d08e6007c4fd8063089e17d42408071008e1b4c33086b30ade158c22f87d880c7) (ReplayFast.packedGroup 6 0x401683150cae22bc2c082710ad2163c0e8821d0b86213439b878900461c5c2ca8035046a1004040818506d2101c4cb4035807e22bc38b81850ad21604138859506d2007418a803505a500fe00082710ad2195c47f836b1099000601683150ca6195c457858104e215a42c781d10b861c5c2ca893d04fa0da400083c1007e110c02088ff03e6006c301861b0c5e194405680868083000445785690b0209c4016858f0b86165421a865703a2010407a85c5075e0f3c03d81ef12de1e82020c03f0ca622bc2b48271005a163c2e1893d0b0209f42ca871706d20c54221801d0c3619440d0840f0c7a180c3178001078210d432b81d10cd604cc011830303de01ec043890b0082203a01fc001078222bc2b4858104e200b42c785c30b2a1c5c1b4827d062a195c0328085003a00fc11986f9128212ac4cb403f80ca021412181e90b1e22bc01685c30e2e13ec2b4858104e2165421a803f04fa24f432980b680cb163c457802d0b861c5c27d85690b0209c42ca843500020f0432b81d1106a0cec4c2403f8b8603d42e289fb106a27241db8340800322bc2b4858104e200b42c785c30b2a10d449e83150ca6195c0e8803f00021c1442a883510360c440cf883f0c9601942e283b7090210b43c580af0342052a032c8af062a0004382802d0b1e170c40d819f0c9618c42c082a310aa00fc2b482710b2a1c5c329865703a2008c03481f3078601fc032866b00ce091a000c03f115e00b42c785c30b0209f42b48271127a165432980f5010a000440f8023016f01a406884b10342046c4b2864e80d30074457802d0b1e170c38b85690b0209c42ca836904fa24f418a865303a2180c30d830b0c6a18f4328866b026e068403480b68003021400e80f5115e00b42c785c30e2e15a42c082710b2a0da413e893d062a194c32b81d10546067c30d86310c9618f40d0806503de08cc09b8001016f046c0c14065915e1604151856904e2165438b865303a20f0c03f866b016e03cc03240858ad209c432b81e911fe08cc135406785860b140be82d680cb08f4238834302f900fe45785690b0209c4016858f0b86165438b836904fa24f418a86530cae074420584c30886067440f86f50e4e180c30d861701ea18bc3288023006a23fc0f98235010d00d645785690b0209c42ca84430e2e0da418a865303a20d3416c402d862a194c32b88af0b0209c42b4858f03a2090c00f815f116a1c5c2ca836902b203d4117889510e607bc4a081850c06186c31a862f0ca200d4064808503c20684032803f016e130c191825110220bdc017802c807f00fc15980670479021641984c3103100d632b856903a222bc042815f0b1e22d40ac822f112a1604138859512820c5438b836910e6061401a869701ea12ac1e0899705fe1cdc124850a85ff15a4457858104e2163c0af88b50b2a195c0428159045e250418a81d1112a1c5c1b48873030a12ac1e089970c36194431e86030c5e07bc07a865303c2021c0d0840f0cd6102405581330fd61bcc17b41a18b0209c40e8824709620684033425187ea0562117c22f046a1dea0acc2ff115e15a42c082710b1e057c45a85950e2e0da4382801f106a110c18a884d04fa17fc3fc815905661cec158886d06fa07a412189c909f6094418c888e85ff057c11687f885b30c2c3354159915e163c0af88b5003e1c5c0f4824313921fe427d8653047a056427984f70a5e0c64116825082bf0b6404285ed02be0d1c299841a85b302142f682d904ae221c042865704e215a40e88581115e0d641b681ef00f6007c2c782fe85b3195c138856903a21604457808506b20db40f7807b003e163c16c82ff8856165421a82ff1216201c1f8882485b30b6404285ed0a710db62f6823506da095c3c3877313a10db62f688d713a10dae11a878886b315a413888af03c209b2124c315115e160413885690e2e1654221841906d20c54329858104e215a40e88249069a19aa116c22d0f1509262c084c10a0a09221a7c73b0e0a18821a3c5bb0b720b6412b40858bb6007c45785690b0209c42ca8085105e255c21c4085803e22bc2b4858104e2165421c858f010a090c3aa834704e215a412188af0eaa1bec39885810b2a110c07a83c10e2e0da418a86530cae074443981ef030a186c30b86510c5a0d34335811d100a092420480868493194c3b184dd04910d3620783ab023612c21a3c2350f0909262b68248861706141858132868700fc05b4311888a171c1884315862a1da21a0c1fd04ed0cee03d81f3026216da18ac33b086a0d0418a87570cae09c42b481d103de01ec485875307e21d6a19dc8af06760c421a0c2350e850cee2ea8766862b1da42008742849f093c2c8430f803e129400f885508a2246a186c3c500150c0e4bb87a481d70b344f88355058102ee0db80eb01ce02ec1ae828c804f005401342ff906210fc40b41018202004209fc13f0a8506ce17f81b3085a10c41c4800a85ff031444641e18baa24f20afc5ed0cfe0782043c0870002057a174c5a707de11e402d85b503fd0a762c2852108f61e02100c633053a11bc31981a3027a0ba410081d905d70ca426642e98c6604f423781a307961332171c1d70276157a095c5470aca1e843e787f9109a1f940e282af02550b762dc85bb05c607da0c6c18d04c10b564b684eb0dbd0b4e2218616857f))) (q (q (ReplayFast.packedGroup 6 0xd741de81c10862050c007c00f0659050e429807512322442007c39102d2263c0ca8261072e06ec0074129803e01e409480b5018d04a6211801f00f205c400684f6816b031405f83bd06ba018430c89f1007a0c8400540b1836e0c4c218812f06aa0d740f282c0811f1c143f28847016a02c40474125803e0142039c3dd00e60f8206fc1250311009e0b883ad004d02be094803b125d026600d801d03d5023e1a58345015d01961e980650656132c17a404d91de15141bf804c80df037c008403b81320992004c27b0076073c0044039819600e419583d3011e26b4037825e827306ec0848391001501460288834825f0b340e140958bda02541f681e7068d04ae15c80ea8233095c2fb404d835201340ab40ef85f203bc17e40c9819204644b241278a6207da076c0ed09e9046e0dc81f681f30a4419c8229041a0f92076c35b001502ee0d8815081430b84184409b802a0cd4164409981be004a044c003035d01b613b89fa80bb0b1c0d340558612032a01dc57500a900d6029804f00b900860298535123d001600685b6800705f419f805700fa273c4e98021106a0ec422d8005136610c42148199081a01b44818002804305f403e880b139e015c0ad8035019600ec0c08057004225b201dc057006a032c0ad840b029605f403e884d0f421ee44e7833f0a8e215401f803b008a02243fc81c5013220a409f82bf072a13ec05080f90b45026602b80cb0976157c3c9806e807705f403e840b0296215401f8057006a032c0ad8847068a0d2442687a11016273c382833f0a8e152441f80990736174447686d10daa194c351853f02e613ec07685a3050e10ec20882670fca046c425403582fa01f4426880b006a20fc1cd801500ae273c01d815301e61f3c0ad840b0296211c3d087b90e8a1f9404d80bb0ff207140978269055e1a9c307803105f102ee03e89cf02860a6c05d409b82fa01f401d87450fca157c093884d101600d441f839b002a015c4e781530f9e045c0ad840b0296211c1a2834b0f421ee42a388550136174401f857d028603e427d8724806b00540be807d00ae273c01d8153022e056c205814b108e0d141a587b9008a022401a85df05aa026c3f24089808a015c2e082530b3a008601084c507a500ee0ad807d139e015c01d85c10b3a13ac2d0403b80ae0ebc03e89cf00760114109403b80fa273c0be87b902b600ec02b83af1052157408b840b029600d408f812b0112084a095c17d00fa21343d087f9038a056c205814b108e0d141a587b9139e0cfc02b8855013600fc09f87e5057e0e5427d80a11289022602b85e9079225b414c8177011100d60be87f91052102c0a5884706920d2c03e884d0f42202c3dc89cf00ae151c2a487cf02561f9414c80350d421b4c174812f10aa17a441f412f838a076c0a340358f9e276c4148661006a063c110412b93b61fe413482af06ee197401a403b8aba015c01d8519027216742d189550b82189c0c5812f0282047c09540ed82fa20fc423884d0e0a0cfc02b854d0a8e152401f8099095a16ac36886d50cca1a8c20a874101da05620adc17d00fa056a0acc0cd02b1060612c883e82b7015c4e784650de1052e0be807d109a1e843dc89cf067e015c2a3850d0b2e066444784f10b820cac42a851b099e03e44448465078e088c10940f98c4e24e43fc87e5056a03e43cb414382fa213444485a30b42211c27d85c10bd6096c42a40e38c6600f42d180e7030d026e3fc884d108e1c142a3885504a600fc1d284610da2052c349815a813320fc239847511d620d201ac54f0a8e081c1048143028a026404d803480670f7c071803280970b9c025417d8aca01f44ce413d8322133205dc0570bd619242cf846d0c4d0286195851706f501ce083807280a3200c204878280930314027832504be11ac05d82aa807f06b44234017818a01441d880a1002e079419282651232082c4d98107027a0d840248371007d04f6062825f064a0d5406c80bb0079005e00b8061110207f40b48918802f0ca400a80a1018a013c23581d7002e082c00a804f076224640ba89b307a60e5c1a8893901ce258c1554017802e13340ca818c81430ec4050800507a1028606282df059e0424050820b027a0ec406280a108ba023c06d413d88b204f411f86ba82bf06dc063843081e71ccc3d0821b0f9d02be07980ae81bb03740574035806a0d3a03fc07f006a06020acc03500fe0a3a02ac07f006a01520abc03500fe149a031c07f006a018a02cc07f006a01620a5c07f006a15b206ac03500fe0352099c03511c5046e01a807f0e7d043601a899681e701fc2fc40eb80fe00d443640dd806a01fc30f40d1806a186a064c0350c2d02de01a85fe815f00d42fd40278d7a0dbc01340ad9192242a043c4f9071208c2033c067045502162bd80dc81030ebc244863e80ff1cec38984090e4501a61eb8171054d019e36e858d106d019610083d306560ca4197822680830cdc26b83dd03be0f8201ac7530ed210243a14023801a0c3c0fe885500461fa43d280350f7a07642af885507620edc38e403f824a16da01ac561000208cc016c6b105ed008e006802303c6055c35e80eb059e0d6c3264023894a00d40db802d00ea07940638023060a06ca01ac283039100b61ae81fd131e01d2011c6bd02190006016802300022142011c03f003a) (ReplayFast.packedGroup 6 0xe36986d10d661a4c2b7854b000615943da897b09c101261d78049010211cc019409788ca0ebc08185de811f09a4091408d80760064045c06108ca12ec03889ad010900ee100803b05c602340d182f50b460cac09e4087839e03f2034c2b7025501460348050808714ac02140598a6216fa021c06909e1005614182850179001e27d86f1000e02844298059103625b402282530ff211942d18855007e213400a83af0115005642a88290b8a1e842d181c50116032c09d8061002a1ee423c813f00860e543f289551272052426980868117054c47a890112ba0baa02cc3c100ad001e02b80a90de2211c27d80a1109a214c4b6846510aa27ec1108253082e1b4c32c808b06560bd427d80a90142214c3788465108e25b442a884d13f6088412984170da619643e787f90cc2022c19586d70c1e1b4432986d5007e160c27f850110161ee40fc801f0bca001c0b2807b0b461ee4382826712720bec17c884b03d6071406680c8800f211c27d86f112da21542c184650a0212ac03080cb075e168c08b882904ce24e404b847905f60be4003884b0a7a016404783310705022e1ea83cd00f604ec26685a30f7207e404540a98de2028402288528147012c05140a580c2240a03bc241041d019e03b80670015012e0258533023603e2051c11b03ea16fc44981bf0015028642384fd1099026e04d87ac806f0f7406d8103063a00dc464409b93361ee201dc13b007500d62998034806f00dc30c401188160042049c40b06c50246205835e810f102c1b2405188520142042c42d00a101e6062805080ef125c0284075890e0142038c48100a101be228805080d30d6c028406789260142032c3b700a101861d8805080a715a42c780050891013e2b4827b0b1e00142ca404d939e27da024c9c703fd010e2e9804280831584127403b8402019201ac053013500ae1dc80408043174c10c401f8aea1c1a009c26b0f41003617081dd001a0854009892f0496232c0d8894301be157c266831b00ed004e00681dd05c2084410a84d1029e137c1838016801b0b840ee801f001a00ec12e400d83ba007c170800d002606d426f81b10056097c48b817b0bee122c0278899004100ae00f81dd05c2003400981b502f600ac08d80348057003400f81dd05c2004c0da817b09161492011c3e3108d004e2358175006e004a006c2e103ba007c006816b00450036396800c804701f401182570806077400f82e1015e0904364402383ba007c17080af0d92008c0bd838d131617dc07f88be8047041c0fb80a2801b09740378264800b0014149801f0cf1001600288390a52001401184f100ce13cc0b7883900920b940058387005605ec00682c88093001441c85b10057001441c8067004613cc0b78257017201442bf895e8047001441c80510afe019c011809512be02e2013c97d0591008e00280510afe20e403380230fa2214c3fd80e9116a055427d88bb09b215642a8854905ee1adc35786a310f21e8c026878c80470774170861d002f16ec08c85be801f14e408c85b0801b001400a806702e2021c1188877070a20e418482d1001e06f401383d701ca0034028857f0e020dc434d87bb04ce1fec1c382ad01421f442a881550ec21e8c0a08624801f0014028857f00ce20e405087d110a60c2416887fb044a21dc00a817104620e1c1568385010e15642a8854902020384067800d0ec2050443e82f6801b170425c85d6800b007c03c8005018a00340f280c702e2003c27c862b0e02064c1ad812f03960bca007c005003e01e400680c703ca031405f812900c21af42138327034a00f400580910e41003600f8079016a001600f8079000a0d741de81c1028e10c42bd8855001a2464038400d83820d740074005803e01e40f28005025a097c13181bd02d206dc0d9807512320a940db8109020a10cc18b828c800b005c00f8079005615ec01180050d360a2c1aa806906f2057a002c01f00f2005c006801f00f2005c015857b0046191405281e5015207541898005021e002c08481070091001618981d5036e007c2bd87bd0ffa099c0f285590aa2152404280ab007a039c1468093020e002c0b78265055a179432f865703da04c400240ab82d2065427940a982b200aa011c01f12c6008c1aa85cd10ee114c0af40a5803e00ac2bd8855002e01e405489dd055202941418023016201d42e640a9803e00ac2bd885500f20a043fe82390f1d00ae42980ab0ff603a400f80ab0b92005c03c802b05121a6c145835500d202a2055c017003e01e4141896306aa21dc054c14302bd00ae00b801f00f20794015810f014a06dc054828d01ce030c2f0824d05be03b2054c01f00f2005c0528853013a059a052c87701b20d6c0e5402b8ff61eec1338017003e01e40f280a50fa200ac054800d801a1c02054c0a9003e01e40f28551036e0a3404985e50cc219cc17d80ab0f1902a642985590a9207bc32a865710f219c41b382fb01521e32015c0e70186178412684f2802f007c03c81e502960d6c27784e904ca26ac09c800b002e0544216802b02b315ec187402b8056214a0a8c01f076e06ac2bd82f08297007c03c814b086610bc0db817109ee0eb40de414b803e01e40f2814b0a3615442a4847305de057c21a80750b9a04e4132825f02de099c2cd88610335052e0b48263032a13da0a3c01f00f2)) (q (ReplayFast.packedGroup 6 0x2c00283af001e0244092801501b61d1401a8793040a024c070836f0071000e0028007015e073c0058735019a036404b82f70d72183c35788790d62194c32b80a901ea021400180c504d20ddc30980290115003e1d78005000e02bc0058735019a036417b86af10f2228405485a70576007c05881410a36249c06d80c8800f001404780f5011a003c0038090801f1bfc00580d90099001600b896b0026009400b800f000a09ec005873501b2033417b80e70d6222bc05c811509f6006c092843f01da205c29483c50e020d4c013401b89f610d440f801b021610fc02840138026009400b800f000a09ec005873501ea036406682f701ce00ac35886b90d6610d403288af0cae183c03f80b908fe007400484fb005a0bb2012c017004900b601d8078802f006400b8005001e002c39a830104f6036407382db0245006e428870b0fa604cc3f44017875e002c39a800504f603642af81cd03ca039c0918329086a01ec1ea4013801e0c0400585a700b6001413d873501ea036406682f702461acc00d80d4801b0b8400685290025003e00c8017000a09ec0058735001e00b400580d901ce10fc017881e805b00b40158016805b0094007c00500161cd406c80cd006609b401688af0002045437f800b0fd21f8408d804b00b2003a019c01704da00ae002827b00161cd407a80d9019a0bdc07386b10d5e1ae422188af0cae228430780bb013201d40108040802f005c015896a802f018400b402b8056002c39a80d9019a0bdc358800100ce26da015c065002f002c39a80a507820494002827b01ea036406682f701ce1ac435786b9115e195c00080431142183c04c87e30fd2141c284802100ea014c2af810d039a01ca002c00b073a002c39a80cd01b20bdc35880010faa1fdc4578005002e1f0406387fd00ee002c3fb80d9019a0ebc00a80db0e8a1fd401a87930c2224f41028093086a099c01c4017801601dc0058735019a036417b86b100021bfc3ea400580161cd406680d905ee1ac400087d50fee22bc357887911421bbc07a8125014a1ff43e0800501d2014c3f9806f00ed00561d78015091600da00ac00b014e0172009c00b0c3a005a008c7b90156000437f87e48017004c00580f30f41002e04386f9008a17144fd802b00ae0b2c0ee83af010201bc02482bd002a002c0a7821500d62324231846702c2024c1308793002205e2015c057008a1be42e289fb01a2004c05583af00560284023860900d900ae04083af057a002c0a7829f03a600ac4d780c1042a02741ed816d0066071c05640498596015448181d309a2032c0b88048808b011400c406b9216040c072816b00d5011604f80570dfe0ebc022409f8026034406689a880ab0b2c02a8902812b074413880e2811b0fc404640138026021e04a86f880e303c404f40138026023c20480a280270064009899d00e209b404380d101f6033419980c7839e03d417b80730d621abc4578657114221e405d801d000a03a40204087933a015c06880cd05ee1ac4000808708121bfc3eb40878dfe1de2038c6f900ae01be038806f0066242a028c3c500a1014e05d8053018e03ac1ab80b680830a7402080dc803b006c00e80870dd103ce11d896f0f7103b645784c301da1eba078c401014501fe3f686f500fe1f12041c0830f1503b604f80010fb1039613089ad121501763cc82dd040a049c0724005800a0172001c003032d0036001800c8047001401140178006005a007c003001d03a6002821e8043001401040e7800a0442072c00303e1038e002831e81c3000c32240df800a058a026c0030099036600188b481a3000c2e140cf80062722066c003139d03260018540818f001423b40c580060572061c005024102fe0028412817b001407b40bb800a09f205cc005067902d60028380816700142ad40b1800a107a057c0030fa102ae00188528153000c3fd40a7800617da051c0030f19027e001881c812f000c42740918006215a047c00310190236001882a81170014122408580061f9a021c005115e00042c985d90fa9010600285070882010201dc03b00860c3203cc7f30f920aec06a4077842e1faa004c2bb001101d600280f080e7001413f811101ae048a002c0030009019e03289028007000c37c405180ca019c028808500f2002a022c5df0abe0cdc03940138476004a001c045000500ce04083af006501a605b80d100d203ac31e8207028a04da01dc07900ea0212018c255029a01da001c057000600c400185c1053200ec04584650dbe05fc48a82730541022e12980028113074413780d303dd017e29484f3111e017c3b086cf01760bac060811e8007000c37c404983ba1cb410a403f8b1a02cc13a403d8562044a003c3af0146046c02580c10b7e0cdc04f83e48007006423283af052e0b544fd84650076000c110885500320ebc25d808b079a1614081832b007a001c444850d011e038a003c7b90f161f3c3fc8847000e012401f8089014d00f601d87b90ff209a404b87e480071194046800300320ebc25d83cd11121434081832b01ce00f4047c18b09ee08dc0484003807603cc2328019075e12ec03d83cd0656000c13389390602080c04781230d5e1ef445080488007119400c80970006168a047c56f0aca2672001c20300760c0400c84bb00f603cc27d800300921ef43fe808f0fd1) (q (ReplayFast.packedGroup 4 0x600080030f7200143e781cf000e2154092884d0156002c0fd87f90e0a0364066880b001a20fc00788290aee0ea43d081c5002202e405f80c30d8a1b1c36586590cc202cc351860f0e8e04d413c811d0a8a0bf41bf839901a601a2008c003000e2154000800d107e003c05584fb00be0282007c3af091615e42ef400d80061bb2004c43f0106037a000c0030fca002c3fc87b901560004338884d01b200143e782af0f2e1e82002c003000e21540028003000e215409280ab00161ee406c87e50012206c21f80830129002600180ab001607ec3f287f901b221343dc80010ce200f434f800710aa049438280cd101600bc00480a1108e033c36286bf0cb2198c01f87a1004607142a289690a3e0bf41cc80eb011202da004c0030156002c0fd87f901b221343dc80010ce200f434f800710aa136402f84fb0f420714061854501de0dfc0ab40078032169c001884d00161fe43dc8705015603640668007138e1f3c11081cf00c6035432c8661001219c433788af114202e402780bb004202d405e850701ae0372003c003109a02ac00587f90f721e840e2800f0fca001c338843d055a0032007c003109a002c3fc87b90156000414a400d8016077401840078006004402b40038006026a002c1dd0019000e0028071000a023c0468003000e) (ReplayFast.packedGroup 1 0x1f400580030f721fe411680030016000440d87b901b200143e780ab0ff2001c42a80090249))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398691 : (runProg 6 (evenMask 217) (s2398691,get4 s2398691 0) p2398691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h76 h114 h115 h116 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u120 := (R u116 (R u115 (R u114 Z2674 114) 115) 116)
  have u124 := (R u116 (R u115 (R u114 Z2675 114) 115) 116)
  have u100 := (R u116 (R u115 (R u114 Z2676 114) 115) 116)
  have u84 := (R u116 (R u115 (R u114 Z2677 114) 115) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2398691 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4103 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1320 u122 122),(R u44 Z2239 44),Z3321⟩,⟨Z433,Z1508,Z2409,Z3716⟩,⟨(R u71 Z726 71),Z1622,Z2757,(R Z3931 u120 120)⟩,⟨(R u6 Z1071 6),(R u7 Z1978 7),(R u57 Z3112 57),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4123,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1380,Z2309,Z3384⟩,⟨(R Z521 u76 76),Z1528,Z2429,Z3828⟩,⟨(R u1 Z806 1),(R Z1687 u113 113),Z2814,Z3954⟩,⟨(R u7 Z1124 7),(R (R Z2063 u100 100) u120 120),(R (R Z3207 u122 122) u125 125),(R (R Z4045 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4145,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R Z1427 u76 76) u84 84) u124 124),Z2337,Z3500⟩,⟨Z618,Z1547,(R u57 Z2506 57),Z3874⟩,⟨Z898,Z1855,(R Z2881 u52 52),Z3978⟩,⟨Z1172,Z2117,Z3264,Z4064⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1478 u125 125),Z2365,Z3575⟩,⟨(R u70 Z668 70),Z1573,Z2721,(R Z3905 u84 84)⟩,⟨Z1032,(R Z1901 u69 69),(R u57 Z2947 57),Z3998⟩,⟨(R u121 Z1258 121),(R (R Z2220 u108 108) u123 123),Z3281,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4109 u100 100) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1345,(R u44 Z2243 44),Z3333⟩,⟨Z454,Z1512,Z2413,Z3746⟩,⟨(R u71 Z732 71),Z1632,Z2768,Z3936⟩,⟨(R u70 Z1089 70),(R u71 Z1999 71),(R u57 Z3122 57),(R (R Z4028 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4129 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1385,(R Z2323 u125 125),Z3390⟩,⟨(R u44 Z534 44),Z1532,Z2433,Z3835⟩,⟨(R u65 Z830 65),(R u114 Z1727 114),(R u115 Z2843 115),Z3958⟩,⟨(R u7 Z1130 7),(R u57 Z2076 57),Z3231,Z4049⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4160,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1453,Z2345,Z3514⟩,⟨(R Z627 u69 69),Z1553,(R u116 (R u114 Z2583 114) 116),Z3878⟩,⟨(R Z924 u51 51),Z1866,(R u57 Z2915 57),Z3984⟩,⟨(R (R Z1212 u84 84) u120 120),Z2150,Z3268,Z4069⟩⟩,⟨⟨(R u1 Z386 1),Z1482,Z2369,Z3595⟩,⟨(R u70 Z677 70),Z1579,Z2729,Z3909⟩,⟨Z1039,(R u6 Z1925 6),(R u57 Z2953 57),(R Z4009 u124 124)⟩,⟨Z1269,(R u44 Z2225 44),Z3293,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1371 u123 123),Z2285,Z3341⟩,⟨(R Z469 u76 76),Z1517,Z2418,Z3767⟩,⟨Z775,Z1639,(R u114 Z2786 114),Z3942⟩,⟨(R u70 Z1100 70),(R u71 Z2004 71),Z3179,(R Z4032 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1389,(R Z2327 u125 125),Z3441⟩,⟨Z590,Z1536,Z2465,Z3859⟩,⟨Z845,Z1751,Z2847,Z3963⟩,⟨(R u71 Z1148 71),(R u121 Z2096 121),Z3245,Z4053⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4164 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1459,Z2356,Z3524⟩,⟨(R u6 Z642 6),Z1564,(R u116 (R u115 Z2627 115) 116),Z3882⟩,⟨(R Z945 u84 84),Z1883,(R u57 Z2919 57),Z3990⟩,⟨(R u57 Z1223 57),(R (R Z2167 u108 108) u122 122),Z3272,Z4075⟩⟩,⟨⟨(R u65 Z405 65),Z1488,Z2381,Z3615⟩,⟨(R u7 Z695 7),Z1584,(R (R Z2747 u113 113) u125 125),Z3914⟩,⟨Z1048,(R u70 Z1941 70),(R u57 Z3003 57),Z4014⟩,⟨Z1293,(R u44 Z2231 44),(R (R Z3311 u120 120) u124 124),Z4093⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4119 u120 120),Z35,Z35⟩,Z1376,Z2303,Z3376⟩,⟨Z490,Z1522,Z2422,Z3823⟩,⟨(R u1 Z795 1),(R u65 Z1673 65),(R u114 Z2797 114),(R Z3946 u84 84)⟩,⟨Z1110,Z2023,Z3200,(R (R Z4036 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4139,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1394,Z2332,Z3488⟩,⟨Z609,Z1540,Z2485,Z3864⟩,⟨(R u114 Z878 114),(R u115 Z1789 115),Z2862,(R Z3972 u120 120)⟩,⟨(R u71 Z1155 71),(R u121 Z2104 121),(R (R Z3258 u123 123) u125 125),(R Z4060 u124 124)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1468,Z2360,Z3566⟩,⟨(R u6 Z653 6),Z1569,Z2700,Z3896⟩,⟨Z1004,Z1890,(R u57 Z2925 57),Z3994⟩,⟨(R u121 Z1251 121),Z2196,Z3277,Z4079⟩⟩,⟨⟨Z417,Z1493,Z2394,Z3658⟩,⟨(R u71 Z714 71),Z1609,(R (R Z2752 u113 113) u125 125),Z3920⟩,⟨(R Z1056 u69 69),(R u70 Z1951 70),(R Z3074 u52 52),(R Z4018 u76 76)⟩,⟨Z1312,(R u44 Z2235 44),Z3317,(R Z4099 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4104 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1321 u122 122),(R u44 Z2240 44),Z3325⟩,⟨Z437,Z1509,Z2410,Z3733⟩,⟨(R u71 Z727 71),Z1623,Z2761,(R Z3932 u120 120)⟩,⟨(R u6 Z1073 6),Z1979,(R u57 Z3116 57),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4124,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1381,Z2311,Z3385⟩,⟨(R Z522 u76 76),Z1529,Z2430,Z3829⟩,⟨(R u1 Z811 1),Z1693,Z2815,(R Z3955 u100 100)⟩,⟨(R u7 Z1126 7),(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125),(R Z4046 u84 84)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4146,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1428,Z2339,Z3501⟩,⟨Z619,Z1549,(R (R Z2511 u50 50) u51 51),Z3875⟩,⟨Z900,Z1857,(R Z2884 u52 52),(R Z3979 u76 76)⟩,⟨Z1176,Z2124,Z3265,(R Z4065 u100 100)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1479 u125 125),Z2366,Z3589⟩,⟨(R u70 Z670 70),Z1575,Z2722,(R Z3906 u84 84)⟩,⟨Z1034,(R Z1902 u69 69),(R u57 Z2949 57),Z4000⟩,⟨(R u121 Z1260 121),(R (R Z2221 u108 108) u123 123),Z3282,(R Z4086 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4110 u100 100) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1351,Z2276,Z3335⟩,⟨Z457,Z1513,Z2414,Z3756⟩,⟨Z758,Z1634,(R Z2776 u50 50),Z3937⟩,⟨(R u70 Z1091 70),(R u71 Z2000 71),(R u57 Z3123 57),(R (R Z4029 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1386,Z2324,Z3413⟩,⟨(R u44 Z540 44),Z1533,Z2435,Z3837⟩,⟨(R u65 Z832 65),(R u114 Z1736 114),(R u115 Z2844 115),Z3959⟩,⟨(R u71 Z1142 71),(R u57 Z2081 57),Z3232,Z4050⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4161,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1454,Z2346,Z3517⟩,⟨(R Z628 u69 69),Z1561,(R u114 Z2586 114),Z3879⟩,⟨(R u115 Z937 115),Z1869,(R u57 Z2916 57),Z3985⟩,⟨(R (R Z1214 u84 84) u120 120),Z2161,Z3269,Z4072⟩⟩,⟨⟨(R u65 Z396 65),Z1485,Z2371,Z3596⟩,⟨(R u70 Z679 70),Z1581,Z2730,Z3910⟩,⟨Z1041,Z1926,(R u57 Z2956 57),(R Z4010 u124 124)⟩,⟨Z1290,(R u44 Z2226 44),Z3294,(R Z4090 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1373 u123 123),Z2297,Z3372⟩,⟨Z474,Z1518,Z2419,Z3803⟩,⟨Z781,(R u1 Z1656 1),Z2787,(R Z3943 u76 76)⟩,⟨(R u70 Z1102 70),Z2005,Z3180,(R Z4033 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4136 u120 120),Z161,Z161⟩,Z1390,(R Z2328 u125 125),Z3443⟩,⟨Z596,Z1537,(R Z2482 u108 108),Z3860⟩,⟨Z847,Z1783,(R u115 Z2849 115),Z3964⟩,⟨(R u71 Z1150 71),(R u121 Z2098 121),Z3246,Z4055⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4165 u124 124),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1460,Z2357,Z3534⟩,⟨(R u6 Z644 6),Z1565,(R u116 (R u115 Z2630 115) 116),Z3883⟩,⟨Z952,Z1884,(R u57 Z2920 57),(R Z3991 u100 100)⟩,⟨(R u57 Z1229 57),(R Z2168 u122 122),Z3273,Z4076⟩⟩,⟨⟨(R u65 Z408 65),Z1490,Z2382,Z3616⟩,⟨(R u7 Z700 7),Z1585,(R (R Z2748 u113 113) u125 125),(R Z3916 u100 100)⟩,⟨(R Z1051 u69 69),(R u70 Z1944 70),(R u57 Z3011 57),(R (R Z4015 u76 76) u84 84)⟩,⟨Z1294,(R u44 Z2232 44),(R (R Z3312 u120 120) u124 124),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4120 u124 124),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1377,Z2304,Z3378⟩,⟨Z493,Z1523,Z2424,Z3825⟩,⟨(R u1 Z798 1),(R u65 Z1675 65),Z2806,Z3948⟩,⟨(R u7 Z1116 7),Z2028,Z3204,(R Z4037 u84 84)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4142,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1395,Z2333,Z3491⟩,⟨Z610,Z1541,(R Z2486 u108 108),Z3866⟩,⟨(R u114 Z880 114),(R Z1794 u100 100),Z2863,(R Z3973 u124 124)⟩,⟨(R u71 Z1156 71),(R u121 Z2106 121),(R (R Z3259 u123 123) u125 125),Z4061⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1471,Z2361,Z3570⟩,⟨(R u70 Z661 70),Z1570,Z2703,Z3901⟩,⟨Z1013,Z1892,(R u57 Z2929 57),Z3995⟩,⟨(R u121 Z1252 121),Z2214,Z3278,Z4080⟩⟩,⟨⟨Z421,Z1494,Z2396,Z3677⟩,⟨(R u71 Z717 71),Z1610,Z2753,Z3923⟩,⟨(R u6 Z1063 6),Z1952,(R u57 Z3106 57),(R Z4019 u76 76)⟩,⟨(R Z1317 u122 122),(R u44 Z2236 44),Z3318,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4105 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1322,(R u44 Z2241 44),Z3328⟩,⟨Z440,Z1510,Z2411,Z3735⟩,⟨(R u71 Z729 71),Z1625,Z2762,(R Z3933 u124 124)⟩,⟨(R u6 Z1076 6),(R u71 Z1988 71),(R u57 Z3117 57),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1382,Z2313,Z3386⟩,⟨(R Z525 u76 76),Z1530,Z2431,Z3830⟩,⟨(R u65 Z824 65),Z1694,(R Z2829 u51 51),(R Z3956 u100 100)⟩,⟨(R u7 Z1127 7),(R u57 Z2070 57),(R Z3210 u122 122),(R Z4047 u84 84)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4158 u120 120),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1450,Z2341,Z3510⟩,⟨Z622,Z1550,(R u116 (R u114 Z2579 114) 116),Z3876⟩,⟨Z903,Z1860,(R Z2885 u52 52),(R Z3980 u76 76)⟩,⟨Z1181,(R u44 Z2130 44),Z3266,Z4066⟩⟩,⟨⟨(R u1 Z373 1),(R Z1480 u125 125),Z2367,Z3591⟩,⟨(R u70 Z673 70),Z1576,Z2723,Z3907⟩,⟨Z1035,(R Z1904 u69 69),(R u57 Z2950 57),Z4005⟩,⟨(R u121 Z1261 121),(R Z2222 u123 123),Z3283,(R Z4087 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4111 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1365,Z2280,Z3337⟩,⟨Z466,Z1514,Z2415,Z3758⟩,⟨Z761,Z1637,(R u114 Z2784 114),Z3938⟩,⟨(R u70 Z1093 70),(R u71 Z2002 71),(R u57 Z3124 57),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1387,(R Z2325 u125 125),Z3415⟩,⟨(R u44 Z543 44),Z1534,Z2459,Z3854⟩,⟨(R u65 Z835 65),(R Z1741 u100 100),(R u115 Z2845 115),Z3960⟩,⟨(R u71 Z1144 71),(R u57 Z2083 57),Z3233,(R Z4051 u100 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z4162 u120 120) u124 124),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1456,Z2348,Z3519⟩,⟨(R u6 Z635 6),Z1562,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3880⟩,⟨(R u115 Z939 115),Z1879,(R u57 Z2917 57),Z3986⟩,⟨Z1216,(R (R Z2164 u108 108) u122 122),Z3270,(R Z4073 u120 120)⟩⟩,⟨⟨(R u65 Z399 65),Z1486,Z2372,Z3613⟩,⟨(R u7 Z688 7),Z1582,Z2736,Z3912⟩,⟨Z1043,(R u70 Z1938 70),(R u57 Z3000 57),Z4012⟩,⟨Z1291,(R u44 Z2229 44),Z3300,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4115,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1374 u123 123),Z2299,Z3373⟩,⟨Z480,Z1519,Z2420,Z3806⟩,⟨(R Z786 u76 76),(R u1 Z1659 1),Z2788,(R Z3944 u76 76)⟩,⟨(R u70 Z1103 70),Z2011,Z3181,(R Z4034 u84 84)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4137 u124 124),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1391,Z2329,Z3446⟩,⟨Z599,Z1538,(R Z2483 u108 108),Z3861⟩,⟨Z856,(R u115 Z1784 115),(R u115 Z2850 115),Z3970⟩,⟨(R u71 Z1152 71),(R u121 Z2100 121),Z3247,Z4058⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4166 u124 124),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1462,Z2358,Z3563⟩,⟨(R u6 Z648 6),Z1566,(R u115 Z2639 115),Z3884⟩,⟨(R Z976 u52 52),Z1886,(R u57 Z2922 57),(R Z3992 u100 100)⟩,⟨(R u121 Z1246 121),(R (R Z2169 u108 108) u122 122),Z3275,Z4077⟩⟩,⟨⟨(R u65 Z411 65),Z1491,Z2385,Z3619⟩,⟨(R u7 Z701 7),Z1586,(R Z2749 u113 113),Z3917⟩,⟨(R Z1053 u69 69),(R u70 Z1949 70),(R u57 Z3012 57),(R Z4016 u76 76)⟩,⟨Z1295,(R u44 Z2233 44),(R (R Z3315 u120 120) u124 124),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4121,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1378,Z2306,Z3380⟩,⟨Z516,Z1525,Z2425,Z3826⟩,⟨(R u1 Z802 1),(R u65 Z1679 65),Z2808,Z3950⟩,⟨(R u7 Z1120 7),Z2033,(R (R Z3205 u122 122) u125 125),(R Z4038 u84 84)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4143 u120 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1402,Z2334,Z3495⟩,⟨Z612,Z1543,(R Z2487 u108 108),Z3868⟩,⟨(R u114 Z889 114),(R Z1822 u52 52),Z2875,(R Z3974 u124 124)⟩,⟨Z1158,(R u121 Z2107 121),(R (R Z3260 u123 123) u125 125),Z4062⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1476 u125 125),Z2362,Z3572⟩,⟨(R u70 Z664 70),Z1571,Z2707,Z3902⟩,⟨(R Z1025 u5 5),Z1895,(R u121 Z2944 121),Z3996⟩,⟨(R u121 Z1255 121),(R (R Z2217 u108 108) u123 123),Z3279,Z4081⟩⟩,⟨⟨Z424,Z1499,Z2398,Z3684⟩,⟨(R u71 Z721 71),Z1613,Z2755,Z3924⟩,⟨(R u6 Z1067 6),Z1958,(R u57 Z3110 57),(R (R Z4020 u76 76) u100 100)⟩,⟨(R Z1318 u122 122),(R u44 Z2237 44),Z3319,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4108 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1344,(R u44 Z2242 44),Z3331⟩,⟨Z443,Z1511,Z2412,Z3739⟩,⟨(R u71 Z730 71),Z1626,Z2767,(R Z3934 u124 124)⟩,⟨Z1079,(R u71 Z1997 71),(R u57 Z3118 57),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4128 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1384,Z2320,Z3388⟩,⟨Z528,Z1531,Z2432,Z3832⟩,⟨(R u65 Z826 65),(R u114 Z1725 114),(R Z2832 u51 51),Z3957⟩,⟨(R u7 Z1129 7),(R u57 Z2072 57),Z3211,Z4048⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4159 u124 124),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1451,Z2343,Z3512⟩,⟨Z625,Z1552,(R u116 (R u114 Z2580 114) 116),Z3877⟩,⟨(R Z921 u51 51),Z1863,(R u57 Z2914 57),(R Z3981 u84 84)⟩,⟨Z1191,Z2148,Z3267,Z4068⟩⟩,⟨⟨(R u1 Z377 1),Z1481,Z2368,Z3593⟩,⟨(R u70 Z676 70),Z1578,Z2724,Z3908⟩,⟨Z1037,(R u6 Z1920 6),(R u57 Z2952 57),(R Z4007 u120 120)⟩,⟨Z1263,(R u44 Z2224 44),Z3284,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4112 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1370 u123 123),Z2283,Z3339⟩,⟨(R Z468 u76 76),Z1516,Z2416,Z3763⟩,⟨Z769,Z1638,(R u114 Z2785 114),Z3941⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),Z3158,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1388,(R Z2326 u125 125),Z3417⟩,⟨Z580,Z1535,Z2464,Z3858⟩,⟨(R Z840 u113 113),Z1747,Z2846,Z3961⟩,⟨(R u71 Z1146 71),(R u121 Z2093 121),Z3234,Z4052⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4163 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1457,Z2351,Z3521⟩,⟨(R u6 Z638 6),Z1563,(R u116 (R u115 Z2626 115) 116),Z3881⟩,⟨(R u115 Z942 115),Z1880,(R u57 Z2918 57),Z3988⟩,⟨(R u57 Z1220 57),(R (R Z2166 u108 108) u122 122),Z3271,(R Z4074 u124 124)⟩⟩,⟨⟨(R u65 Z402 65),Z1487,Z2374,Z3614⟩,⟨(R u7 Z694 7),Z1583,Z2742,Z3913⟩,⟨Z1045,(R u70 Z1940 70),(R u57 Z3002 57),Z4013⟩,⟨Z1292,(R u44 Z2230 44),Z3306,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4118,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1375,Z2302,Z3375⟩,⟨Z484,Z1520,Z2421,Z3817⟩,⟨Z792,(R u65 Z1670 65),(R u114 Z2796 114),(R Z3945 u84 84)⟩,⟨Z1105,Z2017,Z3198,(R Z4035 u84 84)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4138,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1393,Z2330,Z3472⟩,⟨(R Z602 u5 5),Z1539,(R Z2484 u108 108),Z3862⟩,⟨(R Z868 u50 50),(R u115 Z1786 115),(R Z2856 u120 120),(R Z3971 u120 120)⟩,⟨(R u71 Z1153 71),(R u121 Z2102 121),Z3257,(R Z4059 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4167,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1466,Z2359,Z3564⟩,⟨(R u6 Z651 6),Z1567,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3886⟩,⟨(R Z977 u52 52),Z1889,(R u57 Z2923 57),Z3993⟩,⟨(R u121 Z1249 121),Z2170,Z3276,(R Z4078 u100 100)⟩⟩,⟨⟨(R u65 Z412 65),Z1492,Z2390,Z3620⟩,⟨(R u7 Z704 7),Z1587,(R (R Z2751 u113 113) u125 125),Z3918⟩,⟨(R Z1054 u69 69),(R u70 Z1950 70),(R u57 Z3015 57),(R Z4017 u76 76)⟩,⟨Z1301,(R u44 Z2234 44),(R (R Z3316 u120 120) u124 124),(R Z4098 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4122,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1379,Z2307,Z3382⟩,⟨Z519,Z1526,Z2427,Z3827⟩,⟨(R u1 Z804 1),(R u65 Z1684 65),Z2809,Z3952⟩,⟨(R u7 Z1122 7),(R (R Z2060 u100 100) u120 120),(R (R Z3206 u122 122) u125 125),(R (R Z4044 u84 84) u120 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4144 u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1426 u76 76) u84 84) u124 124),Z2335,Z3498⟩,⟨Z616,Z1544,(R u57 Z2505 57),Z3873⟩,⟨(R Z892 u84 84),Z1852,(R Z2880 u52 52),Z3976⟩,⟨Z1170,(R u121 Z2109 121),(R (R Z3263 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1477 u125 125),Z2363,Z3574⟩,⟨(R u70 Z667 70),Z1572,Z2719,(R Z3904 u76 76)⟩,⟨(R Z1027 u5 5),(R Z1900 u69 69),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z3997⟩,⟨(R u121 Z1257 121),(R (R Z2219 u108 108) u123 123),Z3280,Z4082⟩⟩,⟨⟨Z431,Z1500,Z2399,Z3690⟩,⟨(R u71 Z723 71),Z1617,Z2756,Z3930⟩,⟨(R u6 Z1069 6),(R u7 Z1968 7),(R u57 Z3111 57),(R Z4021 u76 76)⟩,⟨(R Z1319 u122 122),(R u44 Z2238 44),Z3320,(R Z4102 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398691 ok2398691)
