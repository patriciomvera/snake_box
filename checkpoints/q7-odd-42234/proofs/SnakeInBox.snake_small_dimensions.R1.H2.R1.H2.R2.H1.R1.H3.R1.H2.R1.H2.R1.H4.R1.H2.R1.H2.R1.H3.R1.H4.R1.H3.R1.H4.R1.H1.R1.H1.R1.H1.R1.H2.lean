import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1818810 : Store4 := (node (node (node (node (node (lf 1335443) (lf 846777897163571348) (lf 122610110881991) (lf 8255152189)) (node (lf 10330573028833030774806) (lf 105015911276715) (lf 6376087639) (lf 3440961)) (node (lf 12013838499) (lf 56630687899719) (lf 1071984270166999238) (lf 3449251)) (node (lf 129204361715875) (lf 1695823) (lf 16040943847) (lf 126456320278586))) (node (node (lf 10134659219) (lf 101717107957927) (lf 5973401625) (lf 3187075)) (node (lf 1269787) (lf 103916399665309) (lf 6913040483) (lf 3539285)) (node (lf 125906229469349) (lf 1646665) (lf 15638257893) (lf 1753174)) (node (lf 8707709976289488486564) (lf 14027440328) (lf 974965) (lf 128657222615126))) (node (node (lf 117108525703317) (lf 3825655849) (lf 977398781112287384) (lf 3408153)) (node (lf 10805813403) (lf 4228259873) (lf 1603340847951945826) (lf 3514795)) (node (lf 127005875364007) (lf 119310502109321) (lf 131407546245347) (lf 98967321215016)) (node (lf 97318524526761) (lf 1744981) (lf 2056403) (lf 97318524526761))) (node (node (lf 100615985504407) (lf 12416622745) (lf 9224371956933029675162) (lf 3424565)) (node (lf 12819112095) (lf 112713432342723) (lf 1062975421309026468) (lf 3441003)) (node (lf 128105521160357) (lf 129207314800843) (lf 1941613) (lf 125356405981236)) (node (lf 6863008549520194945170) (lf 990910679573217476) (lf 1908921) (lf 6863008549520194945170)))) (node (node (node (lf 11275534473) (lf 1499191) (lf 122609976631447) (lf 1711434936395464764)) (node (lf 119307280507029) (lf 7010609527555859234970) (lf 122610245099679) (lf 3547567)) (node (lf 15235080355) (lf 118211393167559) (lf 1071983720075411622) (lf 3441021)) (node (lf 1053937981860438178) (lf 16040730831) (lf 16040943791) (lf 119860189937736))) (node (node (lf 10403111059) (lf 101717107859607) (lf 48933972287513) (lf 3449251)) (node (lf 120407194837147) (lf 103915929829532) (lf 15772459235) (lf 3473751)) (node (lf 1026919682362613922) (lf 1477237858288345158) (lf 15638257833) (lf 1917034)) (node (lf 12819243183) (lf 6107603027) (lf 958515) (lf 126459138850916))) (node (node (lf 954848893111279762) (lf 3825639449) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 10805813397) (lf 1441185969377509408) (lf 130307766132963) (lf 3424613)) (node (lf 1035927981531652258) (lf 8560226109437932765320) (lf 138004616011979) (lf 116559507521576)) (node (lf 3691421747) (lf 1531287650886656082) (lf 1728691) (lf 3691421747))) (node (node (lf 118208171532435) (lf 34638710399019) (lf 1810525) (lf 3359031)) (node (lf 14966579355) (lf 125907840311491) (lf 108203214782563847118798918) (lf 3408241)) (node (lf 8560081976655523119240) (lf 1053962173398212802) (lf 893029) (lf 109963377180726)) (node (lf 11363716799950966136882) (lf 990910679573102740) (lf 1007723) (lf 11363716799950966136882)))) (node (node (node (lf 1679517) (lf 34638307581975) (lf 972895731106496662) (lf 2056431)) (node (lf 119307280490633) (lf 9224218816401005428890) (lf 14967038111) (lf 3424585)) (node (lf 95119098552483) (lf 127007486173379) (lf 57731273498665) (lf 3383707)) (node (lf 12684992683) (lf 14966972615) (lf 7449976913) (lf 117661971955796))) (node (node (lf 14161240211) (lf 855785096552530070) (lf 119311441764505) (lf 3383707)) (node (lf 102815008776339) (lf 105015911309487) (lf 15504007363) (lf 3391835)) (node (lf 100616656707747) (lf 128106595147973) (lf 128108474212521) (lf 102264782405656)) (node (lf 16040452267) (lf 14295916739) (lf 1007715) (lf 16040452267))) (node (node (lf 30238650343447) (lf 101717107974313) (lf 138003676373211) (lf 3408169)) (node (lf 14832345237) (lf 14161584323) (lf 125909316706469) (lf 3359079)) (node (lf 1333122667527872550) (lf 1663051) (lf 131407411765419) (lf 126455112319016)) (node (lf 12550840499) (lf 119311307530389) (lf 958517) (lf 12550840499))) (node (node (lf 963857191877664914) (lf 94905178124558541550665770) (lf 761941) (lf 3506487)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 108203214782563297027211302) (lf 3506545)) (node (lf 1400875) (lf 15906480331) (lf 130307833233580) (lf 125356540198966)) (node (lf 101716973740197) (lf 103367511432038939215151174) (lf 8255135803) (lf 101716973740197)))) (node (node (node (lf 1433759) (lf 93696104730989123407855638) (lf 5973401685) (lf 1958079)) (node (lf 7969822190145161576596) (lf 499771) (lf 1585318752055590944) (lf 3391829)) (node (lf 125905692565667) (lf 1035941177416278210) (lf 7047258185) (lf 1490998)) (node (lf 15906250925) (lf 1712209) (lf 1657385143260479568) (lf 128657088397396))) (node (node (lf 99516339626131) (lf 1515577) (lf 14564368585) (lf 3162391)) (node (lf 837756402579759250) (lf 12819325087) (lf 8634112179769926238370) (lf 3408225)) (node (lf 127005875314855) (lf 128106595147913) (lf 61030076801099) (lf 119856968712216)) (node (lf 8781505959783715651750) (lf 14430134419) (lf 811059) (lf 8781505959783715651750))) (node (node (lf 1252047979033116695) (lf 12416639145) (lf 122610245066907) (lf 3522857)) (node (lf 2214846491) (lf 15235342531) (lf 130307497435301) (lf 3506535)) (node (lf 101716168335525) (lf 129206375243971) (lf 8781713157805590528170) (lf 109963242962996)) (node (lf 12282388643) (lf 121510599237829) (lf 7986798679) (lf 12282388643))) (node (node (lf 1253401) (lf 105016045559979) (lf 121510666338460) (lf 3391803)) (node (lf 10805821592) (lf 1026937276696404162) (lf 128108608413863) (lf 3424627)) (node (lf 102815948431523) (lf 14832738501) (lf 7449960551) (lf 116560715481146)) (node (lf 103916265447573) (lf 103367511432038939215052822) (lf 16846250203) (lf 103916265447573))))) (node (node (node (node (lf 1597587) (lf 828761849185206420) (lf 122610110881943) (lf 7852630077)) (node (lf 10330573028833030774806) (lf 105015911276699) (lf 6376087631) (lf 3473729)) (node (lf 15235063971) (lf 1468220762757857351) (lf 1071984270166999206) (lf 3375485)) (node (lf 129205167055019) (lf 14027448523) (lf 131407411994831) (lf 128655343566906))) (node (node (lf 10403094675) (lf 101717107957911) (lf 48934106505241) (lf 3219847)) (node (lf 155035032076315) (lf 103916332548268) (lf 7181475939) (lf 3359063)) (node (lf 125906229502117) (lf 12101532535098593321030) (lf 128108608659657) (lf 1785946)) (node (lf 3288719403) (lf 14027423944) (lf 1007733) (lf 125358956118106))) (node (node (lf 117110136316053) (lf 3825655833) (lf 1794139) (lf 3424537)) (node (lf 10537361557) (lf 1441185969646010416) (lf 1603345245998456930) (lf 3539297)) (node (lf 819750800968704162) (lf 128106595131529) (lf 131407546245323) (lf 100066832859176)) (node (lf 11879694508) (lf 12544308438262711230546) (lf 2056371) (lf 11879694508))) (node (node (lf 118208171548823) (lf 12416524441) (lf 9224371956933029609626) (lf 3473717)) (node (lf 14966595743) (lf 117111478853827) (lf 1062977070777794724) (lf 3457387)) (node (lf 128104447385737) (lf 129207314768067) (lf 7315742821) (lf 126455917625396)) (node (lf 1482805) (lf 990910679573217428) (lf 1777849) (lf 1482805)))) (node (node (node (lf 13423018121) (lf 31339772796951) (lf 122609976533143) (lf 1711434935858593852)) (node (lf 101715094462601) (lf 9224227824150620029098) (lf 14967070927) (lf 3227975)) (node (lf 12013887651) (lf 127007486189767) (lf 1908841) (lf 3473789)) (node (lf 1053944579064422562) (lf 13893198023) (lf 16040911055) (lf 125357748158536))) (node (node (lf 12013723795) (lf 105015642841239) (lf 5973286937) (lf 3482023)) (node (lf 102814874558611) (lf 1564735) (lf 15369789635) (lf 3490135)) (node (lf 1026919682631049378) (lf 12101532535098593321030) (lf 128108608430249) (lf 92369177608216)) (node (lf 16040468655) (lf 6107619411) (lf 1007735) (lf 128658162139236))) (node (node (lf 954862087250813074) (lf 31339638497305) (lf 104576584825607806998102042) (lf 3195163)) (node (lf 12684894365) (lf 1441184869865881632) (lf 128108474425541) (lf 3457381)) (node (lf 1384489) (lf 8560262138234951729288) (lf 130307900137643) (lf 117659019165736)) (node (lf 3959857203) (lf 1531287651155091538) (lf 137454121795762) (lf 3959857203))) (node (node (lf 118209782145171) (lf 34638710399003) (lf 6241869909) (lf 3408183)) (node (lf 12819095703) (lf 125908377182403) (lf 108203214782563847118798886) (lf 3441009)) (node (lf 8560118005452542083208) (lf 14027432139) (lf 130307900350669) (lf 116560447045686)) (node (lf 1387172460663054386) (lf 1761367) (lf 1007707) (lf 1387172460663054386)))) (node (node (node (lf 1679533) (lf 65425170161687) (lf 999917878962077846) (lf 2056415)) (node (lf 119307817394313) (lf 9224227823600260169882) (lf 1004422578034032798) (lf 3457353)) (node (lf 99517145063587) (lf 127008023044291) (lf 7047274569) (lf 1245208)) (node (lf 15906218155) (lf 16040714439) (lf 7449944145) (lf 119860995244116))) (node (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 14564384969) (lf 3211535)) (node (lf 120407194820755) (lf 105015911309471) (lf 15504007331) (lf 3440987)) (node (lf 127004935774371) (lf 110514274869385) (lf 15638012073) (lf 109961363914776)) (node (lf 12819226791) (lf 14295916691) (lf 1007699) (lf 12819226791))) (node (node (lf 47832447000599) (lf 101717107974297) (lf 122610379350171) (lf 3424553)) (node (lf 14832607389) (lf 15235326147) (lf 130307766132933) (lf 3408231)) (node (lf 1333122668064743462) (lf 120410416455883) (lf 129207851638955) (lf 128654135607336)) (node (lf 12148170915) (lf 121510330785989) (lf 7852564565) (lf 12148170915))) (node (node (lf 963870386017198226) (lf 94905178124558541550665754) (lf 121510733455565) (lf 3522871)) (node (lf 1318945) (lf 125908377247941) (lf 131407277777123) (lf 3539313)) (node (lf 163834346455083) (lf 14027432133) (lf 130307833036972) (lf 126456051843126)) (node (lf 101716973740181) (lf 103366625961301253300994070) (lf 2056427) (lf 101716973740181)))) (node (node (node (lf 1695903) (lf 93696104703966975552176150) (lf 48934106603593) (lf 1827007)) (node (lf 7969822186296669536392) (lf 4094124085) (lf 1585318751787155488) (lf 3424597)) (node (lf 125906229436579) (lf 1035945575462789314) (lf 7047258153) (lf 1523770)) (node (lf 12684992677) (lf 663631) (lf 1657385143260479536) (lf 119861129461846))) (node (node (lf 117108525670547) (lf 3825655861) (lf 119311307448473) (lf 3211543)) (node (lf 981871590655615122) (lf 12819292335) (lf 1876069) (lf 3440993)) (node (lf 100617059360931) (lf 119311039013061) (lf 109412288176133265261609034) (lf 125354526933016)) (node (lf 1450033) (lf 14698569923) (lf 679987) (lf 1450033))) (node (node (lf 87421443301523) (lf 12416639129) (lf 122610245001371) (lf 3260715)) (node (lf 2080595991) (lf 14161633475) (lf 1062977070778040516) (lf 3539303)) (node (lf 128104447402149) (lf 129207314784459) (lf 9224444023324234301610) (lf 116560312827956)) (node (lf 12282388627) (lf 121510599237781) (lf 7986798647) (lf 12282388627))) (node (node (lf 31338296188951) (lf 105016045559963) (lf 121510666272924) (lf 3522875)) (node (lf 10805805208) (lf 1026937276964839618) (lf 131407143526567) (lf 3473779)) (node (lf 129204227498147) (lf 15906480325) (lf 7449960527) (lf 117660227125306)) (node (lf 101716973625493) (lf 122610110882003) (lf 16846250171) (lf 101716973625493))))) (node (node (node (node (lf 1597603) (lf 846776247694688404) (lf 119311441649815) (lf 1711434936395595868)) (node (lf 1261056277933719577) (lf 105015911211163) (lf 122610245099727) (lf 3506497)) (node (lf 11476983971) (lf 118210990497987) (lf 1044962122311188646) (lf 3391869)) (node (lf 129205167022243) (lf 14027448519) (lf 131407411994799) (lf 116561655005256))) (node (node (lf 12013707411) (lf 105015777091751) (lf 5973385289) (lf 3252619)) (node (lf 155037179559963) (lf 103916332548252) (lf 7181492323) (lf 3408215)) (node (lf 810742502202319010) (lf 1477229061658452038) (lf 128108608659625) (lf 1867876)) (node (lf 11879702699) (lf 1728595) (lf 958563) (lf 126458467762266))) (node (node (lf 117110136348821) (lf 31339772715033) (lf 52233044189259) (lf 3473689)) (node (lf 12684861595) (lf 1441185969646010400) (lf 1603345246266892386) (lf 3375461)) (node (lf 1035923583082487970) (lf 8560262142083443769540) (lf 131407546245291) (lf 102265856147496)) (node (lf 11879694504) (lf 1531274456747122770) (lf 1859795) (lf 11879694504))) (node (node (lf 118209782161559) (lf 833265998702641304) (lf 9224362949183415074970) (lf 3506485)) (node (lf 10671579287) (lf 125907571876035) (lf 1892455) (lf 3285391)) (node (lf 6789194545579406164104) (lf 981897982156300482) (lf 893035) (lf 128654940913716)) (node (lf 1387141674337476658) (lf 972894631594852500) (lf 15638143161) (lf 1387141674337476658)))) (node (node (node (lf 13423149193) (lf 31339772698647) (lf 999917878962176198) (lf 14020074998952721350716)) (node (lf 119307280507017) (lf 9224227824150620029082) (lf 14967070879) (lf 3375433)) (node (lf 15235113123) (lf 127008023060679) (lf 7047274597) (lf 3506557)) (node (lf 11879686315) (lf 14966972619) (lf 16040911023) (lf 126457259802696))) (node (node (lf 14161207443) (lf 105015642742935) (lf 119311441764553) (lf 3514795)) (node (lf 120407060603027) (lf 4228341815) (lf 15369789603) (lf 3539287)) (node (lf 1368103) (lf 1477237858288402505) (lf 15638241481) (lf 98966247473176)) (node (lf 11745452199) (lf 14430150867) (lf 974931) (lf 128658296356966))) (node (node (lf 954862087519248530) (lf 3825541145) (lf 122610379350227) (lf 3277083)) (node (lf 14832378013) (lf 13356277955) (lf 128108474425509) (lf 3506533)) (node (lf 1333096279248805926) (lf 8560262142083443769480) (lf 131407411962059) (lf 119858042454056)) (node (lf 3959873587) (lf 1531287651155116117) (lf 958565) (lf 3959873587))) (node (node (lf 118209782210711) (lf 67624059232283) (lf 761947) (lf 3424567)) (node (lf 14966579351) (lf 117111747322053) (lf 108203214755541699262988326) (lf 3457393)) (node (lf 8560118009301034123400) (lf 13758980293) (lf 130307900350637) (lf 117659958689846)) (node (lf 1387172460931489842) (lf 47834326425623) (lf 1007675) (lf 1387172460931489842)))) (node (node (node (lf 13691617436) (lf 93694038668630720082395158) (lf 999917328870719638) (lf 2056383)) (node (lf 6789122479188201341064) (lf 1548349) (lf 1585318752055656528) (lf 3490121)) (node (lf 125905424130211) (lf 127008023109831) (lf 7047274537) (lf 1376296)) (node (lf 11879686309) (lf 16040845519) (lf 7449747505) (lf 125358553464916))) (node (node (lf 99516071190675) (lf 855785096552431766) (lf 119311441666201) (lf 3244303)) (node (lf 120409073901723) (lf 12819325111) (lf 15772442819) (lf 3490139)) (node (lf 100617059377319) (lf 128107668906183) (lf 1049465172316979368) (lf 116558433779736)) (node (lf 16040452263) (lf 14698602707) (lf 1007667) (lf 16040452263))) (node (node (lf 1252030385236410391) (lf 12416639157) (lf 121510733439179) (lf 3457321)) (node (lf 8117414157133615939732) (lf 13624729795) (lf 130307766132901) (lf 3424615)) (node (lf 10920940896786848227366) (lf 129206509478091) (lf 9224444023324234498250) (lf 100067638165556)) (node (lf 12148170899) (lf 121510330785941) (lf 7852564533) (lf 12148170899))) (node (node (lf 963870386419859607) (lf 94905178115550791936065562) (lf 121510733455517) (lf 3178809)) (node (lf 270361) (lf 954875284611965122) (lf 128108608643239) (lf 3359091)) (node (lf 102816082665643) (lf 14832771277) (lf 130307430383788) (lf 128655075131446)) (node (lf 103915996995733) (lf 103367511432038939215151126) (lf 2056411) (lf 103915996995733)))) (node (node (node (lf 1695919) (lf 93696104730989123407757334) (lf 48934106603545) (lf 16040845503)) (node (lf 7969822190145161576584) (lf 499765) (lf 1585317652275527712) (lf 3473749)) (node (lf 99517413531813) (lf 1035945575865450695) (lf 57731139051561) (lf 1638472)) (node (lf 15906218149) (lf 663625) (lf 1657385142991847472) (lf 125358687682646))) (node (node (lf 117110136283283) (lf 31339772813353) (lf 14564368537) (lf 3277079)) (node (lf 981886983818403986) (lf 12819292319) (lf 13134604257418583777378) (lf 3473761)) (node (lf 127005338427555) (lf 128107132035269) (lf 109412288176133265261609002) (lf 126454038577176)) (node (lf 401455) (lf 14698569875) (lf 111830139851395718072385586) (lf 401455))) (node (node (lf 100615582834835) (lf 101716973658265) (lf 9224371956933029675210) (lf 3375413)) (node (lf 10805829787) (lf 15235375299) (lf 1062977070778040484) (lf 3359083)) (node (lf 101716168335497) (lf 120410416439491) (lf 9224435015574619766954) (lf 117659824472116)) (node (lf 12550824099) (lf 119311307415701) (lf 7986667575) (lf 12550824099))) (node (node (lf 48930482233367) (lf 103916399648923) (lf 121510263619740) (lf 3375425)) (node (lf 11208532131) (lf 1026937276964864197) (lf 127008828350631) (lf 3506547)) (node (lf 129205167038635) (lf 15906611405) (lf 7449960495) (lf 119859250413626)) (node (lf 103915996881045) (lf 119311441748167) (lf 16846119099) (lf 103915996881045))))) (node (node (node (node (lf 13020446866) (lf 846777897163456660) (lf 122609976631495) (lf 1711434936395595836)) (node (lf 101715094462613) (lf 102816351084699) (lf 14967070935) (lf 3522881)) (node (lf 12013854883) (lf 127007083520195) (lf 1071984270166769830) (lf 3416479)) (node (lf 837765199746654370) (lf 14966989007) (lf 16040943823) (lf 117661166649416))) (node (node (lf 14161191059) (lf 105015777091735) (lf 5973385241) (lf 3416479)) (node (lf 102815008792731) (lf 103916332482716) (lf 15504023779) (lf 3424599)) (node (lf 1026915284316102818) (lf 1477237857751474246) (lf 15638257865) (lf 1884262)) (node (lf 11879702695) (lf 5839167571) (lf 958547) (lf 128657491050586))) (node (node (lf 810733705035423890) (lf 3825639465) (lf 104576584825608357357961290) (lf 3490073)) (node (lf 14832345243) (lf 1441185969645944864) (lf 1603345246266916965) (lf 3391845)) (node (lf 1035927981531660455) (lf 7969930299079227113608) (lf 130307900334283) (lf 109962437656616)) (node (lf 1466419) (lf 12544308438262711230546) (lf 1859763) (lf 1466419))) (node (node (lf 100615985488019) (lf 1531963) (lf 9224371956382669815962) (lf 3522869)) (node (lf 12819095707) (lf 117111747289283) (lf 61029808136231) (lf 3375473)) (node (lf 8560118009301034123428) (lf 1053955576194228418) (lf 7315742821) (lf 102266795671606)) (node (lf 11363716799950966136882) (lf 990909030104334484) (lf 15571026104) (lf 11363716799950966136882)))) (node (node (node (lf 1417373) (lf 65424767508503) (lf 999917878962176150) (lf 1711431637323710524)) (node (lf 101715094446217) (lf 9224227824150619963546) (lf 14967038159) (lf 3408201)) (node (lf 8338730055520019054755) (lf 118211393151171) (lf 57731273498697) (lf 3539325)) (node (lf 11611234469) (lf 16040714443) (lf 1076488969238724782) (lf 128656283091016))) (node (node (lf 12013756563) (lf 855785096552530086) (lf 14564384981) (lf 3547567)) (node (lf 120409073885339) (lf 4228309039) (lf 15772475619) (lf 3359067)) (node (lf 56628540153895) (lf 119310502125765) (lf 15638241449) (lf 100065759117336)) (node (lf 12819226795) (lf 14698586323) (lf 974899) (lf 12819226795))) (node (node (lf 1237015) (lf 11511025036863824265240) (lf 122610379350219) (lf 3375401)) (node (lf 12684861589) (lf 13624713411) (lf 130307497681093) (lf 3539301)) (node (lf 10920940896786848227366) (lf 8560262142083443753096) (lf 131407411962027) (lf 125355600674856)) (node (lf 12282405043) (lf 119311307530437) (lf 958549) (lf 12282405043))) (node (node (lf 819742003801809042) (lf 67624193450011) (lf 6241869909) (lf 3473719)) (node (lf 14966841503) (lf 125907840344261) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 8560118009301034107016) (lf 14832738507) (lf 130307833233612) (lf 119858981978166)) (node (lf 1387172460931514421) (lf 52232641372183) (lf 8255266875) (lf 1387172460931514421)))) (node (node (node (lf 148439304618014) (lf 93696104730989123407855654) (lf 1777753) (lf 1958111)) (node (lf 7969714099905612644488) (lf 4094124085) (lf 1585318752055656480) (lf 3375445)) (node (lf 99517413499043) (lf 963883583378350274) (lf 57731273269289) (lf 1474612)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 7315726417) (lf 126458065109076))) (node (node (lf 117108257235091) (lf 855784546461073558) (lf 14564384921) (lf 3260687)) (node (lf 120409073868947) (lf 12819325103) (lf 15772442787) (lf 3375457)) (node (lf 127005338443943) (lf 119310502125705) (lf 1925227) (lf 117657945423896)) (node (lf 16040583343) (lf 14430134467) (lf 811091) (lf 16040583343))) (node (node (lf 1252047979033067543) (lf 101717107875993) (lf 121510733373595) (lf 3506473)) (node (lf 1302559) (lf 14161600707) (lf 128108474179749) (lf 3457383)) (node (lf 1333122668064800809) (lf 120410282221763) (lf 9224444023324234498218) (lf 102266661453876)) (node (lf 12550856883) (lf 117112149942421) (lf 7852433461) (lf 12550856883))) (node (node (lf 963870386419851410) (lf 105016045559987) (lf 121510666338508) (lf 3359035)) (node (lf 10805821596) (lf 1026932878649893058) (lf 131407277777063) (lf 3391859)) (node (lf 129204361732267) (lf 15906513101) (lf 1957999) (lf 109963645616186)) (node (lf 99517816152213) (lf 103367511405016791359471638) (lf 2056379) (lf 99517816152213)))) (node (node (node (lf 13825851550) (lf 93696104730988573316399126) (lf 5973401673) (lf 137454927200446)) (node (lf 7969822190145161560200) (lf 103916399665325) (lf 1859683) (lf 3490133)) (node (lf 125905692598437) (lf 1035945575865442498) (lf 7047028777) (lf 1736788)) (node (lf 15906349229) (lf 14027440332) (lf 1657384043480219696) (lf 126458199326806))) (node (node (lf 99516339658901) (lf 31339772813337) (lf 14564270233) (lf 3375385)) (node (lf 981886983952621714) (lf 860289795624386718) (lf 13134604257418583777378) (lf 3490145)) (node (lf 127005875298467) (lf 128107668906181) (lf 109412288167125515646877738) (lf 128653061865496)) (node (lf 401449) (lf 8043744303020015894674) (lf 2056419) (lf 401449))) (node (node (lf 118207768879251) (lf 12416622761) (lf 8191345281055680184474) (lf 3391797)) (node (lf 10805829783) (lf 8338874188302428700867) (lf 1044961022799544484) (lf 3391851)) (node (lf 101716168319113) (lf 129206509461699) (lf 9224444022773874507946) (lf 119858847760436)) (node (lf 12550824083) (lf 121510330671253) (lf 1908953) (lf 12550824083))) (node (node (lf 48932092846103) (lf 103916399583387) (lf 1826911) (lf 3408193)) (node (lf 11476967587) (lf 1630279) (lf 131407143297191) (lf 3539315)) (node (lf 102816082649251) (lf 8707854109071898132676) (lf 7449927759) (lf 125356808634426)) (node (lf 846777897163571364) (lf 119311441748119) (lf 8255283261) (lf 846777897163571364))))))
set_option maxRecDepth 524288 in
private def p1818810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7403f841701b6214c32586230c76016431985ab01ea225438a812f108e09bc38d84f1855e13c2423c8950e2a16d42d5812f042e19a4318864f111906f617884da814703d4051842100a61c6402781bd05562284423871691631f1433048478492131e14e88d6837b028c029871901ea108406d804f03790e062638301108e1b620dec8b10472092412687170e2a073c41b88a1025a04e409881350c2a0af415a8727003e1c6c2ec8381053206f431886a30da2131c43688cb119a1c7c21c871d060213b424f85b70b960fc43f688db89021c8a466c5cf08e2233445148d98f8a1a6a465c50d0a261c9438e812110d2080c06782a7032e067c0b7834109c506f633e86b7058e06f400b86330c46192c0528481119523260ce8126898f142c09681390a6614bc393871d0e4a0c0425084ec898313042d284c69163021432186290d0222c2462c1390a0522be0eb82b5115d22c605082c5116222ae14c88aa84d715fc3284213861a1402051c0db0426082402c863b0c46192c05180f5009e2314155826b11421c5c464824911af02140f288bd0c81232606d82130412016431d86230c96028c462826b009e0aac450871700fe079433086290e1202942e88862918b036c109820900b218ec311864b014a028c39080f5009e231446448d581de0e44469c1b3003d23461e2839d0d361274467c6290d75232646482490e2e228430d8829053211b438f83c50b9e233634f86090c5a1c32464c0850c8618a434088c8919711b424b48c985320b12463c46b0e3d231606d82130412016431d86230c96028c07a804f00fe1c8445d88a105321c5c162884d118722f433f48a98a1614cc45448bd8e0e197a45ac50b0e0b0e74196464783d61c5a2bfc7070d8d0f36360864684271c6439080f501b6013c1e688b50e0a084c15782ad0e36028c32586230c6613c600b839b8bee10ac213839b0e3a1c7c1d6883b10520bfc186830508fe121c39387eb0e4615fc2e5846d093e126427888350d6d229e0a981bf0caa229c16447058e321c8446088bd0e0923062ed8727109310ac21388488e0b028412188b1058a19f433f84270c62189c38f86690e0a20a410b84870b52218c39148bf8cd222e6388867c916b1c841e6871901ea013c10888bd1169196e096865b117122f639088bb882e186c20783ad084e1c7a45cc7270a6604bc38a48b5814222d245bc12f0e4d22d60968417048622c4162867f0c4e197c0f2871708561c7432d8727025e1c5444ac53310d90f3638c824301ea036c03c80850c8618a4340889505560b1416482990e36028c32586230c66203c1c081bd002d0f161e285a70799225632186290d761a0432086270cbe120e06d80a1009e22c416281e5055e0ab438b871b014607442fb864b051a188c1508633002e03ec1cd88950936120c39148b38b82103a458c295053a0a6438b871b03a222be2fb828c915b143441848ab856a1c6a454c1530e29229e3158682914b0bcc00a48a3874e0f22450c1cf04aa08c244fc2990c1122763318153113718ac32a465d8b7a197438886f49133121444bc36108cd22561da84870bea1184233841501e2187c16a836f07161f841b348938e0e1c12448c4a70a421402447c5cf0e3d223628a8152911710bc2f34889885e221e29085e6910b0eb42084883891e124400f488184b208d2333c62f0ccd21fe1e4887d8c5a1a7a43dc4c30d8a1b1c31886270dea1a3c2de8329074a0bfc2084879879221de36586ef0d3921d634f88738d821992438c68f10df1c1c34c486d84be179a435c7fd0cc521a609081ff0b8e07540e984df05ca001a433c7010dd52196243841490c711b430448618e4a217e25084c290bb17b438d485b83b621660ec800690af1c5c38f88558bae07aa0f2c1e50b5207ba429c0a30be20292428c6310ced213e15982b1003d21360e5884b8ba207aa424c71f0e3a0c3441d46578d2a195a423c3290d2b18b434a48458ba21c5a421c3010651210615e883f8576007a41ec3a9079120ee1d6842d082120e638c8837839e0954119465b861a149c21985050b8a1042326c64d0dca196a41ac7110da120ce2e984c29063128425f482f8136027c416c0df01ed20ae069847b06de0df42ae4829875a10bc207482789be13741bd82f4904b0e4c40b48238b1a0e4c00f4821830a157a40fc4a30ac614f240ec1330a52141240dc4a30ace14ea40cc7030dbb1c4436e4817836e007a40ac363030a001a0a7c14f10271b44388864e9023172413e8460901f0ae4406c2b7003d202e25685ca901319bc36bc6ef0dad201e06a8014900b0ae4248861e900703ec078480181a60a323ffc0b708c11ff631586ca8ff7014c10c47f9825e085a3f8c7f10d451fde24687f58916007a3f9c4af0b951fc631886968fdf138426d852f02491fb61de83bb000d1fae0ee87e983be001a3f3c5570abe067c3f2c37100291f8e1ad80148fc316243efc587003d1f762bc84ea8fb712d41b1855c8fb312d425b80068faf1c4433447d58da213a23e9c361091611723e8c5c70f6d1f3e2b487cd853a181a3e5c30d08191f262ec84e88f8f0d7416f47c58c521c223e1c2d3059e15523e0c34d06960dcc1cf47bf876e1ef61dc80068f7704cc28247b980ca10423dbc1390a091ed617583e48f67044c10147b180860f923d7c0c30029) (ReplayFast.packedGroup 6 0x177c409420f8472014438988470bcd015e0a68057041e142c12387150a5e14a4392872710be1b2431487090f9d083e11c80510e26083c39085e7082e10f438f829d1199083e0288713041b10dc2f340578e2e053402b82390906177c28580510e26013c1058719106e04b41068715037e054432886270d321b1c31d871d001a026c021871f0836228a106c5df112a0e0420f871c8417142c107820d04821c542978529112a1c94393871d09420c0442f864b09d9015e390814d04721c5c24185df0a160144027820b0e32015c45088370c7204b43108675049e06fc0a886510c4e1a6433e463b8a1614b4293863a8cfb0144389804f0c46186c38f840f08e20e941e54645801a027404d80c901c203da105c50b00a21c4c027820f0416090438a852f0a52225439287270e3a1284322887a8907014438985e7082e10dc33e872082a71a64313868f0e0905360a987170ba205320f2c0e301ed05360a9871700a21c4c0a6843d03c905360a98717029a0796424871e829b053438c886102a61c5c2f3829d03ca120c330846908da18a43918709075e17d43e783e10e4a0bac26588a790b6172a0a6c86102a61c5c0e481eb0cbe198431386290ca219fc384814d0bce1c543e7852f0e4921860a9871700a21c4c12d82630e321c540e4821183d6197c31386510cfe05360df814d0422214e14e82c290930a7423884828d4f21ac0f246558e021a9a0a9c15300a21c4c32a8847887a223a32ac15300a21c4c32a8813911e01443898261009e010c04d8847001a14bc409484784c2179c29688138b9a1c923f8c7f107e11a2e38886a28cef10f421f871f0e3a228c238839d0d36233c24a41538cee054c028871304c2013c33e85df0d161c644508837057a04b41c081ef001a027404d80c901ed1a2e28580510e26098402786010e2a06fc0ab86510c4e1a64451871f0086026c0068527116e07ba300c50b0a5e14a444a87250e4e1c7442f857f0c0119f6028871304c2179c21e843f0e3e1c744518471073a1a64313868f0d720c941f784948cef054c028871304c2013c20b85e7083e1c7432cc8950a4e07bc38a8727025a04bc41c465584c2179a1cdc5150ca5054e390839b02a61c84028871304c210dc2f3850b009e188c38f8471078a1a6434d86270c52194438486050ad21c9429787150ca706fc0ab464b906a1b120a9c721073601443898261086e179c02781530e3220dc09681ef0e3a191631184250e3d07be285852d0a4e07bc454463b90c21c9a0a9c39b00a21c4c13084370bce142c02786230e3e109438e88950cb614b429381530e29188e130843700860eb4414809907c6124406680f6873701443898261086e179c02785cf0b9a1c7c39280430a5e14b4006809a82a7054c0f7c72703de1c92163c30109d109be25485ca80b300f405b803280a30144027839b00a61c6402c85b50b4609bc38b824903d6197c313864100f703d404240598736014c38c805100b2013c311807b058d18d614d8272858f0b1c31d4631873a126a163c635114220dc096823900f2093438a81390e4e176415585df056a1c6c14c88cd0e3e10e4005871d06020b1c31886770da209cc2dc851309d90b1e33e868d058e0ca40dd850f02de048439246358c6a18ee12487168c6b08e42f388370702093438a43818a162254294871d0e4e17641c0462380a2013c1cd80530e32188c2f180f5010a190c31486810c6a2284118871703ae235c14b871a8c6b0aac45582c48c670a6438d462381ea0214322862b0caa190c31486810e32188c263c4c70e2d188e4508837039e0954155812d0bce0b14285829502a607fc0ad871487371c84028804f073601ec311842f0e3e10cc38e847111a1189634c87070d71188e1218249049a1c6438b8715114220dc09a81310f7e1044207839101de007a300c68f116913c6166831887371c84028804f01ea021432086430c4e18a434c86bb073620a438f83c588e20f121cdc47f090e125c181c46d0e450abe0e481ea84db11fc24d426b84aa179a051c4a10b9a15a426240518842013c39080a300a107be135885e81b702dc14940a3884e17ac38f8723090e20a203fc62f0cb101f6380865280a3014438c872100fe01f402780a30556228438b8427053a174438f81ef1052198424386290e461c2443140a39176228406d405180a21c8403f807d082e013c46080a304220ab4157871b0bee0e6c42480170e4e18d421584270c4a1c7438f868b10760eb44148303060a121c3f587230b9611b424f826d0e2a225438b829d0ba2120e0f788b10c1109b628a81bf02a2204c27640a3882e2124393842b0e3a028c38a889501b71c5c14e85d1058a230c0f740a38a2a04bc4534059809e03d4051805900a61c6406d826d04921c5c137c8a1056a2172136c0a10b6a168c04286410c86189c314865f0d0207ac38b88a105560b1414a826d115e1c6a06dc42100b309bc06d80a310a6192c311863b00b21c8407a8079009e090c04284f10c82190c15586270c52197c34086bb090513c62d985a3010a1904313869907921c7c414847f0c8618a435d8681058a180424b426f8146013c06d80f510a6192c31186330e4218ec02c807f108e1c5c465826f0e3608442d584f0919716d42d181eb0cbe189c33f888d853a0b12423c04f01461c8442487270856)) (q (ReplayFast.packedGroup 6 0x15541b684da93ab03a414649d38b6e12f2058c0b1000d27462f489cf8aca181a4e6c46d0f251bb637686ef0d79272e0e485dd00a608fc10d867107f12726107832a938f224c35249c58b321b243754993932616624e1c023018601324e0c0ff025526fe0838105051526f617f8500937717ac4dcc46d0c0926de0298734936b240430349b381be01da4d8c18f051526be2bb861e8f7717143dd87be935b0dc42b949ab830a0a2a4d4c395003d269e2b28798934b04140a449a3860a10324d0c4870c3d267e1da85ca932f265c27448ff8b321b4647f86d0933b0d7c16f499b81da007a4ccc3ab0f25265e2db83f6932b166c4c9c60711db224c374457185260a2c06287e68adf15bc0098570806300c447649918bd2207a4c7c5f90aad263609c822e9317146c45a49898ece17743bd4987827e08da45cc0eb01de20a2351c8b90d4522162598884930b014c21183f682c306c40c4415f82c2057c1a7421184b60194108809d06722612108c0c901ee038c0708211081d261620884130b92186c1184983873a15e428985650b31260620c869292ff080c0ff80cf009125f62fb877c92f70a643c1465f8942197a4bcc241039a0ab410b46f78dee16f24bbc48f003d25d621283a9078525ce062801492e31a7c1e1496f839607243b3496d8bae17543ca4055875a01524b2c96511d525ae075841492d3118423182db06cd259e25084a30f59259643581e691970b3c1b346e588721e2231ec4e90c9612f231bc5bd11960fc202ac42f07c5005e00b80550c6e1b9431e4877878621dc26149338bb224ca4b1c50d064621c41e1496183921fea4afc5e90ace18122cfc1bf0b3d257628684bc92b71c3443e86928d931c0436484bc92b3173c2b489578cea181234dc7010d3525560eb85ca92a7173428c89518c0a253e3e284be929b1c04364494b8fda172a321c7010c85252613285e6928f154c23349438392248411d8942928b040c25c46918e021a42488c42d1221250e384866d0431250601e82008ce71a24339493f8dae13a249ec003005221ea49dc553052524e601780b8926f129c49ac1cf0b9524ce1f884e912631b5c354492f83c2172a496c91f0d05237620f88dc925704cc28149298aee1552493c1d1124b12a42fd85ca924714842814921853a1744304491f8dde1bb248ec39d0645246e0ea85ca92330eb42064873894e048429284de8d3f1a7c43981e8922f158c48943bf800200141df4915839607a2489c4a3097d1afe36086be92230eb43e5490f8bd21594302490d800602dc43d46298c5219840f44819903214f2485c0f5116e242635b8496920f17b414d8608913f17b444f46b78d161ada482c8350e05240e30489018e1e199c0f348ff8e221b9a47ec1d1051923ee021809e91f3125c30488f791261ae247ac25b013923ce2bc84a509d123c60e481e68c5b18b435f48ef807a0812192c065064923b646685ca91d71754418454f8a9e0a4a474c5610979239e21985e691cb109c471c0f5092d238609784ea91bf109446ec39d092919b6380866c8dab1c0436a48cf895e1552316c8390c5a1bc2338c6ab0d8219c2466c001000612e2465c6a50e0e1bda3f8c7f10d2522de2ee88b6918306fc0aa48bb8bae1a4a45bc05307e922d60df859a91570ef405c48a984b208ca44cc13f0a11221609f85048c6303d4318487b86ce119a343c4b90b9518be317868690cf0e9c23883c711b21832430c1cd04311f163e286c8909309540e781fe908f0e742cc4839873a167a409c2ad043119a62b386068c7f020c33487110c7d1f5643386428e0b03d4165426d84da187a365c2ff07ed1b1e02983f68d330c041ce85990dce1c442ec87d48d270e9c1e3467d90f212f233bc30107e119d6386887d078d197e25e88770785196e2fc83b51131196643584be854b0b3c1b682fa85470a9400782a28ca303f411482028c8b0ebc2304639805601ba315c13902d9189e1bb837309b5188e1bc82f48c4301b400f460186f20bea241c4830e8e146c3c544838a3e14643a743ef894e137a1cdc30b0a010e062c683278b16007a192c4311109093e098823284231724118420f8dde1a4a105c13f046507be240849682a70bfc2844151825a085a0a6c7290ace1c9202bc19b0029014602b814d0b62168c02780510e2e091c38a81510a16177c29785330e4a1c74261839d0d8e189c347832d064e107c21282ff0e42221438f4151829a08e4107405180ae053411c85a300a21c4c027820f0bbe054438e81530e42082c20f8719114220dc1c0864482a7013c02b85a3029a08e410785df02a21c7428585b304221c7c21281530791054628588950c761c543638241037e189c38c8651106e04b40a8414d80ae16d42d885a3029a142c0f7871703d6197c127866283df015c2d185b1029a0c942f085df0b660144389804f03de1964390871d083e0f2438f80430136180400641ef80ae168c2d8814d064a16cc027821103de1c7c38e842507910c9628586990d3a093e313862b0ca21b2c26187250a4214bc393839b0e2907be0f7812d0cb620e2108c0510e26013c311414d829a083e2f380570b66105c2d180510e2610f438f83c90d32189c34784370e4210fc38e8677073a0fbc192414d80ae16d42d180510e26098412d82630e2e1c64108871480af053402b820f108a) (q (ReplayFast.packedGroup 6 0x91c0f34b63893e12f25b0c1dd000d2d7e4c58b5d8afe1ba20f3c94d0cc212fc2dc81e696b717dc15a828a96b315b42b581ff04062d5e067801496ab0dbc00a4b53857a01c25a8c255045d25c62eb829b08de25c25a7c48f0b16187a5a6c0e500dd2d2e2588b498966001a5a3c13904b205aa452c3e307ca034c45247dd894a1f7252dc5c30b8e296a5a2c411072213c25a1c3a908912d063848b3f929a130259ec709129a146c2604b3b8ad2166259cc7030d12111a59bc67b0e1d2cd612481e896670cc416682f69663146c48b4b2f923e1662572c4a715c92cb620f830109d216dc1f84aed83b22bb2164c24d01ea0b22595c12f14e92bfe57f855696530b3c593c36d05ed2c9657583e6964723dc24e4b2195b6241a58fc30106452c7631786c2961b2c341914b1b875a10b41f04b19887e259258bc8930cd52c561ce874696271374270852d05e92c4617883e4960320a402a802116012c3e48388f709292c36345868c955f09245574b0b874e0fc2584c52704252c1e0338230940b10fc50248f580ca10dc47a47cb88661f2a546c29715192c161c2839e960710e45694b01885e0ebc02a83e115d6011c166864508be00442fc838b06cd2bce579845c95ff1c4426e4afd893e13aa57dc3bd03b6172a4f4c29713d12be60ec8af7896e172a0a9c12d02a52bd6575846495e703a42324af186c6001a577c1410a112bb609d822e95d7030c011804695d3030c1f34ae78cf219fa572c52304252abe0e58aae95c705c44c74ae1853203d416249cd88e2273256fc9070e1219844264add9392198a56dc70d0d7e125a56cc42f087a1cda56bc5c70a052b5617884e295a70bc41f04ad185d60f82567c8bd03d12b361da843715412b2e36b86fa959311c44838ac78e122b1634d83c49587129c4488313104d2b060828186955f0a5c557469f8d3e1a4a55fc6af0d8a12fa55ec435061a104255dc315003d1936050846082e7106445140a5814a19340b94ab988660d3a55bc91f0d392abe55789e8956b12dc0bd898e95670e9c1fa4ab1895215b42704aaf8c521a02556c38d119521fe43f866495570e7421584949553109c1e34aa788fe013c4144aa581ea020a551c3ad08622a86032840e953f137c26d819d02492a760328230953706fc4334a99873a1e3a54bc143000a03f44134a958d6e2372549c419083e1e12548c6bb151f1a6c1e34a8d837e091c1614a8b8a4214b43c64a8987260c5a543c3b105d60b7a542c4a709b52a0e2e382309503128425187810b021e0a53fc79d09021e8a383c1bf0e0d29f634d883c94f707640a24a798ebe12043ae4a778f2612043c84a03852e280a53ac1cd042d29ce0bb855a94e30f94166841094df0e1c1c8834c94db0ab414c82c294d706142b84a698b6617a41fa873f00a61dd2533c7a10f3e17a42bc853c94cb014c1fc4a638eea159c3b84a61836206d40874a5f827a142252ec01d071a296e2af890d030d29662f685e90f05295e39e89830e652956076807494a7167c3954a5187220c7a527c5eb0bd21e9a526c46d0f4d292e2bc853a949303a405c4a4792ce29162b384bc945f17e42548a0f145d290e25b8a4183a6172a51fc3b1096a172a51ec0ed00e128ee338821a947303b403b4a378962140251ac1d30b96040c0ff4a3394621d0c121872a94630934120872e945f0ebc25482eb06c60f9c2aa890d08ca15ac3d74a2d88da1e8a515c84d0ea928a639c80530edd289e002810b06ca157a512ca2308f60f82511c3e501a20f82510c1d50766172a507c473141d287e0358230943b17ac2f6877c9437010c04c4a19859e0b9c50a4a0d800207545064a178bda241c30285690ec122c614d85ed0ad22134458860687db0fb410d4a158aaa24342ba471181fe1c42509c72d04b61d52508c50d0ea1283e2278475121a0052506c03d1417080c100819b024d28261d7836306b6113c17b83e0940f10e4502c5270bcd280e0e58a01848e079a4ffc2ad04820b0a4fec4a9075e0bac4fdc36305bd27de21c89658a5a179a486c5550326157a383c5db0e0d219e07a824d05951c460c781248e0f07341568241025e085c380c8bf0585144628889648cbf174c32f46ff8832219a37cc5cf13ed1bde2fe890c8cd317a433446f58e021be2360c7070ded1ac638386b08cf31c1c33c46af8e221bd2344c7110d5d19ee344867a8c931a2432446b58d821ad2355c6c10d5516f637f85bc8dfb1bf42de46f98df216f237ac6f50b791bee37d85bc93f30df400a4821896e17ec41049638ba6258a2b8c5fb0ae1265e2ec899692a715a44a949658baa259243bc5d310ed18f6250863c8cbf143c32f48678b9e219a018c02f006124f61de893c93ef144c42f490d877a24323e7c5cd0f9d275e25489d6930b17744c2465183b21942334c5cd0cd1261e0ec8986920f174448349f58a2223aa3e9c5f90fa52076259881c9023170c40849f38be61fca4f8c5e9103527be29688e69383063c4e048058bee20123edc5f90fb5232e1b688ca92fb17d44be49ed8a5e179a365c21d043204b42dd86cb0a0d27ae0eb898c93d303d412482c493cf034c23e89e580260aa24f1c36108b927861b0855c93bf0c5428449dd86c215524edc361095e160c2aa46ef86c20e5a371c6ef0dc5276609682ff0a09198638086608dbf1c1c36f49d78ad6) (ReplayFast.packedGroup 6 0x199439b4c83939a1812631c6650e7930fe030801e96d715a45b5465f8a1e197a4e2c5d313892e4e2ea8b9297a7143c61f42c188460b02598c3ad18c52b0e2eb8bd2948f14845614a278b86289a29bc537148d258611f8960943f1754598447983b6287a23bc477002211e232fc4a10cbd271628c89c49727091c5c949578bd2255a4a8c5cd12a120ce28c8c828a3b14744194b2d8bb22cb2160c24105812e3e2eb8b8e94d316ac53449d38ba6274a4b8c1cb12e12eae2eb8baa83cf17540f34aaf8bae2aba561cae5158531be1698c6e944f171c5134a478b9a291a458c5d5116129c61d88a7092c317744b04bd5848e2f52332c2490cc92f6e2e88bda975317345d44c978bae2aa252ec39514b929962ee8a64941f11445074c738bda325a4afc5cd12bd1f2628987c8948b128c5224bcd8bf22f325d7c5fb175d20f62e7883c94bf12cc52f4a038baa280a614c4b71851276e2fc89da97bf16045ef4b5b83ae2d6a543c4ab150d2b060d68ac0986b0e2c63944cf899e30d25f0c0ff17c12d360148b4c996b0d2c1c2834e87370e6c00f4bd980522f62659c25b163132c6000811b12fd32be14e88f1847623c2656c1dd0b9532ae1d685ca82af09340ab4ca985b60d92653c1d7056a08ba44ec5d7113a07aa652c1cf12fe315c0008ae699470efc2e54ca18bda0a6c4da4c9f85322e5264ec043193709741014c99853a240264bc5d10536181a64ac5f70b95324e083814287db0fb445b4085879a02125d0cba10db530fe2508c3e99230a646328c8f977e2e52646c0ff024d21961da886493a721bc2bf89d2991704c41174861855a21825cec2ab173a125a644c2d7063d321e00080fd12fd274e4e983c2990b072410d4c838b9a11c44a84c81800a0c5a63fc003008d31f62f1823098d7147412680f5037e0e7424d8c6b0d7531ee25084ea97a709245e94c79839e2d4263bc3b512a9245e2e6891698eb03f40934c7385aa0c62638c3b90b9531be1758a1894f708c453d823498db0eec2e54c6b80fa055a634c3bd016e17f42304c678a3e194e126865298cb17b414c860698c717241dc8049040931861b1845c98bf061c2af4c5d8a4a1eda62dc1bf0595316616885ca98af080c010897e98ab0b6418c4c5385b20c7a628c0b70521313e14e81e892a315a44a849578aca173c4ab4c4d8bc605b2625c5b50f9d31265df82c4988f11c44874c4585a60bea522c5d30a322912621c0b708c931062e7898308e21ba4449890e938b0e744e24c3f88e2109432fc5cd0cbe12f42d98c3d8ffa30ee385860498730b4c17b4c37847a144261ac2d317d530ce016802b0b9530c614e89b4985f027c04e802100ed30b602183e298570d345b7834e8cb3147432c8a0287db17742dd83ec964f1f0c5934ae784662f1c11849ff855a07344ff8ae704e130a62fd81850ab9308610181ff019e3082613c1d103fe309614f82a10029308e0e984ad040607fc26e84df019e0dec610c19f0029307e15b85890c3d3076294886c9837097c13080089833110400483489177107445d4c15875a305260bc4ad09c1305621783e098270df40698014982304dc2814c0f895612b40034c0d83a6302e0ea80069813140c2808307027e001a603c03d008a02ea5c1c3af17061912602c3b30762001a601c02d147930060e4823b042d2ffe2e4822f046603ac0384b73869e2dcc1a54bfd804e012a5fdc0cf008d24ce3ac875d0a260c044998bf98af21d925fbca8d0ef52fd659585dd042e086409780530e792fce3a087630eaa1c1c3ab4b2b8f3e1dec2ed8b2a97e30cfc3114bef8406009c4bf4bed81a6031c1474b6b847a2daa5f5c37b05ed2fa621d809697cf0db41b24be5832e070a5f1c0c501712f860c7818697bf12bc2844bdd8402081412f812697b70a74307408180a602025ecc0e500e12f5e28d8b6490f3175428e887910652f5614b81cb0a2121fe0368236906721fc2dc883297a711c433285bb15512f461d5848107e92dde1808b76968f14a45a34bcf88ba0e542aa4bcd8b0e122c30f4bcb8352070a5e4c62f0d412f1e0d98144978b1b442ce4bc3836a05125e0c5d1037e0a744ca4bbf912619fa5dec5e90c111b2e2ee866d0caa1b2a5ddc41d116d2ee62e7846f0bd618225dbc1bf176b0e742ce4bb38cfe224c4904bb18306157a5d7c183056e0a4a5d6c5290bcd199614e85d108e2109c0f486650cc221f438483c70b6624825d5c41d0d3d2ea62b4860e90ff147443f49b58ba226d25d3c1430a112e960d6818897470ebc1f34ba18ce6086a4b8c3a912e12e7e1558b9d88fe187a5cdc48111b92e660b5816f034e070a43fc5d7106607ac2db887e972f18e400d8318972b06fc4ff47c9860212943e44b938a3606fc0f3868105851fee2ee87fa97230e9c33b86b711bd2e3e20c80f50d262e3631284969717149c18b4b8991ba1aec35c865511260fc42d98604970f14cc2f34b858d5e1c0a5c1c38d08c92e0607382be96ff2c7416249f9833a27e233bc5d90ced1f262bc87c896fb15b42b5801496f709845bcc04304011f362e887cc96ef17641fb8b75926213b2160c12f00a617641808517130a1aa4356889b0c9219cc0aa8083058208725b9c2d7070a0c7a5b8c37b00292dbe166831e96db0a340c8829296d7072414e851096d30a643834b67824213725b2c5cd053a)))) (q (q (ReplayFast.packedGroup 6 0x97c6be4e238f3a1ea43e4878a9c43097c0ff4e1f8966172a70eca570e7d386e2fe85ca92cf259c3d584a50f5119f62b183a70cf9364e332873a86e707742fe801d000a0ad42458373095a14b426b85210a5e172c0a383af021e0bd4142836d08c50dce24581dd0bfa00041b98b83075e0a1413d80af08ba172c1a98103187214cc6c94373800a122c2fe82a50c320dca70cc5cd0b9e1e5270bce170832108439a4e178f22109c39b4e158f221e84709c47112ad384670885dd0bb61e7a708c76d0bb21dca707c7690eea260c3b94e0d829a25b42bf88930f9a16c42f484bd0f550dce22e83af05f60be41b98331072d34566128d149c1703ac07282928ab7039401480768ab3156c2df85589c13027c4f6800c98c317e41dd8c608fff0ef43ff4cd5894a335233ec5d30cf90fb6352866b07d9381e1d78b8311961192702c69307860ea43cd4d05822634126fbc5811bed380e60685ca9c03171c1014dff88de255a6fec4a70a4a37ee08a88269bf31034207831500c6007a6fbc5f30c3d37d602184309be7017c20a4df1895e155a6f7c4a70a4a140a6f6c1b3028537ae15283489bd3220c4884de780be00ca6b9c4a71ae53796253852313f1378e50f856316bd378607481d7052627540c881889b8b2efc5464dc38922123c6f081411b8a171c0ec8dc29b8b050411b8dc50816297a6f0c1db003e05046904ddf853631cc6eecb3704e5376e2358c969a2710b46894dd9857a007a6ebc3e51446011a6eac883026a08d26e9c3e701120f823e8c52b060e1f426e8c52b1ac925de6df849112ed367e00f830f1b3d373e2b289b49b9b0af403382369acb162c6b24dcb857a018411a4dc98626001a6e3c06d070125de4bb8dbe9b8b21fc69083811696370e6e1800690ff0af443f4c5d894e31726e1c3130a1137060358b4a902f0e5407788169b7f01ac1dc84148f7b124403682bd0032261c27f8d9f0f7a10526dec3631a5536ee14c85651b7306fc4ca49df827e12cc00f858b13bd36560e782511b2936de0a08abb082926862fa89a08c9b11a43264db585322b8433f889310c536ce00f82bb00d632ec09d861f000e17044d14db182da05ac0ca81c29b5f17cc2c3861e9b5b073c1288cd29b5712c40034da992fe012400781269b4f050415d8d1b0b7e140a6d2c11b0405368e0a082bb045d36860918c2109c1367e44183b70829367604a80c101ed366e15a85f70c3d36660e980069b2f00fc1004d95827208ca6c9c01d0036005405d8361038a15bc0d04b7180aa30540678b708fc71f8c2304d91875e19143f1c45d015e1f8a6c7c5c10b8a157c4868ac09b1b096c12c80089b1710bc48c4d898a6610e412c85e69b0f2ffc0988006909b287c435884c9b0b0aec0a08d1b0b8608ba6c1c11509bd36062b585211122140c69281050abd35fe0df82c89afb044c0ff465d94061754250865c9513140c54485048303060400f4d7b8e962a6c39b4d798926187a6bbc5090a06148c18b4d758b9201141024d738a460e6a6b8c4a30cd2159c40c4d6f8b8217142c5861f072214226b6c179051535ae2e685d10ec135a61428d2690c7110c50e88629acf02bc00a4d658616141a6b1c47508e600526b0c3ab090219da218c3ad08620f926afc043019603345bc85c907c528062d785a1140135762fc85548cbf159c32f4d5b8b8a0dec1be83e69ab304845b384df1aaf0dec6104d55881629522dcc5db106a1f5c28b85b90435354e0df815500fa35463408c9e9013176c47988090431353e1dc806e9a9b066c6a5c0d3054d35260cf819d040d351e5df8c649a8b11c44af4d438a4e0d241a2843f00113506155861e998708cc2828cc30a0534fe47685989a7b031c6734d3b9a72103c1d683b9009134e6010806e9a6f17dc15b828b0362187a4eac0ef13a934d62e38505146e34ce0da81429a632c341fb4d2f883e19da696c47308c934ae2ae85550362061a694c5550ab612dc693c1af030d27e61788ad309b6137c51189f88a2f04bc28b84ec92630c0421185d90f9224c41fc4d2587160b541b24d238a52140a690c06b046d347e08a8a609a3b000c0384d1b8b1a187a673c0e519cd34662b287649a2f148c2814d15815e0a42689c309081901a603480069a2303ac0194d0f874e106c4ac405b80b6001a686c0b3130e001a685c48d003d274e4e986b89a1310cc61a4d078e1225342624d05826605aa681c1410a0534063ab81cd0ea933fe1b7836699fb10642408494902708ec4094cfb874e33e65c2860499ef1dfc3a2878116d61d9a67ac23b048e1d0a5f9c75705322fca679c0eb057d33c6233845d018e02e2677c00f08f933b62b4877e99d7090c0414ce98cc232ba673c029017133963aa872d0eae338e12182ad15c1247628c8425123933863ad87630df21d6266fc23b03d133762c4801e99b7336c3cb4cd98942336266dc76315861cf25fccbf90ec5336628684e887070dac233845d018e0dd423e436b87060dac1cf4cd7854a119c22e80c706f211f266acacb11e52e3621380f5171a325a669c135045d2a961248aa499a3033c1544ccf84b20a4c0828144999b0d2c1a6837305f5332e2b08555029933260d4816c998f2484662c7090cc223c2661c0eb104933063ce874b053a15a41238510997f2f6c65ec709129a028a65dc1b5003d32e6332872e996f) (ReplayFast.packedGroup 6 0x1f7e0e78204844f089c2fc83730fbe113c72c80ef0fe927862fc817b003e12dc4f047df86e6089c2fc88171d920b8c1ef833d06860cfc760837916661f7c29985270c322ad2768ca21000d2ad66b18475075e11a41558ab50bc23b4407580e7000e00cc50685c7038e263c0b88bf319ee3b4e14d89070bda2cdc1384ed18bf203dc15f809f1cae396400380750b8e115c0194ecf8066001a3efc2bd05761f7c377801e9d9b17b4765c4a112a13b26152860100060eec75f4ec5913e1dfa40bc37905fa2ca417b83af08ea119c00188169d83089c2fc83731d8203bc22784851cb2007a760c3b506e60de45998ec1067e1032760c3b506f20bf41ec840c9cd7283400342278c36089a716c14d14b2181459387090cfe253425e877f0ee2327c3a742278bea38b41d78373044e000c1678ebe844f38b41d785f51d760dcc6b183d907be11d41bc82f706860cc471a8e6b0a66149c15f80f7038a089c42d85cb09722334084810d020601c40d0883705452c9e0a68b269d7f278c2334ebb8036039c46584669cd70dcc71685f508ea0ebc00e80191196119c05c8527006138b61b98601054a000c4f183bb0bea186c2334b27912618124f1c0c7102f039c05c437386e638b42fc89e31cd6132c72b881705d6397476085f91705205e735852d164e278c7168eab102d39ce61282049cd739ac72e89e3164e39cc75d8e2d06e63b1c75f4ec19d76001a75fcb29102d39ce15b89e297071ffc0034b2786e638b42fc89e30ffe31840034817902e17e46ae85590b8a0a1423249e39706397471685f9164e132c72b837305d639cc2fc8e5713c6001a5c1ce2d0bf22c9c2658e5706e62e0c0778e7394ba007a5c1ce2d0bf22c9c265837318c214b45c149e38bf20ef44f1801e9c9b039c00383bd08c12e0e7558e7305e92c9e76083731c5a3afc72e83af0bf23b0c7628003003e2e0c1ca8e2b1c9a2c9a762c3731c5a3afc72e83af1d8a3b1e17180069d8b17e45948465017200440078d29987234aa593cb271a520bda761c3af08ba11845948e2b1c993b061b98e2d1d7e39741d785f9036e3964593833f07c638ac30d86449d7f17e41528e531cb2007c3f6845d14ba0e546228d29802634a2739c0131a5539660db8a731a5138b61b98e591c5a17f473982eb1cea381a739c3731cb238b42fe84cb0a5a3aac6218007077639ca4a5c5fd03ae252a75ec5fd0ffe3a6c22e4ebb803e0e34621c5fd077a310a63bc5fd18ed3ae601b83e29d6f0c0447948ef83aa23ba75ac78f0f5a210c3d04eb38c1211c44e787989d6317442e7875a9bbf072c6ef4eaf882a103421b8b4c9d5b07fc10385c31c561192755c36d059e0bd2595c76d16561d2a754c03d00760a8c0d080149d4f073c62b823280f701ec3894ea58aca1e0a716ce5909960dcc2fa8e2d05d60ebc70385cb005e001a716c61b1c593a8e3cc87910ed61e143cb89310e693a8620c8e12844f025c113809e9d3f1d8c3ac876518821d6a716c3730bea38b43f6846108ba039c74ec8cb1cdf007415f4e2d8bea396426b84cb06e60af473783bb077a3a6c716845e9cdf172c230845d005e3a6a72cce6b1cb217f41b98e07016e0a0c1d78e6e9d370b3c0034e999b92104274bc1cf04053a56003802115cd3a4e71583e28c7b0c0431e4e918042001a747c30f000d3a3601e80069d170cc47434e8980d6001a72ec01b1cb93a1e16683169d0b00a40384e598c363962741c78b0ee21eac3d4879d12621cea740c29d172539fe3b087590e8231ac3964e7d84ba080272cce6b0bea381c0738e2b075e11741b682cf1cb139ee09481a09cf31e3c3d68d2f0f412e9e2948ba69cef1fb42fe84651ceb02dc0034e7388ca39c614185ca8fbb04bc3ee4e6f800e0b4c2e54e6d89161fb422e4e6b854a17d41b987ed0c361172715c0231c5539a625e8abf0ffa38cc733c70b18c9399601480711c56027a727c14d0c0d39260088013054d203619882cd05f10dce72483731c9e39744064e63853a1d8272dc5e1146939261b98e4f1cba007c0d781b711a6396c25684d7131e177c7244e6197821d1272fca590ece1dd43a18299037e15e42b289949263014c498440188020c5a72ec0ef01ce191422f85f9119539462e684c29c930ebc0008e511c92381a728c5bf1ca1396e2fa8e5b096e395a72dc5f50032393c1d780050002381c05c8e2b0022396672682f69c9f0dcc4078e4e9cab07740d9817f021d393e1b98e4f0a5a395272bc1b7035e155a72ac00505f60a947298011000202e430d845e9c9f001417c82f5095a135c008836d1c9e394e07780e708bf117c2e084629c9f007c4698e4f035e39462e1810e9c9f000400f88d3017206bc23285c9021d39261f18e2b818602e2580cb011b150dce7158373003600042fa8b830172030c7244e4d867e0f8a725c1cb0c6939261d78e478bbe0f8a722c7c91c871b444c14e418ec61d743b287c90eb138be28481070b9538ae0028e2b095a135c7178353162538fe3a88781151a1d8a71ec09b013a03240264e3b894a13aa71cc7810ec627a439e4e378f3212943cb4e35876a1032719c77b074e1de2718c33f06621032717ce2b09ae12b41b9801b000a00047138e2d817200445894e2b86e6006c002800105f60a9400880b91c4d38a623887949c4f17d424584629c4b259c6b584c29afb)) (q (ReplayFast.packedGroup 6 0x68472f81c5003206ac03b80f70c3e025c23f8bf79c5a3dac5fb874a9ed723744b087329ed317d4227861f1dfa16242a881c503412b762fa880d075e132c29785cb044e3354296850b0bbe2b72716ce2d12631ddc3c0877b0e621d9c49887829c5b38b47adc2ad0ee538b61568e5e95bb071c1d78f5307c62b743bb87450f021d5c3bd8301073a107c14e85d11c592b7614c8025038e2b743a880070ec6091c0ec85d11d9b07a43b988bd0cfe2e5256ec299004a2b742e8885917e52b760e3885b17e62b743a587070ed92b7656e874706020e7420f8e5199ea366256ec707048e1da40f48301073a107c56e4e2d848e366656e81e899ab28846cc480d844e142c66a860105f60be4152880d067e14cc71a8e511c5a21de766877f0f021de443b877a9d9b38647ad87951d9a1e5a7b0c5ed12a121de25083a710ed3d6e2f68f550e121a6c4c0879d1d961e7a716ce511c9217d40088f5700263d840098e190bea172c1de8f5b024e03fc07e855d12ce2d447164877883221da728cf3f1ca211c43ca87971ecf1d243ad8f658ad22f527b1c2471161394672485f500223d5c0098e511ec31714775820502062f72728cf3f002638642fa85cb077a3d6c09380ff0aba29644b384710f2a394414c87c51d653bc6374859a99ab142c113852d0bea132c3118eab09ae2c4c0088f570b960ed429783bd1eb63ac479783a500263bc466a4f2f95261ddc3c087791e5e1dea66aca931d623d8466a83c30f2e17643c84a9395261e1c212879099ab3ac47b083c30f2e1d2466a8f5d85323d727b0c69b0e1217b47aa4ef18bea132c29686231d56135c58980111eae172c1da8f211e7e3bc42ec8f5f88e21e5a778c52d0bea132c3118eab09ae2c4c0088f570b960ed47908a930a5e3bc414c84710f2e1d247aec7070ed53bc626b84cb1626004411385f50a5a188c7558f570b960ef47ad83b5074a004c285847119ab3ac43c287970f221d6c2f68301073a072c66a8d310f32013c778855c9eb700447248f59840a07fc13080489eaf17242328af3127125e609789789eab182414c89210ead3d4e71a89a107260c627a8c299053a1d5a7a7ca591e953d3630485b10bda1ddc3c082c70ef53d2e30486050aca25ea7a4c22f010e08da7a3c7a111461e627a2c39106313d0e2b2859a9e8300a400346958d2a1bc279fc4710ef13cf607680e508bd2f3e2fc8361179d2ad60c0898f19762ad279dc5f508c2119424588ca9e731e7c45b873c9e6f007c79280069e6b17d430f8efd08c53cce39a8a9b0e913cc662d87509e5f0e7418088a310e20c8a13ac5ed04e93cb63bd8f21120d3cae3ae88a30eb52c7e3b4876d073a2c7a794c77b0eda2cae1568b2a9e4f1da433b8772963f1da458f87729e4b172409d82369e471e5c3c88d2f0f093c8623887909e3f3c4c00f4f1d855a1daa78dc4c10b363c660df874e9e2f007c52f80069e2b12dc7484f138aaa06c42ae4f118b1229ca787cef7000d3c36088810e9e17183c30485ed19d93c262c48177131d3c1e6fb84af13b6123430b8bdf131e06b400f4f05897a1f146394f038c3e3bf422e4f01823a07fa77fc3a7157d3bf61c788ca9df717d44d4c9a91c0e0f8c2468e2a84eb0a6c13a4ef99d22104277bc4b70302263a0bdc4b702f6157277ac0151de700ec0034eeb88ba3bac2324ef1958208da680c96f1a013bbe2e48237045e094c6014eed845e001c09d801e9dd703a47154ee9828208da773caed000d26ce04f8a0d1366026a772c7710eea298c4894e7196520bdc1bc845c93531174761801b11951fd6762860912be25ea13bce41120a3b02113c2270bfa09dc4d483bb1d760b4c1678373877617f43fa8e7084ef089c2fe837306f209dc26584d70a5e2c4c1d786871ac509de13b837306f2089c59982f7067a0adc15c8edd8dde007a13bc37306f2089c2fe82770996135c58983af1da51a1e15b81c51db909de1b98379044e17f4234850b05f60bdc1d783df1ac614cc293814d0d0e35ac13b8351128a3b8e5ed8ec0928b259c384870b129a1b8c25e87ab0f5217a4525468783a239cc08b868684ef17f415b81c504ee3afc4a285ca9d7f074475f42778bfa09dc2e584b902f2203c0d0848b04f6119a770c467018e11f24d4c2d3059e0eec2fe855d1cae1f0c142846701de26a23fac2b70fe939c673884669dbf05f42ae4edd84ee172a75dc0ef1d753b4e3f585ca9d7f077409446ef8916161c3774e35890e38d2739c1d11ce53a762b2877497eb17a45f8c5650c3b15e45e04277850209dc0d0433187b22fc2113ce9d0bf2089c2658e5709ae0dcc1bc84690c3a0cc460585210a5e14b4589800d075e0f7c1ec8d630b96071c42d89e105560afc67982a3038a03840d0809702e22fcc76987670e8a1cc411e8bf5117e35fa30ec44f0c3a3572605c3bb1d7d27862e58a4318150cc674e85f9044e132c72b8373076a172c75f833107b2358c20780eb005627840034ebf8bf2000c1b18ebe8663188c5f883311c693b6e3c387a118821e7a74ec61b1d393a967648ea50c093a761b98e9d00060eec16789e30bea119a764c9071d83243c3b2425184a23a5a74ec3731d8211d411383af099617d475d8ec90b9624e474e84669db3243c3c14ed78ef63b5602987309d9317d44534ec1844e135c265837306f22c4a55ac10f000d) (q (ReplayFast.packedGroup 6 0x172c00a827d10f2070430b815a9acf11c43b5487982ea14d42e5827d1d7e06840d581a70a1110763c787530f421d943cc83a7083a21e25fdc5f90fc5107620d841d0e652f3e2fc8f12970711c444f4abf855a1dfa556c765154a1cfa29bc57f0a6d26460d381a0927730941454811874e19da0adc17502b606823f1c3bb15e62f3c78f460183922afa152c2a5066217f411387e31e060cc449d85fd054a1f8c556846504fe09f40578af31886180411388111c3e122c243801f101a386c0848b831ace264419f853307c62fec7a485e90eca1eb43d5875316d61dd25c1cb831acf279417d4b8392ce05346b582950a16264419f853305da0f8c00a8bfb032e3d240dc8e110aee393c384894d0daa12f455acd671dca23843a7499193ca0bda49dc7e3054a0cc42fe822712763af44c881dd1ad924ee2fe881103ba0a2c08685ca90232ab473b47e3854a0cc42fe8b8312761ffc22e84610fc6204405a819b06c2001c25b8ab49277089c1988f351cee089c1988f35054a17f449d8f578fd2172a5c1c3310bfa089c4d58f5717053db6143855c9eaf089c19885fd13563d5c73b4f698aba0a1c2e54f578bfa116c3f4828c9e6b17f4614845b0c9124ee2e385fd08b624ea4d5c1dd135519260ee86489acf38943d449918bfa1174230836d1acd206605a829288b305e408742a586620ebc1de8819054a3d5c1d7881905f214cc1a1833f05f6004c0088e79066218041138f3512ce0ebc1de804d076a17242fe850b1ad605342f082a91de203dc145828d097a027c0b884590d8a1b3470b861f0dba21f42bb89911e8d20661d783bd066214b47558f570b8a0ebc26b8b130026004473c83310c02089c1d78eb10a5a0ed42e483a50bfa142c54982a905160a340b884590c3e15dc43888191d3d21c65498eb510e23d1a40cce13053a17a42b28819139d384e7098e3694c329842c74e798a42149c17c415b82b606e2685c5e9053a273a62dcf270ed926c662d87528c9306141494601866217f411381d10c0219241bc83df1ac630944d88e728c9318041d7833103a217f43248d0b067e0f742f28b290406172c6218103000d342e19885fd0c020ebc0e883e3007a389c19886010bfa0ebc324822707c6342c7388b291cf13c160e885ca9cf311fc1d785fd07c600f461681d11ea6122c2e58f69000e07442858c29021a0a2c0a682951d0617345b186c50ffa1a2c3858e4f0cd216cc73c4d0b807a01146854e279c3e001a685c1d105da309400a8d6d000d19260e8880c8c47192436746019a16180429686229a17389c19f82f90a420cc42fe81d1044e3c14713833f05f2132c4cf8c4305ea004426b84410a5e17947ac8f6d0406172c04487ed1142342c7b8810e9c4f0cc41138f05188617f42858e2705f60be400885330a4e001c6148f77052a3dd64b3814d1c323bc425e87fd0e163dd27bbc1d1051603fc7ac4f758cd2183c7b9c4710f313bc60a68e190f521d3c3d58e290bd215e40df8b271de13cd605a848d1e693dbe29b87c50cd1389e19882271e0a310c0e8850b0996135c290852f0a5a2c4c0088f590bfa07447a985cb074a3db43f68d0b021e04b47b888a11ede013c2d28a930b9e38543cb8b770f09342e13f817f1e6a389c6854f718bfa051c0828a610526116430f4f6f95263dc4450804f1edd3dc670a85d90f2e384c3d64f6f952638547b787970f0a0e741808d309edf0f2434e820f08e2255c75a4f6d98863d5a7b4c8a104aa3cf47764f63920a273a7abcc29000d3c160e885fd06da0a9461284d7051623f473980b70f5e05e474d4e6b8b863d5a723c7810f5239ac3b14e2d828208ba546ca8d0e8533de2d285a10ba21d643b1876513061b442744c91875e3bac70388cb003638aa4d4c7750f5a1c1c3a9480d8996172a353c3a71db50cc62fa83310a42149c59482f705f20de41d789a88663203419886a7192132fe67b875699230ebc2fa8b2905ee0de44d4ceeb1c8d1a9e2998227101a0cc464882a3075e17d435384691ac626a4716877f0f0233b465f87569c5b35ac2f68f550e1225343308e2d1d971ea43a88a030ec538b62f6850b1d9638b40a68e250f561d3c30e87609c5b3c440bd814510b6178411749a98bea113c7b4861f02523bf42a688598202172a353c533067e32441d785f513520f8c42c877f0e8a1e043ab80a3053a091c353485990b21ea43a88f630ec521666b5850b10b22fcc7b584a10ad23c1242cce2d004a2162735c239116138b62e584b71d2217845734c91875e17d46488b2905ee14d400883791c92097c7ab8eeb0401324629983af0bea142c7358e2d08d20f7c7a68ecb0f521d443b985690b9a3242765c5ed1d963dae3a78b690ee13d360e782551d2e172c0818a0a9cd7142c3bf87450f0233b425085cd097a15fc374898b0af21e0c2f08a431cd538b619f83af0bea26a466ac3e317ef290c7464add8f1e1f743a34331901a17d41d784cb0b9614b429784d7044e142c66a82a315ba11a4198847507be358c7a98f6917ee1ddc3c087570ef60c041ce841f0ba2176414e83230d1e1a3444988351e9e3d34789817b0aee296a5fbcf530546216c5f989070e121c34387866d0d7e18bc5fb8f5b1c7d2fde2e8800d0bea38b40f0802f0056119c23f848d0916079400f80971e122fdc72f4e2d8ba20034000810b02f6) (ReplayFast.packedGroup 6 0x262597c39d165d2f3e6b1864496c317a44a14b3786ce310a4e3c9c712412c9e16f8006956b11c43c2463d8c7a39b2534c1df18a11ffe6b183e685fb074405b82fd0ffd299e18282de9323047c6b1493b8776118422e80af06ae005244ec46906a2117243cc0b70ffe2db414684671ac6034c1b7847c8fd336fc60746cf96da358a31ec35d000d0cf61ae801e8663004c67742fd88ce0dbc612822791fa0a440d7818882eb08f40e4812f113901362fa804d06f20264290852702ea0bf423a83af0a522ca423482270a16119c1988ce71bee187c0a68a590bc215dc27b8235067a169431e46958d2a0cb231ec9510e9e1e2c3bf8771073a327c496859e867b29640a68f4b0e121c2c4a6891f1e350cc604c804d06f20bf41d785210a4e30e4594817508ce0bdc0028d63166614a44aa8879174e162c17dc3bb003e02d42334099809a0de404c833105f60eec0ba85f519ad0cc619e8331059e0eec04c8175009a0de42fa8ee08bff1b3c0a244bd8e961e7c3d0876d025e38ea19ec4d7099602640ba804d06f217f42968b131d560eec7704277873a1e1213acc2503a23d620bcce3b09de0c043c7409982ea013423482270a160ebc1ec847507be358c2fa861f0bc215dc49d81790662000c16782d305c6119c2e585350142339c05c81c70036006406e858f01321f6c0058171032206340c7820702ca35ac096827704ea128419e85ab12a109d63b18781053a09d45d4433d894231ec369857f112612f478585ff1ea909de3b0877f1d8a09d659b827482f305d4026837912762ccc6c585f5044e187c2bb85e11ac60f7c23a83d9075e11a4285887704ee0d0c19e82e30a661fa405b80b501ee027c31e8e85029a2d842e584b902f20a2c14a823112ce35ac708860f0e12253436a8e25156918f605a85f5183e3b7213bcd6b165230e42338f6912aa0534708863d1ad609dc2f489908c7b1eac3c787ad0c7a1e824c8c14d164e1814374870919d2383a49dc5f5075e264243ec11d040521de73981d1031e24ea438c4a1058d16e62dc870285fb148429382fc8d4f06442ae4175890e05d2226c7490f321e546f1875a87db1ddc3bc8b910f0105d6246848b044e0134229844f08a20de4234850b02ea11f406983ed188a0bf470c85330a4e007c5e78ef112ce053425e87fd0e163d3c70c8ef1029a259c25e87fd0e160a340e88f75053a3b021f6c04d06f205d423e80d3019a0344246848b089e1144226847f08d2142c26584d70a4214bc296880d1626071c0018005003e2f3c1f6887d14b22a4c0e38e1103c2081c1308ea30b9e3b6c7a58871074e35b21f6c50b1526003406680d108fe11a40e881d71d6228e42ef809710e23a8c353895682eb122c745848d044e01342298451089a11fc1bc84690a160f6423a83df10ee05d429385291e0e0bdc61c800d029a000c00f85cb0b1a142457781e5025a06b451c809707da296453385cd187a3d2c4898ee50e1e1d4c3c1862f193d299e3bf874f0ee228c46a943ed829a07441478d6b052a286c260879d0ee217741f64a1b8ffa1c2c30743ed8e9e1e2c3ce87710e7628c4307841f1712224c1f6417590ee01346b183df08ea0f64246848b044e114c2278451089a11fc234850b02ea0cc4001800505a60b8c00f85cb0a6a3c440e08a6704be047412882071472079414a8a1b1d0617345344a6794b205344b3847f1ad6078459381350d723d3c30b87090e1606e44a686e302e212f453388dd0f1505d65b685c71dbe05d417187ea82eb2db40ef81d7147207446b5847f0a1614d400f8175051e0a540f28a6904c60262534c14d12ce3a0c4a7860e9323203417587eb066125b64b6875b0ba61d8243bc04d08a6114411382eb1ac60cc43f4c2a50fd22db23efc7770e8e1e344bc87688f8b06c40d685088d9f06b44c8433f8f8a245a170cb650e110a960ee81790525013615283bb059e01342fa845c809b0a9416782d317f60eec00280030a1601342fa8f3b091a121c7758a4917c6003c06082e114d20cfc1a182e30a66149c0938d930fbe38644b3814d1de212f4367866710ee3cfc2388ecb0e922f543ad4d939c32259c0a68ef114b2156c70880971b2608140e38e689b27053452c8bf31a02364a534cf3b1492004417e85df1df50b8624683bb1e76000c52480c117c60b3c2fa8eeb090e0b4c00284d705ca0bac40681c705c221f649a850b0a4214bc43e825b0bbe38224e7ca591d6521f67588f2f1d3e0a6c438887d0e161c3c48f862f1e66199452b487d94b2273a170c1e10bc23ab20adc4850912007a026c2a5059e0eec2fe8465015e2bcc23f82d317f6089c28581e50916121c00f815b1c260134299852905c23c1474f42e19526383434782e10bd23ad2170ca931c1a1b4c4b38e19029a1f34384894d0d3612f47118f46809b384c70c814d05a60b34001850b14d20cfc1a182e10a4e00544b38ef11eea05d425e829505161b342bf8b5b03a23afc43e86e90ab601340d0809719b606ec70b859b0af23d1a534c14d0a162a4c29a800d0b1a14242ef85e10b96050461781c703a239fc7068d930d4a16cc5348e149b271f34384894d0982364c3ca4e1385a6142c17285210a5e20344aa8a931c2200340e381d11d623a7c2ef85e1185e3a8c4388edb0bd215941d387cd1adb384c5c2415b85a60b3417582e305ce))))) (q (q (q (ReplayFast.packedGroup 6 0xbb41718575033e067447780069f130ebc2fa8a4308720f841f28469007a001c60588e90c3e0bfc2bb8f6b19b215a47c486d50bda3f827b5cf6b0efd3e262e68f7f99b224147c44b51978a0ebc12a81cf16a22f8c29784c91b42358c266c5df07c1132626684c918a12d460e78255178a0ebc2fa86790b963dfc2b788cd009a1ffc7e384b90212040c41b8b511d2e0af402180709f8f073c2fa85cb06ba0b744208d3d11413dfe2fa81cf075e290c7dc8a3f0a6639c42ef8e8d07c93b6606389389c8b14bc12a8ed8978b3f1c2968bc51c8a396e2fa8e5a9c8b14bc296850b1fc92fee3cc8e450f092f167e384a90bea2f141da8cef13c12f167e38bfb1efe161c2bb8be30a5e38442fa852d0a163f9c7ed877b0e8a1d9c3bb8301025e13be1ce81bf178a13ba7edcfdb0e8e2da43b44f7f8bc23dfa7edc31d11d217b42e784a9073a11c47eb85611fb613827bfc4a90bea14b45f1861f133e3dfc18e8b5911d217244f04fe79eba1de25fdc5f51f8e14bc296850b04aa2fec76c8fe594b23f942bc85651fce1e143bb87470b9e33a27f3cc411c8b39143c84fe5952629643cc87a112f63dcc2e7895b1d653b660e785f517c612a45ac893518a20ef41dd8ed89fc719343c14fe18dd63eb27efc5650e513f760e98cb09fb7046c60f4fc79f8e19e62fa86790a66396e2ef8fb28cf317d41da853508660cd420689a31a7a0c2418285cb0bc23f6425b86791cb53f667488a0a9faf34fc3024fd58bda33a43a44fd3839e095442088a116a23bb407e806119493f3662087aa9f8f38642858fc70a663cbc7e4ca931c323f343ca8e291f921e727e8c7870f223f3e2b48bd29f9b38647e5c569197a31927e3c71b1c323f1c3ca8e290f3a10647e4c95b1d893f1e29a8e191f8b15a46328fc38e12253431d4f5d9eba1d227e0ccbd1f113efe34988d91c3526ce0218261087a26ca7dec42f1f651bf635586fc9f7703f40034fb3876a3ecc2074fb984aa290c0e78f4d0b962b9c25a8e909f6f079c3844fb5800601ba7d9c40d186a34f27d8c66d0daa0b1c3ef4fab9f560f92565cacb0a2d34f622e8d3d08cd1b9e14c88b511da182a36ec6dd0dcd33ee2388cfa9bbb07342f6829918ca0ab46ee4faf90a209ca7d6c8b50e893eae71584669f531d04552872a9f4f1d5c55287309f4b0e3c1b34fa38f5a1dd44bc87529f4303d439f4eb78f021ddc3c18eb70ef509460908250925f0014255892e9eeb1d9c3bd8f750e6139be00d8e6e86bb006c001835d0172119a4b9c5791035068e0cd897281b30ab43fd40a585860b140d180d901493e7e3b58755192e1cba752c76109421d8a33cce4906cd19364bd89a88c6b072c44986791d4a193431a4b2787260e3c5934f9d803600642c749dd8bea161c4ee4f9b8dbe224c52c8ea51f3311a47af8f7308ba15947cc493d805224f4233836f08c136f625485cb10b633be630833119dd063e1d78cef0ada2ac40c787da93f70ebc2fa89fb085a0cd465583e51446303400f80630056011a677c36318c233bc6de4f9986a2292a7cbcab51e423d7c3e48f72933f12a42fa801d06c23e542af8d5d030e042c2b5800507461bbc4cf831a9db3046c0034a4b894a292a764cec91db13e561b0890c9f270d8450a4f9185321dfa7c7c7e703220a9a7c6c0e101d602727c5cec51f1315a43024f818f521e047af85690bda181243dc47308ea0ebc21685f5066a38d4673830510f53b0e7618f809bbf17b46ef4f8780220df44554f858bea0ae40038d91877a36427c1c36f08cd19163228ba301ce38aa7c0c6451c562e8a7bfc4a91cae155c5f084e09de30d847784c37839a0a6c61b4817902e3b0a571c2990bda224c33c8c6504e215845714f7d9a8a1e42367c4530d9d3dee19882fc9ef32e8c5058203022e358a745c7850f0e1d641d38e8a9eef31943bf456794b21fd479f8e291ee6159c6324f7581ea02027b8c2b71c26001a3f1c4b506c61f8a4a3c5c5016e251c53447ff801e1ffa7b4c1f3147d3d2e55a8d109e93097404f8163040d23a61dd88e89e8f3c8444f877a9e6b17d4726c48d1c993c7e570877a9e37017c0034d698bea186c6b484669e233bac5d14f0795d60f8a4d2c1ad1349065e0cd819702c9361e1da8d869df71b7c40d4ef1921a299a6f3c3af016e077c6f34ee59a92358a770ce251ac5361e1dd83bd1b0d3b6e0c2810e9d7f032406582009347268c6064eb5913e1cc2756c43b185911660ee84589d4707741484e95835e0a32745c1cb0d5d22ae22e88ab08c53a161d3876a9cff23340ef85ca9cd31dec0e5875c991707646454de7806e379a712c29f023a07440ff4dbd8bf2001425a8dbc9c4712d41b1890c9c37227c3c04d11913e1dda533c5f914cd21e60ef88791a22007a68ac1d11a2a0052709c4b703ba29aa6c8c1df10f1299e6b18d9093f712d41b18a6691d312d44fd40998a1623a404c4c8d831e32324afc57f122d227636f889312be22744f84e0d809e020a6dcc06b060a001a6d0c0131b41364e01e8ba29adb211c3c64d5395321662677c467018e2df2674c2991b7131ee02e800698a3073c2708203095612b474a4b5989aa2d62622c03f040d1ec61d787b0866b105419a840e964b2f3c6b18b248fff0ebc3ff4c1f8fda246c00347ff808a1ffa5fdc1cf076a24d425584ad099a3a547004be389a6) (ReplayFast.packedGroup 6 0x33866808ce11a2319943984ce19a020a642f6856913692eae625823908e233843bf879d0ec20a640e58bab0e76098c12d8f6a99c3312c2508ce104c6096c6808cbf0ad217b467d8e8a99c3128438b8471053a3c2c384869b15861cc42f681cb1cb5312e3bc87950eb633842f687cf04b2098c3878f1d18961cd219ac5f5032e0cd44738fb3086e344472ec7810f2e1d8c72e873c9a230cd42fa819711ce3ecc21b8e190e3e1b8637086f98efe1d8472e873a8dc311c437087091f9e3442370c94d0d361b8456186f90e650cd60cb83350b5616b42f384171f621e5c3d48f5f12b13ec62d785d90f3a1e443ae8fd11f6232da19ac1971fca1e043cb87a90ec61e7c2f681cb0cca0cd439e8fb10f193f960cb8fe50b6a17b43bc877f19da1d5c5e986650eee3ec43984fe59fca3fa625087249fcb38640cb871f08e23d54384894d1fca3fa4051877e9fd3072c38b4fe59c3211c47aa87090dea0e9c3ce875d1fa23ec472d4fe1839a2b843974fd590661e327e2c8330b6e25627d8c43f0bcd3eae02789428347012410082031c92068a5ffc1cf077a0eec5ff8fbb12fd012601180c300913e9621b8f6384c6179a683cd071ea93bfe563889e9cc316ec1e34e5d8396199272dcf550e121bd41d38cb69b971c246ddc94d10bd2abe3bd8791155e1cda625c62f13d1258e180839d12c5230e71f88c31d952fc63bf87450eae378c3c14bd58f3a1d743a58de30f412f2601889fa978b1d844c587409683161c42049fb80060ef47d28466915718bc799489780d62b9a43dc74717aa1d62314ce5311550cd63cb8f5f1a1d065e3938197112e0cd45f1887b0a5a396c297850b13f629645648fe30c5215942bc8e6095931d647208e430ec927ee19a8897032e2f8c43d83af0bea12a42e585df075e0f841f28d63004a2ac408c81e0912f0cd45f1887b0bea14b472d852f032e142c0c78a59112e18a43a28bf10f0518a62858e5b112e174414d86290e8e1d2c3a98f630f9118a614d81cb0ba20ebc2ef83e108d218a47aa48978eb21d745fc830119ee225a0c7c3af031d269e11e824b0e5d267e4d38fd4912f1d5c3a08dbb0ec921ee19a852d10f6065c2978bf3112e1c6a380c7011801225e72d8a9315923f9a43dc1971d620cd42968e5b0a5e21ec44b87790e8a1ddc62081bf053a1e0c4cf873115862f244334897866a14b42978e5b0a163f9438a8197066a14b42978e5b1d6217d443d85ed17c6142c4cf85e1112e15dc2c486190b0e29ec00f831d1b7a019c4748bff000e03f460b85611781267e297825b112e162430c8587187e29ea44bc5f50a5a187c4cf884090f72a4c3ab875b0eba11c440bc95b113d16e609785b8831f12a40c788a6866b065c19a83af102e10bc4148d8b1f62396c68085331c62344c18283e107ca21ec7488bf31ac612dc4fd8cbf1e12158467a8ca090e3372c00f4817832e205c19a8d6b112e1d843bf829b039614cc3a7843910e218a638482470c51225e0cb88170a6615a46b5850b1f8a1d143ab8247053a2d9428887091895205e40b872490e31dfc1d78ec518e611a42b0804d07c1205e19a81971ad6205c70887211a0215a428588970ece1ddc3ab839d04762d042bb887096830a742fa861f0bbe2d04234890117512d061d78ec31cba0f8244bc5690a162d0240bc56909420cd42fa83af032e35ac28588170ef61e1c632839d0e121c2c4a6891f0132260c2cc87a10aee187c2ef82bb057a0f9400f8e2b112d205e2b4850b0bb22f143bb839d102e21c647f8870902f17d41d785770af2187c3c185df05760af400f881706c23eaa5e2c56916832d046324335832e3f845e283b51cb614cc19a8c37809e3dac5f98d011ad632fc2b48c650e12253433689f50e86176c4094bc5832e3f846b58bc50a663dac2998cbf1a0215a47f48569094214cc708850b0bda3bfc3ae874b186e1db27f4c7790eb61d2461b876a978b065c5e24fe1832e3c047d8c3b51cb60cd4219806b00da10341848305003e001c2f08f6785762bb2780cbc50e4a14cc6b5850b0ad23f1479f87450eae2d943848bda9d171d740e58cc09cb3091c56f4ce19ece1de25e2c7251ad63f442ec8bc50ad233845e9877699c315a42508c650bda1c24381894d0df23a2a5e2cfcb0ef12d461da846108ba30d475746e199c21d82266c37d0ae90d762ff8e59046d065e5e283af032e2f8c26685e1178a358c0cb8be302462ac452c852d0bea3ef41d788ef0ffe14bc5a8850b0cf200f400384ab06ba138418e8561150e0d447f18e11094a292c2bc86e114831b547d884bc928b0d5c00348ef895a290233cc1231c0235242704197978a0ebc477853304be17d47f084cd178a2d44477853304be17d47f08fe9029a296443e87ff0cf20ebc28584691ac6177c3d8800b1fd6001c1ae831d032e171c0e382df06a225143c587710f3a1cec3d58abf0602014c1218808928b17344a28604832f0ebc7f585cb1e020b740cb84670292006405c4feb83a628d42e58109032d3f861d78fe09fd30ebc2fa8a4304be19e429987ff10fa3e240034fe1965239c4026845d05ce15d41ef8d4890fb364c0ea803d10fa358a7c4c5f911d20d7418e48ef96a22f141d7850b0a6a10e433c8e1111de15bc02683e108d23e227edcf9d0c3d3e264b38a5912a23daa477c5f5075e142c5218f89009a)) (q (ReplayFast.packedGroup 6 0x2a962138aa49a6b001469a4cfd88d633f2650c1cb1941204e0e48812934717244d148118bf23e5220dc41b10213dc62c48f709dbf17ec76f4d158bfa345231ec5f50c7939b62fa8e6c9817302c63049798bb625e2725c5ed1c9535f60e98d7c96e3067c5b84f5f8752376a44cc4b311313ce61d68d129a2f129c68b4e5d86fa15ca68fc4ad1a3d358620f8d609a5b0ebc6964da582822aea534c5fd14d126ae2fd89aa8c9317ec324440187221002601c1d31b4910262048c0297cf0b3c5f34c13833e304a5c2c1cb0bae11c42f68b85120d38fe6458131057636c270dcb851ea936f62eb88a29b731ea43cb87ad08aa1e32684c5c50776209a557c40f1a1210524dbcf390ee525863c8873501b21daa49ec433081e36e4206407b8c8601ea22ac56313890cd619a876a87132abc3ae43358f221d6c39a89e9117e2582137c9b70f21029622a80a5076a0cd40cb893d04aa306c2f1840f081a17d41c48fb31a7a2ae44d1830904de232a49ec455014a24f42f185f51f6524f622a8239014a0ed419a81970866103c206804f06120c142fa8d3d127a12a42e581c7044600ac0038101020e137c26e83330ac215b42a1861f05562f2c0b48bf31d6233bc7af8e1b177e38fa677ccef0ece1d1414e85db025e06fc3804cef98ca1c24387866d0c5e2a342ed8218927b24f44658367181e3f2a4d6c4db135a0b7a66fc5130a2a1d1a22accdf014a0cd40cb85e7086e0ed422a4cdf814a0cd40cb85f50e3e3ac42f3843713de0ed472e8cdf1b7a3e6c3748cef0f0631043bb4dbd8bea0cd405283b51b7933be74f81cb0cca387266fc0a5066a065c2fa871f1d62179c21b89ef16a234042348cef19be344474f4cdf9a0217b414c8f550e121c2c3878661123e18bc66f8ce499df17d41da8197095233bc2e5882702020784017802b0cb60c644324cdf99be383a7e5c37109b519ee2fc867a9847046c61143c588320f127e0c37909b53efe48388d911753cbe11d82430e5918fe07a8053048618fc06c40a5814a1e5c7af879f0b9e10647df4eff8bea3f02052c71f0b9e0294797871f014a2a4c23885cf1dfd3cbe3bb85131e5d3f2634d88a29f8324d41de83bb000e3e6608d88269a1f136c75589cf9e262f842ae446384c22c62052c71b0bea0cd40cb85ed014a118c38f8cb3139e0e9470b8cb188e2343a4e7cdbd05323ac42f689cf0e121c2c33086e31f321c5c14c85ed03962cd439b873f0bb2129472d44638bea09540e78b191962068c5ff84630cf712a449a40a58bea0cd40cb8ce10cf6259411c838917fa306c052826317e611c456f4d0f8b9e19d47aa40a59c2e02921c4c5f507061714313839f071224e25fec34d069e2dbc1c989399cde187a33dc33519c2105c21f85e3014a11542e483bd077632c400344558bea23bc22a84a919de307a22ac5f511de065c13884630346171c0ea89390022003c063857308aa1172231c46108ce0cc41b7847d1a9615cc06882010b8e075422ace9b09b509c62fa801b1f3a187c0738ebb08c2119c198836f0ae60d9c25584da814b38442f685f5032e0a6405285c5074a0ef41dd80731a1e09c41558fb10c3e2f342c4801f000e115426e8b7d0a8602a422f80cd01e1115668081150cca2fca138c5ed1c220a6405283a51a1e2ff41dd83bd0b8a19ec68082a30bea09c413981710142115430f8bcd0b12007c680867b0bda0a6413980a100e6173c0cb80f1000e03ec06684630a86137408a8bf3155e11c445188d91ea911562e285f50c32157c4c7845516fa3e0606a80e101f1343e68085cf139e1c2438786610dea18bc2528ce5166a1cfa052c2991c2217d405282ab0c3e343c7c08fb11f8233765e68cdc9f8334042e789cf1f361c2433f8661166a33927d8c2ad0e5d3e060cb8f9d015202cc2548cef16fa001c2e58e4782021372687c5f50556187c230846706de11f41c780cd125e12a42c485cb003e03c40158072814b19ec68082990bda09cc05080a48cf7173c2f6867b0e1e11c47aa40a59a020a642e785ed088611842348f550e121c0c387869b10a218bc138827319ca2abc1d386f51f3e129411d80a499c33d746258cbd84c62c62625cf1d0ed61cd41218c4a925f1184233836f06ce27ec4974c4b8f221dac39a8ae1186f22fc06c4bab8a323dba06cc1cd048603624b1c6a50df321bc45146e18f2a22c43ad4335866a1b8412a825f04c2258c37c8f6a92c738643c08f810e7a1dcc473c70f0c5e338a37cc3350dc2095412f8e1911ce11c437c871a91cf3f9c3cb46e1832e179c37087a90efe239c21b843f1f91239e70c8e291d8a1c3435f87090d361e542f384170e7603d424e839d0f16239c349879c8dc3065c2f38417186e10dc21f86e108e2258c3c0879f0f1a17b4687496388e238647e883a712c62eac3bb4c37832e179c20b8e190dc211c461b87811f021cf42f68569053203d438686bf093a0e743c688e70dfe1e7a61bc71b1c321b845d5c4710df317b47e046e19c321de47e58796866b0cd47238c4b0dc216bc5d586f90e7619943b04bab8dc20cd412d8c371c211be637085ab1c320cd47238c4b08e232f47aa46e1866a391c62585f51c32065c5d583b519ae0e0c61b86f91c8e2eac3708c4a986f0ed419a8e47159a10dc1318c37081d1b8623882390dc210cc1a78d8d19c21d5c6728bbf142d) (q (ReplayFast.packedGroup 6 0x11fc6cd871890eb17f425486f9101e161c408c81106c220842af87ed1ad11be65d78ff08d3f2db40c446678146217c75886671fda1c24375871f0d3e1d0428a88b508e23b042b08fe88d3f3ac43338fed0e121c7c34f832119be106414e84710c1216c416386f90da51a7e38f85d710be199c7f687090e3e3ac414e84710c1216d4332887508e20a7434f48759b0e1caa34fc419048e1a7a367c29d1535199e38b86cf0a26199a2ebc29d0bae0f1443a88f0932f12ac00346cf8e3e199c18084191b7a1a5c41a868b00a2265a333c71f0bae217c7f687090146199c2978cbd156a0a745ed8bbd0ac21e3c2548baf13ba137400f81151f9d199e6de86a10cce0a7423889210b6a1b3c3894dbd883236f26c3c74719661d0a57ec259194e361c0968afc9fdb1c5c38f85d71fd93fe60e486f49fef0aac7f8cbcd1fe1361e2fe8d8696472c8c5ed4ff58b3624b41654d8792aa09646c34ff38ac215943cc8fe989522ebc4ee8fe89fe33f4400f485f90be1c925afc1d7115127d65af89f48f9315e41ce87c90a2623fa7f7c8cd15f5217e390871f12da05ce393850d02e6217c34e4fed88323f227f4c01f05723f427f3cf4b1f6f203c7e8801f175f3edc0ef80b7175d3f3e00c848d1f9e3e127f2c43f1ec714cc7b14fd18bfa006424680b51b2219240038fcf86c60bea7dbc5fd0b12060c7b884b51ebb0d8c2af4f4b8bfa122c5e683610b0e20843f68e6d08ce0cc426682850ab13cb62508d069e030cc42664ccf83ae08c466782369dff384c0038c6d896a31b243cc70915262a3a40ac5fd003202d4230846706de279c198847d0522034443c881506ce00140c44eed8a5e2d9a759c52f10d920fe0908c230cf705bc0b581a702910fb643783c481471c9c38d80a307da1c5c052848d091612842d2849f08fe19ec3c8879d1e423d1c41f82990e1a1c3c3b687070d7e18bc3a588df19c6097c4f68787087e1cda33dc5a51fd23acc33d483f8bea09540e7893515f60eec41f8eec9d6716942d8829908e2182472dc7090d360f1233dc67b003d028e393871b07da028c38f4e45806a001a6d6c73b0ee21abe45b867101b1028e052847f0916123435785cf1c8a1d74790801f1e8e0a6415d87090e1a1c3c6d6894d0d7e18bc3a588df037e1e1c43387371966028c3ce4e45814a1234245847f0bb21c5c1d385cf0bda11c420c801f0576228402783f50d4a21bc73086c0902f106423885cf102d2e0e29982590bce186c00f843f026a08d411781db00e11abe70885cf17062a4c3578f210f0e3d1c658c8f711bd1abe2e785ed074e1abc0e68d6717221da2357c6af0c6e1c0c1808f4a970738446588bf308e22e0c3b68e1b96d21d2a5c1c5ed1c222e0c1308b191b6b3dac683c50d12a12e0e20c85cf1706341a658c5cf19621d743b68f47112a1c3c21f862f19c61cda658c5cf0bda0e9c6588895082e10fc5c18d671a0f1cbc44f8ce181ea2b6a5c1c3a70b9e17b40e686af0e062e0a658c5cf1a0211c470d4b0d839a1bf445b48ab8a1a262c36888e08cf722ac2548589161a095433d8e451dfe2c645ff4b0d89521e4478e876b161a0734549878504ee2b8c191c3010a261a3c19148ab853217b45fd8eb31cb6338438782bb1b5a22aa586cc4b1eba10fc44a47e38d9e1cea1f6c0a507da1c9c3f187210b6e16c40f1841919611f8e25085b708fe1de471b87950fc61e4472d827715261e1479183010a262c321f6c3ed0e4d32de3c18a591e7e159456d860487db029423f81e307da16842d78e110bb232dc12d87911e423d1c38686bf11be1e1c21f8cb31e02179a65bccb70f210fb61f680a4971f15e422a4b858ed21c1c3a34b2b8e0e1c5242fc7fd10bd25be124872e91d715e43cc43ed96561dec3bc8f3f083211fc14e88eb07da2e3c3988cb3163208e420c896f053a1a7a475c5d119da1dfc785850d0e1225344754b2b88fe1c7c6da8d07170a3c8479687090e1a19b435f88df0f0e32cc58c876d0472098c5954b85874e2e12683c5ed0ba2078c5c283a71e421e742b48d069f37000c00281e091030ddc1cf47e3891a122c2fa81e30532174423f8e170e6a312c07a8b2108d23e6c3ca84a915f628f4792800711021f8c13b85611f67126c47b8c649e4b007c0ec88411e4a172a440c52d000e0b9400f8841153e04d44404f9b8e6a09242f687cf0ad214347db4e5b996633826dac5ed039617440f18b85074e3c8472d46e78bda1b9a43cc5fd10f1099e1338db49b6701b46d94c6b885631aa5ffc3b517fd225e00088968993132c2644dc38576370a6f0c0ef1bc124ee2fe893a9f2b17f46c847dd8a2a1f726d3c58d1b4d37360ed8dcc96e3304c5b84d2183b63482343c5f70d0d36767158d9c935b12ac4d64b89883e2e2267dc5cf19f521e605b88789b0312cc6c04211887e0842730c5a91cc12b262728ac88e0308ec380469f8bae1a7a674c5ed19d112f670884bc9e5717446854e659d623caa3faca590fe90dce15c8372972310945c8489783b6225a264c4a7099105e62ec8178844f07441134e2f81ca39926e1c58d1b8538262598e2e9bc300646f04b359632382232cc5d50cb1285e6b58a168d9f175c59a445188a21b3a470c5db11c10bee2fe82fa90ef004c43b4c9187be32423eec5db0fb937f60028dfc858f17641634d718bd235c228bc5db0a2d) (ReplayFast.packedGroup 6 0x1d6a404ce9f17a607243c7823b1011205600e85f5090e0ed47d28dbd001601bc4328aaf1b3e0e4c233800713420a0c2f185cb021205b2325c0a3090e029429b85f502b62d4413883b5003e0adc5d789a1029a259c5c7865b0aee06c46dc8bed0bb6143423e836f1d1e0bfc27486d30daa1bac44e8d528a6f006c40282b91fa23e720adc0a3090e029413885f5076a075c6cd89550aee056c4a385370c963d2c1c7814d0cb63a7c22e89e713ea0a745ad81711ae1192e2438d9b1976315465385e31c6914de00d881482b7028c24380a50a6e366c2bb82b51f2a09c470c825902b62fec6458cd300da007c0a68db90c7a11a432d850d1062192c3fe85ab1875196e60c87948c971434418864b15f909c60518487014a17d41da8cad20122d441988271189a314432d817298a3028c24380a50bea2d441988c4d1cba06246aa8c0f18a2279c534465b876a24945e682830cb540362fa8487076a38d46de840f061e3c6a626c487056e2ebc7ca8e5d181e3552138c0a3090e029480483b50bea32b42978fa51b7a002c1388c4d003a05242f18db0989b007c15b89a1197606ac62642718bea32b400d8fcf04e140261da85f5195a121c15a89551f2a265a7bdc011001e15d2757c1b50abd35561da85fd195a172c0e8812509ba2f8c3f74b8795ee001a559c433170d1226032825b15662a7217ec3b50bfa07442e58af7000e02dc17e84891aaa007c01981f91d2932b62568cac9d2b3a541484d87881e103402f8305181e361a652c2dd05b23a3a628c4ad1ef6303a4a3c3b50bfa07442e58c5104aa225c6528103000e12ac7a68c8d0092251a747c3b51d5e119a5afc2fd000d2bde0ee8af685671dc439d90090ec1056e0ad825903ae17f41da8b5f082a2abc118813108ce0acc46980b71d1d056e12c8cd302b53fb632080828cbf1ccc39f865f0e7538861da840d081e38841848feca017402c3c284270e65402e212842b0e6936f61da840d081e30d46de500983921992803c77112f21d3a802c2610419400e2998fa4a0031cd4121876a9fff14bc12f883e9ffb20dc46988a09ff709645c34ff38eee1d14635873099bf337c3a8851f0f193dee2fe80a3076a3dec5a84ff183120a3a7f6cb4d19ff119c67f84609b73259c6dc4fe99f422a6424d4b8f971e1daa7f3cfa1153212727e9cfc90f5927d63d6876513ea1d4a666c34b05a633327e6c78f0e7e31ac3a94cd383ae0ac46694fc98ea2158c4c54f97847609043a04de38eaa1dd46f18742971f259c3ba87710ee62e3c3b44aa58eaa2a9439746d18da21f72750c11f09b938861da840d081e0b546decb4d08cd361e656800699d70ed42068c3508b931de0d5816c98db067c154424f80ca093a628c1d7159a096c54e8485109d2fee2fe81d718ee096463684b7000e11e405b806b0566196c559c8d3046514de21b83b5159a019463b848518aa10420b9cfcf003d059e0908e2081471c840b38ab3029a028c0b987970f2a1e643a4850d0af2262c29b86e893633e844d846d98f521d3c3d58515037e17a42bc89948b231b643d540a382e6028a137c2b51915028e2c88ab302ce028c3cb87950f322fec2ec850d0af222544af8417087e1904369873515fa03d43b5826f19d505ce55981671c3205cc628493b98d224ec0034c51874e3a843d54c198f523f343c54bff91da262a4a3c1fd05210bf605b85c50bfa251c17e84668fe30e9c3f84ab38146059c7f346ab991a049c0cd8a6885fb0d6c6124275891a3e120b3c0a30b2221d435582750b8a12ac2568ab302ce14b45498bfb181e306460784ad0b8a07442fe8e0103fe00d414a829f17fe0bf423f8e9d0b9e0e9c23886930d2e1a74345891f17763872559c6ab0146164443a812115661e5c3cc876b1fe61d245dec5791b0d059e25684ab0b8a028c2c88c0f02ce2ef460cc2611b7a004c1988c4318d20e341b34bbd895a12ac2e280a303a217f470081ff184e179c01a829f08820bf41778a5109c60ddc60c4167816e07442fe8e2104be0a7c17e848b091a186c00f8293034a06b40b34ab384ea12b42e286ab0146164443a8c0f0832048c70880a303a217f405b82fd044e11fc246829503fa00cc02780751566118c35286a90caa224c36b86bb1f2e12542e78bbd153109d6051859110ea07442fe85cb077a1fb408d82750a5a2f8c5498c170ac22fec43b8c511eb121de008887698a30a545ffc5cf08e22e964ad860e92971b643ba427589ba137c1bd827510ef003c2b946ab8146164443a81d10bfa095415a8ca711421aac25584ad181e3a4405b8877174a0a4a355c59101460ad4450804f04aa329c096866710ea07442fe89dd12aa2bec4a583a507762ffc7dd8fd3184626fc659848b0a162f8c14a8d9b18a215dc2b086ab17f72fec3cb46ab8d561eb436cc5e90dfd1aae2ec81790db21b5435586eb07ee0c0445a87469dff12a40e8811b1db536f60e885fd05fa02dc52a822703f200ca6c3c5150fba35a636888b4976b098442f49dd8a5e097c6ac485f83a230946138201024600fc00a45918b221c82408c5131769199e5498cb31c2d1646393885f0cce1c7c05185770af216442eb876509522ebc3fb8baf0bfa187c15c8811003d16462bc80a31d6215dc2fe85910eca1d5425481d7056a2bec77f459188e210647e485770d761c245ed8591092a)))) (q (q (ReplayFast.packedGroup 6 0x123400c801b0bfa09d434f83bb03a2118480d83311fe100d62fe80a3006a075c15a853f01b6000c05b8a69051a122c00f8da3175e095459b453f896604fc1c08ca70bc2140a06dc03503ae028c06d8d090916007c2f08da281b700d4051902f0916007c2c68007028202be2588502806b17f405189e708fe121c24580af0a5214842938a9314be35ec00183bd03be02dc00f86ab1d2a0adc5d7829501b617842e58171166e3864101849f006a35140a685910a7e3f3252fc005003e0c5c2c68a5e9af7279c2438077014602bc2938529001a1484285848b08fe17f400f8baf0fda001c25885df0bc23c1471e8ab9103235163a487850f2a31ac39a4819829a386440c8e6309821ff43858d4490332744384894d0cc2130480e8760834b158c5228b5d0b3d02be4f3848b090e11fc2fe80a3103202bc00181df016e007c74a858d056e2ebc14a80db02e206940d69021166e141c24f84a705fe0c5c0b68e791af61e643a487951e66146c4af867e9cf309845024d7b9c32053470b85910a7e25263d087751ee617743f8453f8bd219a4384870b0e1e1a6c371862f0a7e0d4462184690d2635ea0b6c25f02d9206625981dd003e203c2c68818815f279c2438e7900ee122c2fe80a3003e163415b87ed000e28dc25882d50a0640847828137001a3a0405789489d0317f48098464815f02bc4e1903103ca40ca73cc9e70916028c00f8a1b8b1a001c1838a3693cf17f40518c6314d2279c28585290a42149c0068d09000a12cc0ee801f1cf2162c80c861f0bbe17842e58e19029a15bc15583a5076a01dc74082b31a2a02744bf80ff05220a5450d87ab0e9e1cec78c89d1177e0b2281ac6e90b3d345675f80f69437028c2c581dd096617f44bf80fd01fe045c28482911a2a0e141c5829506fe11a450d84c085672a4c0a6800d1c7a0aca740ca930556053400680af04f603dc04e804904020ace55c8e8105661e52740d0350e923a043ad503588e240da684c0a30a4229a45a58a69014617f46318d09003d115625184549a1317f405187ed000e335c3e34a69814617f46318001077a02dc634801f08ce0d841a98a6898c70adc68d49e7814640bc25985fd003e162c7428e8f0c3e0e6c07e89e71a12318a4f3d02f003e028c259858b0a020c541cd85fd0c3e3a1408280fd0266406474781dd029a279c2e583a5206a117c1488469052a40e42c88794a073053424190390e9209dc5d488ed0b3d40e60a68e1907921a6c384860ea06f17a44ac5035815e09ec7ac49e7a05e007c05184b30b16140418a80771d0a04cc1cd800d020a3a3c0ee894913ce02bc4e1903101ee40ce2f1809493cf17f422f89e7052140c605789c301ee025a4a4c441129140be2fe80a3169633360038311202e346c00f43118b160c442804b3793ca279c59b408b894e17141868433199a10442f3808b001140b62b18b92a057006481250298ad22e22813c391072a1402812c7eb0d3f1a7c14950238356069c2815021835a06c4281501f8dee001a80ec79520061f8a37bc5fd016e1bdc634501b93ce25a44f2c01113c929a6198847d0312034c534501986c2160c4104f83871e0e2c44c46f79f061bda80bcfd511a620942815015836614221e4ce1915260f222c8c5910f39200e03988029f9717f422e8461016a3f2c7ea501393ce0a3a808c30b1a851f1e18887c6a01f359c7cf500d83ba387a804c1bf0e01400e3b081c90ee120662fe8503027a041440c801e957328cc55c416d8bce0cdc0b649eb84b227aa4e2c76b0ed21dd43b884a313893f562828cbb0a013f4618b881d000d3f2e16a80069e97129c18b8e35104d3a3e1c7838b0a013a1628183930a0938d67dd85049b73117c4b4836d1f9535563758709116a243c3a94cd3829a259c307894f0cb525be797896e98c7119c05b8283181e172a628cbd90461313612c8cd298770e2c1a240db8bfa036a60cc4a50a792ffe28a88b497f70a746624bd38a2a2f025c7c3a717752d863b18f2b0f592d4643b8c6c81b7077c06d4afd97ca05ba55cc41d0f552abe11b89f597b20a4a4cbc89d0da5251e0ce812a902b001454f40a583ae17f44aa8665095602dc621836716da02923f2c65f0fca136a404ce850ed91996656899712a9197e26f819d09b5192e634800682b7098c4f640a580220aa2051c0a3076a121c2fa80a502b610cc71a840f05fe0c2418283830a6e007c15b8baf13423e542bb8cbb000e07746568d371c32335c0a6829504e201bc801864b0a16196c32f87510f5a262c44e86e88cbf197c2ed8cd90da6224c307895f1ee5197e3a18d6717fe183a32dc14d0db1192e2f3808b069d09c621984891ff6329c00485e11571056e0518487014a17d41da827102b614dc3258f4b1cfe251c32d81d1200a172c0378ca510ca2abc003839308ce040c4d0827b0092081232dc0a3090e02940ad85370c9617d45a88331003a070c1da82711e9639fc4a3881519be259c5c7865b029a11a44048e9f082e10dc0e4865f18c61e5a32fc1c90cbe2dac3a4465f8cca197a4a3c2710146121c052864b1e96196c0ad8b8f076a17d44b3814d16a211a428585df1c6a36f48068809186a0c3c1308a3508ce09ec7a94809928e121c1da8e35081e0bfc187804f1ea60aac40449478b56176c7ea87969013251c404876316c21eb24a3c79916c2) (q (ReplayFast.packedGroup 6 0x2c0f5864d1482187c4fe8cdd0016065c1d78a5915920a744b7892f003a0e3c22e8cf108d2358c0008921023e0524385870f02d2247c31781bb0e0a3872497c197075e201c65d858f125e178c0d58e2b02d226441f14a41875e39bc52080e7179e047c59584a90ada1372595c0e71d7633fc255865e948339bc1d782bf11a6116c0d485e302d2047c5e78d631d2519364fe81c1032e0ebc2fa8a331cbe2fcc32682650952179c2e58a410b12161c00f8aff08c22f3c1ec865e95ff12a405480b316fa391c0f04a41895217d430f82ab15fe174468085610ada33bc5e780a11bbe1dec76a876693fb002c1d785f51ffe23bc32684a913fa2f3418e901c93fb12a451083af11de39bc18e89fd000d193672f8a331fc612942bc9019053229020f5c00b03820ebc2fa8fb30c9a07ac30f8577165635ac62d877b0f021ddc3bf85132061316e68085ed05323194387862f19ca25bc4da4c1f800600140f08a3e965717d430f819704be24c400c8f9d1b62290c0a449318bea187c0cb8807179a0e3c233803119e1201e00f8cbb18ed07ae7d98e11032e0ebc4038d011ad624c4073846108d2404c384870f0cc207aa498cd010556116c11c8c4f18ca1dec3b387310eae014c07a88be900f065c1d7825f08b600640738db1179e3fac0a4445b9cde0afc4698cc8838317d4243848b091a185c498845a83730ebc403417782ee07040dc49318f6210f44988f6317e6230c2968d7a918732fc14c8c1f055a2cac4614c1f8ee61dc47b2874292631ec421e83af18b624c425485cb141e0f8c01b804103c22df477b49318f6210f4708847f075e28246b58c1f0ef61e043bb8ced060224c260fc43d1412307c69683af0ac2007c6658ef714e612d40038d631d7134b650483af1bba02842328d2d141e12dc25a8c39000e357601b83e4983f1d9c14c8c1e98b71ec4680843d14b22b2414e8c1f0476316c0ad8dcf1fc5316e0a68c5b0ef61e043c187c90eed1ec621e83af185a010c1308ee50f61316e0e682990bda05342b787b1159208ec4da47b1887a09843d8804d0bcd307e21e8e11075e1dcc3b4876d0a260e74180841f0a66307c254815b0b96283c0e38c2d0eaa17447284c1f8ed211fc1d78a090ee217342b48931971211a4403ceeb07c514ce74e87c90ee9116e24383af08fe185c29989310952283c5818f6b090e0ebc2fa847f0916123430b8533126212a45078b030b9628bc07c8c5b0ac23bdc6ae835b08b6123424585f5003e307c0038f09054600944034c5b80161c4c62d8ce304861a0433f866d112603646398f291ffe1d7262dc0f50ed21db41ce842309361aec35c86551126316c2d38c6492633ecc498871b0532383c39e872f0e761c1c2e6872b20763cbc81e4e0f9c1e1dcc3b884a10b9a14344a78c649f6733b42b4873b0f3a30dc3b849319ed624c43894f6b8ef61e043b3877720721cc2498c9311c1f338c340867f0cda224c06c8c6514a717343ce493181ea1dc43b4876d0b9a0e742118fb28c9b28cc72f8cdf1ed612842e685692032319414c87090e162e14336891f073a3ca42cf8a5301b21d0a299c48b090e11fc299864d0a5e24c46bdc3af08722c0c17889f908e6314c1cf83449263121c23f848b1c1e34047088931159217444b78d7b1d3a1594156873f0f423e8402988be8a6711fc243848b1c1e05344738d6b1af610e429985e7047235ac0a6871b207b313c6324e0f9c1e193481d8d0980163ffa326c009207a24c4684864d0af2397a81ec3af087214b45818c2b08e60e7a707c14d11ce383c81dc4391129383e74189310b9a3194385870f123e18bc7078ce31c3930de61b8ce291cf05344b38fe311ce397e39e87510f3e1e043b98c37193d239e7b585790b9a143472f88ab0e8a1cac4738c64a073108407a8301073a299435b849a90a7214c67241eb8c5e33944b781eaa067404c627cd010e121c3c330862f189e3392818c4a10d3140be2c3880ea03b27f4768501b9652133c2ac50198ef61d9c3a287771f261cc2809cc6517b61d5a267cb29099e157a712c25f1c49265e66f8967132e1a647f84997897a1e744cb87a09fe31da43c588ab0e8d22fe10c88bf11193e4e28b85bb05813e4639d87710efe18fc3ce4e818fea182c2e68f908c1b1a043848ce5053a18326d4cecb0f013646267804c8bcb0bac54f85e51bad342666f89311a1216943268565094a33a43a84d7b88fe121c4988ac918ca1c2c48f8e0f047632826b8ccdf0b8e127c23f8d09181e0a2c74182951ede3f326a2c3af1e762e8a564cac90ec52f0634c8bc10e8d342649882991466290666f864d0aca290439e8751037e03d47fa4a418c9a384466f8a410dd6260c5c24c1198220e744c94c118aca3a743d087530a2e1cfa5ddc5d112052e862b7804c966f145c18085b71309210e21085151085145e18085d9025e09140298ba10a2d16162c28c108bf317e42c18f9294d30c5c7ea49e7904e2a7c092801305e9245e09c825919862632355ce8f05aa3f522c8cda9141514fe3bd87791c661d9c5dd873081b7158426d814c806b028c2fe80350036123415c80b50c3e37dc2bb8d9101b6001425981dd1c3e0a3414983a5076a0a5480d8171020a0a8463c88031cf20c5c282850b0a420f243cc8d710f290f260a6859107921a743fe891f122e354a06dc0b50572) (ReplayFast.packedGroup 6 0x1c243858b65123e1d1c3a8808793061d4a041c059075e17d40e782550b9623340418109000e0b74043813505a61ffc3fb8fc71dc21172043c145036a2f1c5738a3d0c3d020e12a81cf106e2d4c117405983820ebc2fa8059090e10bc6c5853705fe14cc0418e211a26361c18287b11ec6379c00f8d6b029a001c2bf82b702fe07744d0828b0aee0a544f28de306ce1174234860f0e121c2c36a891f1fa6176c66c40838382016424388290a6e14cc6c582ff009e10bc1d785f51b7a33ac61a87b11bce11a40aa8cad02b6303c0038cdf0b960bac1b981c708622684043857719ee337c2d887ad0ee61d8c2b280828b6316e414e8cf503d22eec33185ab0b6224fa2dcc7550eb21d047608f970b7105566c58829075e0204218808702aa142c1064533875e17d432741559ad605341d781550f5a1dcc3b185e9079b0a74663415582aa0f34263c29d198a2f6a1e6c76117f21d643b2889d0dd2260a0aac7690eaa1dd41ce829d0a6502061668e7080b307041d785f50102016421c852d05e227e46bd848b181e02dc233836b187501660e0808110ea020402c8ac9053a05543d687730aca17a411d81c9136909ee66f859f0ea105560408059159205547ef8729039208ec14e85e9136909d621e815a829317a430e4083839208ec14e85d1075e179c5f1827a80b30ebc0e085f5195a07443d885cb095609d4607807500b1020604181c1075e17d42638439029a02043d88f631ad615fc0a4876316c21d445eb870882930f340a4457f9ad6398c32d43cd8df21d4c5b5876482931dc46f185790ee902061d78e7f0ade10e40a48dd7009a179c11c8727029a35ac2bf8725115a1b341e686f90e7e1e847d0842101011be645687fd0e16342c38b457f8eaa1dc43ba829d0a1a3dba0a4c14d075e074481d85cb0e4e28cc2bf81490f562ef43a7414992ce14342e686f90e561d2c07a842100a605247f646f991561b762bc87288aff1dc43a187750b9a14342bc81490dd22ffa0a4c57f16c5020e0e0808302921b662fa83af098f2bdc263864f975e007c245858706c23bc423380b70fb113be07b80c9019a0f8a263c01b1f9d05263d88ac9053a05243d6878d17561ea20a4c7b11592055411d81c9053a15bc0a687b11ad610f41d7814904c6179c026827b87c211a40f5c90117b505260a68cc10cb614443a387c90ea5020e70881c1075e17d4005808303d62ebc57b814904f6131c3b1873d0f3e1dcc37c896f09dd131e5d78e110db23cbc26387330f0e1d6407a864e898f1b6479784c70e6e1cec20f83010ad20e74289832b0d1e15fc26044c7885603d426346d9975e1cbc3b487550ee203d4215839d0ad22c8c23487d302e5193e02981c91fee22fa13dc3af03a2389412f85cb1ac636c42ef8d9107c107ae393814d12ce38442fa815504f635ac7978ac90e3a0a74289839d0a661cfc0f587a08a6717a42bc899283d710ac07a851303920c043e4869900a607ac2bb8b9f117d09ee0aa89670106070413d87330f0e1e3c3c580f504861084029850d12be3fb213dc14d0a661f2413d873e8a67144c3d089830dd2257c3ce427b8856144c7128d630bea0c043e486990aee07ac23f893b179e187c13d8d7c83d73fa435b8a6482ab1da4299876c810738440e08a3319be07ac041864d02aa1cf43cf87630df213be07a805303920aac45f415599be0ebc2778a6700260e8c27785f502aa1cac3a5874f0e8e1d0407a8053094215a40e488bf0d320aac4d741558bea2bdc0df86d90b96071c09781550c9e1f5c10b82ab0df11b665d784b504ea0c6c76e464d8ed21d543b88743073a15a45b286eb0b3d13be2458fb6810707ac6b58cdf075e17d45648967029a020c14e86d90b96071c277875105c22d82277c29d19be28cc27785110bd215e4608874683d707041d785f503a2172c0418baf15ee28fc13a801f09162d7a041ccdf146607041d785f5029a39fc0f5873d0ea21e7c3c6877301ea108c0df805310721f5404141eb829a127c1d785f509de15e40f5899689df1cfc3ba87a10f1e3e4c3a941eb829a127c2fa847f0c363a0c7e685e90af235c47f8817113061b7460c41c18bea07040cb81eb087a1ec42f3826317e613bc4148fbd010e10c417888c289df07ac0e08197087a179c13187b117e63844461864d19be17d414e885d0ef61e043b387770e8a0c040df812f0e020aac30f857709dd21760f581c1032e10f42f382630f622fcc14e88c30c9a337c2e882391a022174766875090bb0a742e88d01170a0e7442e87070e960c0420f8d9890bb0a742e88d010eda107c58f8acf0d1d07ae0e08197075e17d40f5842f10523ef45a68e2108c211a442e892f895227e242ec42f0bce08e442e903b1ad6313c8098a1719d921762f382651346172c24f885d1b6a1d443d486238a3625420f5c1eb0c46193621c81c1032e0ebc2fa8b0305e235ec4fc847307ca006c73784a9181e38ac4fd861e8c4707040cb81eb0872179c11c8fb30c9a40ec6b5903d0ef61e043b387310efe108402980f509422574311808291cf1c1400983af1f3a2f246788efd1bad1c161d78bcf1ac63c1a326c4390382065c1d785f50012239c5fe836b08ba11cc1cf8e6f179907ae00581c1032e0ebc2fa81eb13fa1934520861f0e0a3e7425485cb15fe119c5e785431d411c160e085f5032e))) (q (ReplayFast.packedGroup 6 0x10f43d88bad0bce35ac0a6856f009a0f841f28469006e0164041847f09063b2438686bf014a02e4086c75d11ba1d6205cc24707f102963a588dd0e8d020e2fa8d850106187c15e8cf1003e026619e8f83000d020e6c2858b09ee21c202cc031075e17d415a895503ae1144279861e80630ebc2fa80590062121c566842f105201b40418d13127a36244208db3003e05e457c89a118f22bb40d88967029a15dc4738d6b160208e45ad8469052a15fc30787090e161c3c4a6891f0c5e130c4d8850d1f91020e01884871b1610bc02c83af0bea3ef415a895505b23d4a018c059075e17d401884391b12043404180a51f7235ac04c823904b617846c680b902aa1f4c5e6836108d20aac2458467014205cc3b187610a1a0c8a0b9c29d1e161c0c38788510c5e392c16280f50e6105565b787c08173016404c8d8d0bc2096c018810d1b1217d41d780831f722be409484391bae05cc1a5800314a1026602c8031021a17d41d78d8901063ee46b58af9014a10e42f380b9091a186c30b84ef02aa063c171804d000e2bec24f8547037211a42858323009a158414e8bdb0e121c3c4a6862f0132065e78c873b10ce1d3a0c7c3e51bae076c010823082ab05541718343000e00dc04f4155875e0f841f28a0f006e12d4003410d8872259429682f11b1a32d46bd408380b200c46c48439075e17d40aa825b04aa020c171810d19220f8c2348a591ad6259c2bf8ec912a21c2428686611b51043615a895503ae12e40868109155d05de5ec823682ab15bc02c80311b1210e41d785e7009a0f8405c861b02aa05dc041c5f500b23fbc0188439075e020c6eb4177829a10e42f383af0ade01341f0846914b23a04384894d0f6235ac31d415583ae114205cc5f5032e366c4aa8ca702122f0a018c0b90bea016401884a915f60ebc57c81550c2e28bc00341558bea0ebc25485cb00b202940c782eb10b502e62fa83af00b200c457c80a50172055411c82590bc6095466f8129054605dc23f848b091a185c50481b908d2358c2398a0f0b8e12d461c800707ca007c010835d0ac20fe43b0872d0eb231ac3a043f999422f6c3bf82e10e8905de02c82551ad617d41d78af904b204a466f85e3047202e405281731ce228fc63081c708d205dc191c7571d4a3d843b04177853a240478541738bea1c141d78059014a0a8c1f28dd715d62bec233854d0a8e154c30f81a1057607120aac031017217d41d7805915f202940aa85e7082e05cc23f848b0c36185c0bf831d1f7205dc59483d918de11940038bd903b62b9a0bbc2a31ad604a4474800703b62b9c117804f00422e8c2348d630bfe158480987090e1a1afc0bb877715561cc20bbc6550cc23b2c74585d907f20c0443d878a82e701641d78031014a02e40aa85e70bea2be40bb81731f721444009800f07463e2418d86ef000e076c57d8ae71a7a019c2a6801f04f70aec30f41738bea01641d780a5017205542f3817715f205cc0e7887d147e001a0bbc3af1ce20f64630417380b20ebc05280b902aa002c71f85f50a22004c00783a31f120c6c37788411262216c583800682ab14d40bf819681730ebc02c80a50bea10f412d85e70a6a065c245848d0c36185c504801f037204d40bb8d62814b17d415a8baf15ee2f340b9403180b20ebc2fa8031014a05e405c81cf04aa24d42558007007a3a5c100812309a21ffc15340b98bea0ebc02c803102f2029452c80b9064609ec2ef85e302fe055457d81c1153d055602c803101720c8c2fa80a514b209ec2f1817f19be186c20b847f159217441d781790b8e303c573822f17b200840968d4508d23b24384870b0e1a1b5448f86bf1fce05543c68aab0e7905562bc815484f72b2414e85d1075e05e413d829d075e27b42f38cdf17c610c41248373848e1caa191cac90ba217d41d78059006205e40528a590172002c0cb8373082e178c1918511023e197c24f85c715ce2f6469e846106a211a4764870d0d7e3f9c2b2844e864717d402c80310172029452c8373082e0ebc17583d91e06117442d82ab06a2172c24f8ac90ba217d422785650f5a1e0c3d0878f153218d4191411f8a22047c0b7819909c514461d78b24889f1f34385870f0dc618bc394853b149615dc6a08e3886e7065c564829d0ba20ebc0bc85e704f708e412c8cdf06e62bec24f843119220f8c2348ec90e161c3c48f862f1362159466f844f0f1a0e7413d444f829215e45e0874a886317441f084691d922eec38485af03961b5475b4373875e375c0e0c2eb000d05e60ec880a814b01641d785f5056a075c33280b71f2a22bc2458451014a381c6c940b980b20ebc2fa843d04b6179c5f183e107ca00dc33281970916123430d844f063a007c5438ee6806301641d7814d0ade00c421e87b104b6179c564850b0a6a01341f083e508d200dc5ed87090e161b5448f80b9032e366c6538577025a354c6b6815582f2260c3c340b98916123430d844f063a007c6458135000e08bc2e382de806301641d785f501062b240aa825902fe00c46cd82b503ae39fc7ce8071046100c602c80831592055412c817f029a296401883510e4e1f3438586e314961ca2018c3af0bea117423384750062278c7ed80b882ff122c246861b003e04d411a822f03b628f20aac29d029a15fc0aa8b610cd21f3439f87530b6a0924288415599be) (q (ReplayFast.packedGroup 6 0x20c1f083e5029a11a408687b104c600dc6b581430bc2047c2bb80af000d04361d7808307c20f94234814d007608e402c80310bea043412f8dd71ad6077c64a817303160cf428c81e8867b1dc40bf876083d317a424f895083171dd40bf876482e71da40bf8758821b099478280b9807a2d2a041c5e3007501ee1d7803b00b2178c1f0807b0f6235ac2298469029a1234245847f007608e401885f50bc2186c228801f0b8e071c810828f052a183c384870d0cc21afc0f4810c80f70ebc1f084531ac60f9403d825f1bae186c0ef845080f717d413281f3053e3a543fb403b80620ebc2fa803b00f6129c290888705d6172c1ec8e07005e001c0838e851d0e141203dc03b006201641d785f5165202e421e83d907ba381c57980a100f611742458e870316120c52f847f0bbe05347ea85c7141635ac3268ddd1fe61dfa03dc3af00762ca42fa803101720f648068ebd1cda3a1c2fa83af0062403459483d918861fdc2c680070bbe28da01dc031075e17d401d807b094e148432f84db1ac60f9c2b983711dd501ee01d803100b20ebc2fa8083001601ec1ae81730a522eb420b833d003229640a68db107b615dc27d85cb07f211a41f3846115d607dc0b781bb1f2211d428c87690f0e1ccc31f877688eb17342cd89950dd2257c4bd43f99d021c2c386870f123e1afc31783f9073a166424e8519086303d439d43f98ed21ccc671877687b717d430f80e719fe119c16a8a3682e701ec041803b075e05cc2f383e114b205342348e810e161c3c48f862f0062120c2fa805906ba0ebc51983f919ca28341ed843108cb00642fa861f01ce33fc233800509620b545d343db8bea297c00f8cf1000e163468d84b105aa40520b9c07b010600ec02c83af0bea105c0b9845d0c8a0d4430f857714b205345198f9107b61dd43d087830c7e1cfa1edc5cd113a206c32086e31cce3dd20b9c03b006201ec19e80190bea01641ae808308d20f6c2ef8172889f120c740870b123e1b8c45a8d5313e21d3a0b9c14d14b2120c740870b123e05cc7bc85c71926140c218c5770363166445a8b1482e71c2c48f8709129a15bc0a681c502e606c400284b30aee0c5c280433d8bea00c402c833d06bb162c49c433d8bea007c2c68d1b0366177c2839017025312c418b407b8062122c246818b08fe00ec02c83af090601ec1f0814d08d2029652c8e810e161c34387891f0d7e18bc05281bf10721da464f877680f700c4041848b091a062c52f803b02521ffc5068a49000e00c420b80590bea177c25883af0d561194234814d14662964740807b0e1104a623f841700b205346b58a331f223f346278c651a161d5a05ac1e1000e12c42e5403b80620ebc2fa900d0076129c29088870b963c1432f843d03be2a7c6b185110c2e37bc31e848d026e007a01dc083016a0cf4018848b091a062c2fa83af201a00ec7828a0d1b5500ee02c8a55091a122c1d785f50252077c05b801f00663a5415b803b16da0aa2094c5f5075e00c48068129082e123423f87f7000e177c25886ab2042408c1ae8af507cd0d766b5856f029a120c2348d6303420a5430787090e1a253435f8fe912261e2c555873a867b0ebc1f0861b08a2077c0e88dd6831714a45d68617003e04dc69185070962100205ac0590106002c0c5835d0bea0ebc018833d0bea0ebc018900d00b2144421880b48107016401883af087a020c5d68a23091a00340f28c2e816b15bc0078129016a36ac34340b58bea318c30f858b016a007a1aec0310bea318c1d785291b6204cc218800706ba12c418884751f9510c61d7800303be02dc7c2807518d20f6c019435d8bea001c2588ccd057202d605a88028317020c01883af0bea2eb40c5833d9e0a07ae5068b4a83170ebc1f084690906053402c8d6b0c9a28cc38b817f83920a740f5408380b200c41d785f5087a1ec45d683e1029a00346b5846901063e3430f8577023f120c6aa894d03621ba44498ee2810713bc617405980620ebc2fa832300b212bc2c08afb12aa001c1b1890d1ac631bc78840598bea0ebc018832300b2096c12c82550106129c57d85e5000d020e02c8031075e17d40418b29023e05fc2458e87031611cc0dcc5e30371062e61c87f70b1a2bba0bfc5f5010239c425885cb04421784282411f965217d41d78031064625542588c3908e639da041c25504b2096c04185e30bea0ebc018832302520f841f28dd708e62bac0ed8021023e122c246801f05763ba208fc003075e17d467f801d031607142b78ea88107095412d82b503ae178c1d783e11bae11447ca40598bea0ebc018832300b2002c04184a70a4224dc57d800705d62a7c0bf811e810717d41d7803100b20c8c0418b2901720f64703845d15e639b45ec85df1d0e3f5430d8a8281732e842f340838bea0ebc01880590106002c05c833d091612342ef861b0c2e007c0a08ad71c590cf62fa83af00620c8c6c285df0ade063c0e281730ffe28347e3800682e70a8c16c8510817300c41d785f50bce0f940b980b90916123451e8ffd1bad0166018843d110e0162191c1d91c3d0b660c58e7a8133026467841b18906354c2cc859b178a3c6450f8b14831f04e46d8417380620ebc2fa85e714460f9405c8dd7039e3f1c71340b983b62bec01084f50465020e15a895503ae12cc1188da317b21a7a02cc031075e) (ReplayFast.packedGroup 6 0x18dc2de82ff0ce60544283451188fe2e0c2c681371a463f94680849f015e0bfc28882ad07120e9c299c5dd0c6d14467f28cb90ea913ee05b84fb0eb21ddc3a38ab51cb113ee0a6896d09ee13ec5228761073a38a458744fb8ffa399a27bc77f0e8a06961ce81a489e700c401a80a30916121c3cc8779066a020427944cf9cf2385a040c0310146163401a848d0916121c2fa8521094e133c44880811d0e0eec35584db0cbe172c43b8e5d1cd513ce27a87950946158c27944f584aa073c6d144f389e61e1473c8c4a89e71e54190839d016e1d242cf86eb1c321b2219ac7910b1a1d6c14b83350a42129c281812d028204dc3b58f1d0e92177480443358eb616343ca84a30ac613cc3c28527066a050428185c71b4608e437043358eb60a5c78e8b93066a3f943a444f3864219643a480b78a5202da267c4a71a2e148c09e8fd50fda0c1c70144c5809e0fca057c52b015d130e00c801d1bee12bc80b447589de025a239c1391ac90886110846688a306245ad443181ea2c8a1b3c2bb0276076411b433d8bea2bea17dc011001e28542ba83631e1d09ce2988d8284bb0094003422b8a46129c32f422187160b5467f42199f3a039c30f41f1894e32520f4c52b026e286c259850283c3127c2e541bb801a02520dcc4ad023213720d0c25d1ab1026624385f5003a0c541ae8dbf0131062e2538e8f1196136c43b87e482ff187c1ae817f0962405a0bfc61f057e0d740d983170a0d05ce00d83da82bb187c0ae82bb0272007c1c5850682bb0afc1ae80b6809b134c0264129829a296444986df1c9e25ec4f88f76821b224c3fa40b78b1a04dc28181290a0d020e3b48b950e8d01ee25887c7003d016641c8758807b129c1758cad1ead00ee2588310806300c401d803d090e244201ec03b087200c429383af1bca281c11c85f5007a0164257858113e614042818307061608840838007004a288401583e507c635ac1998469141e37dc46980e1012e3ecc8194059807a00c401d8a070a4e17d404180590b160d746b282250c3d0166041803b00620ebc21c8de50a4e053401e8a07047217d403d82e3192233fc02383e3014211a402c80b3005e007c27785cb0b1a369c68d849f0556234c2838333012e02dc81d8a591d0204340ae8703053216a47d7415d8fea1c0c38788510c5e043414c8fe104e504363bf86230e8902de6b580a5989e3b2202cc439075e149c5038de5029a01ec64883e31ac611a41718cff008e232c2b7823900b233c42598e1f02160c8c080810701ba074c28282a31ad60ccc0d0809703763b24387862f19ca214c14e82cb01ea3ec43984083807600c41d784391bca149c0a6803d140e17d4245848d0c2e01ec1718083000e12cc70f81070a05020e21c83af0a4e281c6f2814d00f632441f1845308d213bc23f823901062bec6c4826b04b6127c6b5814d14b2029205aca0310d6287a052cec90e121c3c4a6862f014a0a6405a81bf0596188c21840b58e961cac3a080f508422c82052c4c50efd020e21c83e308d237940a68527140e08e4041849f0b8e00cc0278a551cf23d8c6b58ec90e122534330866d014a28ac3b340a59a02029410c85dd13121e743ae8a030e9502962628abe8107007c2e58fd50a0628840158333026e2fa4132407b847210e41d783e107ca11a4239839f069e306c6c6808f1ad640ca01ec03b087200c42938a07075e17d480686d9007a318c03d801b0b160c2c6b2839b1b3628dc0a185c70c96001c7b1815d016e01d41a583df006501ee1d786f700b33b1c1d783e108e6001c1cf8307068900f636c85f5075e00c4806803b0872149c245848d0c36007c50d81df016e114470383e0807700c41d785f50076121c4148d8b062a0c4c01e8047095e16044f98df7038e30340158007055622e411588d3202e3bdc69185211d8615846b584690a1619347cb817f02e61d5c3a0839d15c640d2023cd3d06ce33fc0088ce6807b00c42438d8b06260c541d785f5201a1b6480f403b80620ebc2fa8059007612bc2c086d9008e122c246803d003e3a1c3e28891099e155a023c581095e17d46fb835d18160c5c5ef85011c1206cc5d3403d80761b6401883af13e6160425785f5091612345078a5f07ce3bac0128af08077016401883af0bea00ec01e84a70a42172c023807b05d602041ae8cff1d0e29a4017850500323f44649408189161234534407b875e197c26f8d6303e204041f3802503c1011e2fa83af0062129c2e58521201a3c140ef800705d6197c26d8a9f1ac609d41f38877008d00f6041803d0076016401883af0bea178403d80811ce2000c00284b10b9634d412f81e080f700ec01e8083165200c42fa848b091a3a1c03d81b8810700f4594803b00620ebc2fa85e10106318c73884b106220bea041c03b007a17842fa83af00624034594848b091a3a1c03d8c431b563f5203dc473187215bc0268fd4807b01ec01d805900620ebc2fa808307c20f942b78d63007a1ec41318037054602d470f810b020206840e2801d0032297a01ec3af01060f9403d803b00b200c42fa80a506ba00f46eb8aeb000633fa01ec3af03e600f42e58e1f1b5502961d7808307c211a403d803b00b200c423f848b091a0294294825f1bae185c001801f062e02be09b8506814b053424180a480f717d41d78031201a00ec02c807b18c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186405180250bea00cc2e283a50b920eec1de801f000e04fc7c18e851a46177c2f0800d046601ec2348a931c321c7c1e3869b0e121fd203dc45f0c5203047174033806200d40178327057e186405180250bea335c03d803308d211740568f83108100ce01880330e3d054e28c8fd6806700c4051802f0bea009466b807b07062a4c01a8327057e18641558e1914b214cc20e8899015a0cc46a5801f10b60e5c003835308ae11f40688bdd0066013c116805d0a0e14a41c4810d074e190433f8299155a40dc0cb40ad8ade00c401a85f508c21174715801f000e0d4c056801502a63d3415181c482a700c401a80a30a52054a0e2c1c505b11076018803514b22a4c29980a3005e17d40128cd700f60c9c15f831704420e2c42d8e2b19e2117469e80010662352c5ee853704b6107439d879d1f7e1d8229bc031014608cc27e833c883b2a4c11c825b04b2107481b83a70a8d14ce71989590efd0c9e01880a3005e00942fa83270c3d14462ee87688133006c1da809889f71e345db875089ef241c3b144f3876a17d407580e704422192246cdc70f7a21944c38d211b9111563c1877f08aa1dda245c7750ee217bc40d445b820a050a1b1c75b13d21cd20aecdd91bed054e2fa861f057a07840a9815d1cd907a609c8dee83c304e46e841af8f060ab43ba41a9957e1dc20b9c52b02e6171449587ec82ff03d43994153896604cc74240b794c62712017c025006217d405180351a3616340d7802f076a02dc25784c31cae157c29085df1e020dc42ba840f08c2003c67340b7804a00bc1da803101461f2c2fa80190b1a00d468d81b303d20aec155801d008e33fc432840f014238ac17f85df086e178c80b800b0b8e129c259845b141638642b387090e061c3c34888510c5e0d8c7258ce4805f17d401280190062028c2c680351a3606cc0f4801d016e00bc2618b8b17bd02de01880a30b1a006400e85c50fda140c2938a5e805f007401880a30b1a00942fa8d1b0366006401a81e903c205340d482bb0556011c67f80a11c5600bc29390170a0e127c2e384b305fe054c05b416d8bba33ea0a9ce190a4e054c2b38ddf1bba1c3c39787550c5e2b840b682391415054e73c8ddf1bba1d5205bca591c321de4719877b1e7e1d9c4c4853719f2159c68087091cf219543638730805f0064715801d0b1a346c0d981e10576297c05b817f02a6001c00685e1005e367450581a510322ae2243c759123a1d821b1c7790efe24743bb42fb86d637aa0f4c003096214241dd82d519e107862538d7682a314842538fd4804b1fdc24380310bea00945d78589014612bc040815103d2078454985370a4e173c81085570ac23194387862f08321db464f874a83d300c405185f5095e16245d7848d0916121c0a08aef0a06148429385e1062e0cf46d183631c460bec78984cd1cd507860a880250062028c04084af0b122ebc246848b090e11fc2e781e103d23d1c3b6874b066b0a6464741e9806211fc243848b091a00945d78589014612bc0a8881703c3173c3bd8f3f1312078417f8963161507864488fd50efe33b428585270eee274c46e4151804a00c40518081095e16245d787790e9205440a084f50a061d6c290824711621e520a8c031014600942fa80810e9206fc5d787790bda0a6425785890916121c3b581a51e3a07345ca89ff0cfe05c4571855f1c323ac41b1889108c60c5a040c4af0a521612012c487091600c405180250102054c01a848d08fe054427a8e791c2e069419a81e103d2133e3ce851b0e9507a61d381e90a3636b20f4c72b0d5e1d0a0f0c03108fe00d401280810bea121c245848d014605440a98e791c2e13d40d283350b1a07a405783bd03aa0bfc0a681e11c2e3e4470c894914b2133c3b687371efa0ab41218bbf1e3d133e1d384cf0532252a267c1cd0a650cd63bf87310ba603d465b41a598961de20a8c72902a6069438d896d0a1611fc2f7833502a2385c29d84bf84b628120a8c58d02a10cd628884171ec6385a0d2c799066a1de20a9c0b7090502060a980258062028c2c6848b090e17d429084a7112202042818141026e04f454f87ed1d0e0ccc19785cb14360bbc443802b005e00941328f3b012e033423e41538e5213cc018803501461234245848709f6054c2678a9282a700c405184870916123401a84f309f613d423f81531cf2069438d84bf0f3a1d2c3b68737055a35fc33f88931ef912fe1d38dad0ba612fc39780f50ace11c456d44bf874e1abc38941a5890e00c405184f51cf2163401a847f0bea07a41de81d5029a38640f08f91097e1b143fe868b0e16319429f415389ea163405b84f702a61e743c381a50e9515365ae883882a7054c2e9872482a717bc2a6874f0ee2090415681cd1aa217741d3866d0caa1bd410b8b0b093e054a2a6c4a30cf913de27b877689f7163427d84171526385c2938f630a76050412d85030b8e368a29dc53708321d743ce874b0eda0a5c2b182ad172514de20c877a89f725b42c6847f09f6149c38d85ef0a2205460a881410576140c28385c705fe05346d182370472013c2a385370a75151e3ae88b10f3914ee1d383f28a6f1a944498c6482a3340405a82ad02a21d743ce874b052e40b20a8c2ad0bde0e9c2ee8151093e128c28187611e3204b414b8700816b1dc43aa80b50e8505461568f970bba) (ReplayFast.packedGroup 6 0xe2456085570ac206941d38d011d62026480785dd1e5e085c33588932025026634b869b0fae1c24632811e80f717d40128031014600cc2c084af1bee00d401780ad170233cc03d83b508c2103c05985df0a0501ee0188035005e009405180331bee17d42c080ad057e2e0460582ab095e02642938503025a02cc72984611e6a0d6c2e483bd0266041407e85570ac215d4007819f1eb200d46808e19014612bc03d8f3f1ace2b8c33581c480f701ec502823902521c2480941298cc219b408f81c5145502de370877881670cc47808ac1131d02b62578df70bea057415e836113b63e1c2fc4099806238642fa8025014600cc2c080351bee302c257802f008e33cc15f831701c22f7c28085290bbe17845d38c93001a0274000810501fa06942ab897f0ac211c403dca33206500ce2fa80250062028c01a80330a42129c0c58099076a172c22e846700f63b6204cc031014600cc290818b094e00d452c802f013202cc3338cb3067a30242c580ad00f60af41d285c90fda245c4c3813f1e7a31e42348e151d623d54384870f0d3618bc3498e65053a3cca059c0990062028c01984a70a4200d42fa8025008e02cc2348f731b72028479f8d670aca377475885cf08c60692059c031014600940198521013200bc02380ad00f6129c3f680350166158426e811b1d62296474e8f5517f63462059c031014600940198521013200bc02380ad00f617243f680b3074a00d452c80b50b9e1814384870f0d36198431780b7053204a42318e171466255c4d841299a021c647cb8c9f10961d0205bc3c50ef502d63bc876b0e920a6464f8bbf0c1502ce2538133022a09cc26e810f06f6064c2b940ad894e14841cd882302a102660198025013202a601880a3094e148401d8e85008e209c19e8fba813300c405180330a4200bc00f807b07760ef47a5407b8062028c01985210316129c01285f508ba119c1988e5d01523f0400a4047806200d405185f506b900ce01880a3004a00cc02383b509e601ec2468031014600940198047076a01ec2bb87cb006a17d41598031014600940198047076a01ec0a687cb0aee27142fa801b1c3200d452c815308aa02dc15681cd014233fc1108467194a21942068351009e018c20b85df02521414335812d043e08542d6824312b21cea023c0330062386401a80a3029a026429381730aee186402385c5074a17243f680ad122e221409f898705fe31e4117804f00c22f5422682391c2e159c384870b0c86198432a891f1f522ab47d383f7178a213414c85af0fc502b60b98577013200c401a80a305ba00c401a814d008e0e9405180991c3202b41938031006a05340238033077a05cc30c85770132386452c80a3004a17d468080b5014202cc5028fe5047204345f886e9053226d45e240b3803601cc40180f1002203344b4404782e618642bb8099006600c401a80a3004a17d466b8383008e02cc16ec2dd1fca39e4238844c85bb11c40d2404780360b741a980471a1a33fa1a9c527060e12c448b8d4285bb216c3e883071a8502ce01280310bea0e0c66b8173013200cc00d803501460d4c67f80a10166001c70f81c703a602d62bb814d1c320b747f28bf11bba02d43ba42dd9c3229640d282dd0c1a377434d8809201d0d4e2bb8527029a386452c830709620b7c1a28351087e04a42e581a50cfe071c16e8f4f0e161b8c2458ce30e7e27c439d42dd8ef61d9c3bf8a8102d905ce01880a30132149c019801b1c3200d401285f50c3e01ec0b982ab057a039c2e283a50b920eec1de8503025a3eec16e84691ee63cfc4b480111c923d6405a8567162e071216ec14d015a386416e83279cf2385c33a8f4e85bb0434335867f023e07145468754838b3e5c0e28546823f1d9c4c48c010ead02b670c8a590f221e643bc876b0f2a17740e684a319f10266019801b0062386401a80a3013215dc05683a507760ef47e88483023e3cfc238899e823f15dc01a8a59029a054c549811f0a6507162ee8a74823f15dc2418299079102b604c86190066006c0188035014600bc01285f519ae02b408f846908c22bcc0e282d985aa0c5a08fc5f50062009466b85770066006c70c8035014600bc16c81c519fe119c23084b106a20d5c23e80cd01e20184220814d05ba14141358139023d0b760a68a590a52113a0e2c56f01ca02cc05488a1130e2d2c151800705be251400a81c50a521eda16cc0330aee00c40a68e19014600942fa84ff044231e4072823504b2047a056c0990aee00c401a80250bea02b4159c4691e7e118405080b6815b00c40a680990aee271430c8a930066006c70c803514b2028c01285f5015a054c29980b701420884233846106a204a43358cff06ae0b740e682ad08fa1414066812d01e2013c10f85dd0e4102de0a68e191bba02da0a9ce190f2a09dc0a98784815b17d40188025013215dc549814d006600d452c80a30a52177c2f0800d015a0d442338d3d01ba02741fc40ad829a296422740998066006c01880a3004a17d430f82ab057a03ac03d85c5074a17241dd83bd1fa20c5c00685090a023eec2ef85e11f1a25fc159407b8bea187c15e801b0062028c23283da806700c401a80a3005e00cc04c801e80670c9c0188035014600bc01285f50c320afc01985270736007c2e2847319ae0e0c8084033806200d40178327057e)) (q (ReplayFast.packedGroup 6 0x1c92367ca1d0c0d190613b84948b2f3724284853311a5164e2e481d31d3114ce077896a8a3b150c28044cf8226301211ec429047a072442a886b0a3905760a68ec908da057206cc7810ee6036439e41e18f3613cc39b875d0e9617ac4908bbf0d9d050628580290a020bfc462870109063024109839b03b60af403382311142096c0128d6b03c2133c299846d08420502299c73b0a361caa0f0c7a30a361d320a0c3ab090217ac08687090e161c343308655123e1afc1f88495092e164c2cb80f5178a1cac14e8a00821b192c731860880531c0428585c70e0a00a409c81e104b22eb40c78233011a002a014c7050e02142c2588b49094e050425984af0b8e16fc01284831aca0c2c01482b5044a281c50285e70012105c30d82fb139a053470c83970732043428d874b0e921d344dd88f719f9043653f853280530094285861f08fe1ca420b843f0bc610e41188e19139a013c7ec80290d3e04343208fa90a3614ca394c5e71b1a29ba382c7010a1612c45a484a70b8e007c6e682bd00ce04e427e82310906178c6c687c08e03142c00e80191b4e370c16e46ff8e1219541f946fd891e124418680af003d094e1298a9c8df317041f083e305da011400a46f78006375a377c0fd028511ce15d82bd08e6007a0a0c06b0b8e050443f823705762aec4bb414189fa05044bb46e19582157a292c1e90a4a04e462e882501d608cc36cc31310b51b362f980250d9a155c2aa8d2700263492366c5f3004a15ac2b68d251a4e157a364c39d08da3f5a194c51f1136083c46089d906511b1e3ce8dad0efd02fe05f80f981f20352362c37b07c11aae207843318a91a9e12a82008d0f1084485467d8e7e1e9c3ba84210756242a338c73d0c621e32334c3e107c60dec3d7466598b2136a32cc65911bd198e217830d0a4e244432eca6f0f81196e64681fe8cb318944ba464f95120b5c282464d89aa3112325c5cd0ad226ea323c0f508561272322c78b0ac61e3a31fc57917fd18f60cc81c2831b06340b4463583961972314c1c90df9188e097823d0392014c59b867119090a3e1f2837900a90a2614785c3051118860e78d588c3b14042e28df3169518363ac83c10e6600943c48ab51ebe17ac46c89208bff102c0768fd4892704fc2494455839e074c31c8dc908a9038613081cf11ea2a740708d148bf314a40e78d951b82245a2facd4714d917be69985048bd3048426c8009069d149662e8313027214942538e8503d2348400381d9130e347c31045e584b227b22dccc1301a612d41bc82cf0d4e00522d8c3b105d60f9c60984e08b5f1204012876e8b5b0eb402a83e503170bcc23d40ad875a288447785cb1e0a001c17580ad03150d861b0884289cf06fc289839d01ea127435d86bd00fa1a4448f88c10656139c4084599875a10f40e287b11bea30b42c8c37908f51616448831315ca129c2908a4701fa05644f3457f8be6233a2a3c00f08f514fe51f8ed08a7717ec7824537877a1cea299c73b19c23b1227fc5a70b9a0fd439d80530ee113ce236879a89e303ac63c4493941600842c8448da0160f0a23ec025056711f41598790843b29d476b821c891728a43cd447d85662662233c8e30e6d119614c860a88c30fe4278801b1a71117e5b68cd10519117606e80f688af0f8c1f2837905ee000c1668a7100de1156076840c889f1984323444d87b634e220ecaab0eed0fe621783ad168a20a21edc01b01da13c46c543c9875a0f946eb8021000620a47a28410877b014c2ee842117a10eee21e83b31ab90e9e21e809f01360fa41c4c0cd10590e0e0328e3c86c31a343458d6086bb03f454441e78a3615a40f3435b85fe22421abc61b1ba90d4e19c800c867b14a448b433195823aba193c0ed05b90bd62e385c905bd0b760128492857f0acc4e683c685670ea41d3879a84f71c2434d8e048443170c2df898d0272330a10fc275001a07160228261087a357c04f414f848204bc0a788e08327042c2e185c7144e155c1b8855e831717245684173853a06fc5d982c282bb1df4639875e82a71d9c639875482a3185c30c80f0825317cc012855f0216296c693801d003235e208fc40d0822123c248802b000e007c2c48a268167161c2c08318815b12a45be84e10246046c5aa8d2a8153129c2e540998246137203dc58904f5011e2928b668067247c1cc859e8063224c7a7402f85321d5a012c0310bea009401780a3006a00cc6fb8581095e0aac605807b0a4222444eb809902ba2e046798047076a1f2c7018461081e0bd4234843709b615846808eb1015202b46328ae3189e19fc4b78ce4815b34443ab40a98ef2400456f875a813300c4051830b0151011e03d8031014614840198581112200d40128df71816011c18b84af0a0600bc056814301fa0fbc19785e7047217d408285570ac2324c4f983a50556026423181a508e206942e78e1707861a5c34d87d70e123d1c63286051d6a1d9c2da87fa813301ec01880a30a4200cc2c08891006a00946fb8c0b008e0c5c2578503005e02b40a180fd07de0cbc2f382390bea04142ab8561192627cc1d2812d05563ac404c80b31e423cfc14c85ed19421bfc3ad40b387961de42f680b4815b00c405180330b0201ec4488035004a37dc6058047062e00bc2fa82bf095e1484281812d05563f9409980071c9a1fb448d84690662) (q (ReplayFast.packedGroup 6 0x1a6c33088f11f3d08f62ef85e3001600642c48807082e24c44e683690c1a1fec11e43698e921cd43c2900109cd0be61d680a5076a24c4248847f111e0e9430b89cd03023a7c52782f90f0a1e643c988eb0a26159436442f98c1a2e3411ecc410e7d06063df85c103022142088c3b9076e0444248848f08123cda088c0a5075a0ed42e485c10c3e27340888237045e21fc02782590fc20be2088c5c1075a02941da89cd0c3e1efc2e481310222161c1c9823d0462013c17cccdf12623a7c527900b12421c243218aad17ea3ea211ec5e30452104a088c3b70b920c6465d806d18fa104a052c7bf0b9217043ab8b4f047a346c00f80a5027e21fa052c5c10eae2d3c11e80a5075a0ed41dc83b7074a171413281110a42221c41383fd1c6908f61dc83b7080e124430b8f16822308f42f58483139a223c30f8df70aee10a40a686050e16247c45a40a58b821d5c1d683b508ee27345a783a100160edc3df85c90b8a14a46fe881d0266245c08882f907fa101c6918bad1a3637dc411823903860da42b7816906fe270400a80a5014e0a4a052c88f01491d5e3df85c50c3225a43ab81331a4525a6420831511311d5e30c8969076a0eb44e6861b07720e9413288870eae203c15c831500de104a3abc23d111e28747aa87090e1a1a6c35f8f9f0fae3cbc805875712e202da4b4c5c50bbe0ff428041758f4a1e4c3af876f02ea1d32379c6f30ec1258e7af873b148a1cca4a5c94b0f31252655b83c682af06fc43e81570dd524c639e87a50f2e24c43c6894908d618924aec4ad1bf5189631287d4900714bc7d28fff04be200a4a5c73f0f4e3d7c3b249498e7a1e946ed87628eaf1df43bc87311ebe1d5a4a2c5fb1da524fe2158730927b1cec3958a030e5924ee1808b750ced24e6118822f147a00040a249318f4a0ea43cb45bb8e6a0ea439c45178b7616dc1d587890e9a1ce43b785170f4924ae3b683ab0edd08f611e876e923b1e7436383ab0f4508f63d187890e9a1d7c39c823d0f25019e0338006837706ec22045ff911e1de43c8876b1c6e2c321cac4330a4e0c343e583950bfd246e2198527061a185c2f384131b8e0e04031826480b306fc3ac851f00b1244e59f86ea8de71d64522875a88531d1c39587490e9a1d4c2148dfe8c7f001c00f8d7305ca2c9a134c1bf01ea16942d185790c7e3fd437486f30dbe18bc29e82691afd17be2f785008c5b18b43ea485d81ea090c42e487183a621c2480c481121523a65cd86ed10f9239e49a807b0f7e3bba466ca7f0d8d1fde0128a788333041c3fb4047894e097c090804702de066446648d180fa319a467ce130f7d19363268b7c919b04845cc47c18cba1f0420684130036353a465c005095a3e623c1c7310e8a1ddc51984e68ccb26a43c1405d80ba303c3328006919313ac27d48c3877e23ba458c4ad024900e60ea8039040922ae01c8006913b0efc656489b894e1efc1db8f9908662b94186858b0f8121f628f8bb690f70bfc62e44458faa03d4222849a83df1cd407a8f330d0a009435f8793139a07ba43ac7bf1e0921ae435803901563e0447e48718b8607440ea8e9b1a5521ae1308d96907f14bc41f89ed09be0d0400548658a523e9242ecb7f0fa9055e03e815690ab0e444cd4853800a12cc544484d887224ba40ac1850952136c0938be7185114ce4d580c50c91077e2fd84a915ee249454f81df0381121601e8a9e85fb3a142828a891d0e2052158c4330f7e103a0dbc1d10521049e2e085c50aae0e3c2ae40358bf6074401a8485095e172c1d687bf0f8a0614024820104aa213201ac5fb03a200740c18e9505160ac40db8b4d0a660814100885115ee172c17e8127119212d4217801314e600d41b248518b8a0edc1da86ab8aae157c1b8836485fb00742fd81d115ee172c2088127119212d417e801306ca29ca299c1d10bf63a540118049075a28fc5c344858bf6074429981ff04023234145829101ce121400f45338bf6074412a884d191a061410287bf0b9612d40038e9100460a34428801f01de1aac2994851891e178c207484d8bf60a2c14880e7169a007c24785870bc6103c20985c510970e2c2af44858046030c02480bb075a10bc2428fb91a750fde1f883f7090228a20fcc5c5184a07e41f1884386f20f9241ec04101a60f8a416c43d04c2010c04d481b862a409c6c54819952a3582408c5b30b6e0ea43c488330f45202e0ef8c70901329f435d48039566002a3ffc8df0e391fee07a88d08fef0efc70f47f58ebe2e3439c47ed8f0a1e4c3c882b315262e6c35b86768fcb162444147e38dda12523ecca9307851f5e39687590fab0e74323441b8eb2106c3ae4549818e0052010c0211bad0afe32a869b05662a4c15f8f2285bf136c12a8c2302421f240e78ae7024609ac038800707fe101449a82df0a9226b23e9c8d910791f260e7825515ce0064075814518f1022661181cf1d2e1f24573808900423a4462b8c0f05d6137a3e4c4a707de355c26e47c7828e3b6a3e2c5fb030a3a8a3dbc46d167226ea139cdb10032201a0c6c3b30762001c2e282f104e50446088818d1e191dfe5ec80710ecf037c06a45ff882217fc2064455894e02a451084548b27409c7ea445588aa164a382c5c917dd1b8625785810dc22f7a380c4af003a160c62f451d895e0dc4692851c833b06742ba44c18982) (ReplayFast.packedGroup 6 0x2e2233bc7cd0c9b01643a045f58f121ccc3b4846d070f10844804129808210f404b40939c2226dc79383f50cee014c399403f946619b432a8f290cee036201cc03903a2073c2b68b7d095200fc12f8fff024220fc4f68cbd0a5e200c049808d0122081c13a84df018a3aac09481d58b12161c0a8801e807f00e40e981d5000e07440e785c9004a2df42b0803f008a0bac1f283e7082e10f421c842f08d228cc50e81bb0a2e0e1c38484650f061e0201fc039004a15842fa8463001a00fc0e881cf0376073c0e889cd05b6239c549888f114500fe1308b7d007e10dc106809f019619322fac025007207440e78561091b1c641a4ca33139a223c1a481bf0bd217d4384878100fa145409788c086930d243a24369855a099a1a4c74d05bf0ab4133872a85b7287405a421f86d21e5a0ddc76d0f3e386c3bd40398be600945be856b0ac212a44ee85cb074a0b7c0dd80090072309410f82db0a5a12343df853f1c2e11dc4e6886b000e0b4416b8349073225b448588ca92db223c3cd87910cea26ea485c88f09021d343c987a512822adc34948cb9c2e125444786bb0d7a1a6c32a891f078e26dc4a08748891b12a408d8eff1c2639540a342db807215ac612821f03760b7c25485f30b960e944ee80250ada0b6c47e89ab0c3e1ebc3df853f08fe080470b89cd04720f2c24687730e7a242c3cf448d9c2e123439b84e70e95123633b86550d762e4432043cb8f0e1ccc485876885b715ac01c83a3184a087c16f84a90be6172c4ee802516fa123415c82b70c363bfc00f853f08ee21ac00382d705b60e5a10fc5f30b12161c2a2801f05720a2a01cc0390bc22d6201cc1bb05be12a42f985cb074a27740128b7d0ac2087c11c80390796046c4658d75075a0a5450e83870d021bac384860b010625ac3c0873d1eb62b82041c0830eed25ae236839d12821d321c3ce110cda19543ef8f2901b2107c1c343cb8b960e943df853f1c22223c4e68e17143a1814384866d0caa1f7c79480d9070f0c041fb41a58e6233a43954039843e08e425489dd0376002416f85f30b960e940128b7d0ad615841988387055639bc1e58417086610e4461888f034a273401c84d919120d221e5c0090ac230ac655888f139a239c1e5894a92bb327c395494b911e1e4c3bc82670e69239e4e6888f0d361c242f4ca1d0c090e1e2b582df043e0cc425489dd037600242f985cb070e178c53785e88073137c1728e05000e1a6c01c8709052a1b3a2f4c5e30c2e30ac2488180870f12a44ee81bb00120b7c2f985cb1b5e187c2f185890a8a30ac2f48147021e1efa10fc4a913ba06ec00482df0be6172c2b58c210bce308c26c87bf0a7e1104198834905ae0c7c528821e86630e7c1c3821f9cde36ba0ddc2df095217cc2e589dd004a2df42b58561176a00fc130846316b23afc2f3820d043e337c0dd8e11111e273401680771472287430280eb0e121c2c30f866d123e15dc42387de85bf12a42f985cb13ba15b42b5825516b2308461184d90f922b9c01682df000e2ed416d894b05760cc4473494b8be6061c00f85870abd250628a859e927f19541fb42739d0a09ca48dc93f0eed245e3f5892491e3007c2c1839a916f171c119810915cd20b6032825b001a225c0708e3c8777071400a40578086098421e800d038a23ec41680df0776166403b89b303aa0bcc5bc805704050eee4168261087a23ec06f83bb1bea01da412c5fb12a91ee65948c6f17d615522cbc527157a0e5402fc05f169512262f58c991241082e293891b042503be12d806501de172410587be81df096c21b8aa10f720c5441280ef0b2e171c244482588f222da2cbc4370f720c5455080ef091220940ec81db0b2d13e627c8c78916f37242058986910b17cc7dc4823853a2eea40ec30d011622143df83949027010c41748078b8e25045a5412b8a52096409547fb9e5e1cbc12487548b5f16bc3b647d3887a098c5d64395872a084a3e7c52904b208845598323001604ae5a3862b032a04aa3d9c25917591d5e12f87b28d930c4c51b463d804a293a306c49b0d6e22da2a6c51f037e158c2a68a1e8b1f0a4474a81888adf15dc0a7448d8366051a1c1c06f0f7e172412d8383049e00321c1c437075a0ee412d8382889f091c3e7829d03ce1c22214c52f12b90ed64e687d312410dce2278708867b17242e2833c86c71c2434d83ca814b02941b9872c814b0924126874080df17141d285c10f7e0ed41d680a500dd0be63848110814b223c30c89cd014a1aec38487d702220be40c285570ac22f6a088ca1d1ea902964e682ab111e1a6c08882b5005e02947aa870f0c5e05d41b1877882eb223c246402f939a1d7c3ad87d7005e23dc5dc41118d3627347cf87170cc2223c65740a58bd61ce464b879280df02941d683b5074a0444037848f1b5e273417c869b02ea3e7a17cc9cd0d761c243eb8a4f124105d649885db0d36252c252888f1d3e293c7fc406f822202941d6888f076a0ee41db87bf0b820e942e2831905f2187c4e6893102ea104c027806f169a3e743248a1d1eaa1c24386869b0c8619b435f8f9f0fae176c80588131f4d08f62f586c882eb002c20b85e30bbe08f42c7817504e63eec082816f0c7a070c2ae801306c905d666f8931139a28cc2048175080f17ac20344098e821cb42738758880f223c14e89210e12)))) (q (q (ReplayFast.packedGroup 6 0x55206ac09f004a00ac01c8561095204a426a80d5043e071c0aac9cd0a5a142c0aa421f8be6172c1db834482ab223c0e087090e16198448f821f1f2e215a06ac129005600e4012856108fa14b42858721139a2a4c44780d50e9a1e4c3c481bf129220e206ac4811526273406a81548253029c04f802b007200942b084a90bce08e4094827b0676137c1728345139a07744478349065d0d363cf85150e950d2644789bb0e121a6c33083c50eda32bc3ae43458be6172c40587bf1ee21f1a19dc5f3004a15b45be84d9024a22741988587061220841b58344866300040028f71003e203c198427b8072027c012802b139a223c2b08cdf04f60cbe3af84c70edd09ee4dd87090e16198448f821f195e193210fc7430ed20e742cf41dd911e1d6c3c9876b03921222094c039013e029c012802b139a223c2b084a90b9207743f58a9f059a0b9409480b31526055406a8a771c0a1a6c38481c18c0a17ac5ed875e82ab223c3b1879704f62f6a06aca93139a223c3f68e050d2e1a6c345870917b6106a059c8830819029e04f8025005627342f980390ac212a420b80b319be035421b806f0b9624c410f85df025212343f580a70c72367a053c4a90be601bc2e58129110600944e6888f16fa15840ee87eb100a0ae40538a9f059a15dc2a284150512013c14a860f0e121a6c32186d507863ea455285b711c104a62f980250ad612a400e8589144e279c54f8f9b059e2ec206ac0d5016700ac219847d087e14b420b809f004a273444785f300722df42b084a903c202cc44e8a9f06760cbc17280070fd602ac094828d05260a542a281ef0c3e1a4c23f869b0fea1c244dd4129911e17cc2b086190c36203c1cb854b05220a545d281ee8167273447383491f3d027e012802b0be600e4254809f016614b42198155153e0b9400381db0b9600b42f18ae68167027c012802b08ee00e45be84a9025210dc1c185e3104a225c15180b28253027c06ac02b007200942b08cdf111e0d3466f89cd038211f420b888f090226ec384869b0caa3814791409f804a00ac01c8561013e03546598cdf111e04a41a6c79b0e961e1c4dd8223837e061a094ccdf139a04a40e0c74d0ebe1e240df8bdb030f23b441c4129911e12044dd82bf0e110356015809f0cce00944e680390ac200240f080d5126202942048bdb053a1c24386870f0d361afc3178f3311761ce45cd873281ab00942f9802b013e055406a812882ab0efc0bc41298a5a17cc01c856d09522a7c0aa801d0b0e29740c3861f0abe1b341b5834c81ab14b404f802b0be600e401284a9056a227454f81550e5236ba04fc02b007200945be856b013e0e0c3df8cb301aa0ad429940d58772012c2e483a508ee158415180bf003621fc6548d8f0aee27344478f510f061c24385870f0d36247c3178cdb1e660f0c2138bff0e55027e2f98025005611dc01c8b7d095220942e58af90546076c003809f153e14b42f0882d0167012c05f8019057a01b453d409f89a60b342f38223082100ae2f98b7d095200ac04f8cab075a10bc0ec81c0813f00ac01c802516fa158404f8129087a0d841d983b1079e001c06a85df000e00e4012856b0ac212a426f80a503c203fc05940d581aa07821b0c129005617cc01c84a90b962be40ed800705d60b062ef8a9e825300ac2f98b7d095204a42e58af90383288c0ed81c0825300ac04f8039004a2df42b084a90b920ecc1d880070252134c1e983d70bce096c0f080d505820ad453542c185461dfc16082bd017d0b062e485f30c3e08dc6c7838d17cd04a6015809f001a2df4094804104b60e9a094c3b107661724015856b013e0e8c01c802516fa158425482c107620c6c1d980070b9217cc0f080d506c201c41b38f25083a0ad415583a50c360e5c1a88f51143a04a42e886cf0e121c3c32a862f1c7219dc240874d1afe1ce233bc7b71a5e1e2220ec5e114f50d8600c82bd0c3e178449c40d58aee16242c38841003e0cc47a880a519be0352198c0a70c910b060038cdf0be600e4012856b0ac212a426f80a503c203f407f80b30aee16242c38619003e08dc7058f5101ab0354094c75f0ec61d0439683610eb103562e886cf0e121c2c330891f122a3eb2059c5f30abe0d941c68d9b016611b43af8ca10ef902ce05986b911261e0a059c7d715be1df439884810839027e659852d08720bc40048b73109900ae2f98039004a2df42b584a9005614b44fb843905e221341328a9f09be0eb41d8804101fe0fa460980c70f8a0cc41a28d25063e0e4c2af402b8be600945be856b0952027c65583ad085e288c1fc82eb0056001c08f810b1a4a02cc2af409f807200942b0809f0f3e1d743a584f30f0e0e744a088ed17b5027e5be802500720b0421e80411c2200342b086770252027c027855b0bc21e04151874501aa1c242348783943a3d4430547818ab6077c1d983b1000e01dc07586488e8b195433687df083e2f443a687a50efa25e43b7467796fa009401c82c1087a01047088cdf0ac203cc06680cb01820fa41f184d305d60ecc2f3800704721f145f98f510ba21b3c384870b0e1e19b432a891f0c5e1f7c7988d61073a167c3a642c18ac20b040f04517986601ca160c6770b5e145c2fa84810e9a1e9416087388cef145c70885f5083e024c35286a90caa224c48f86bb0ce219dc18085a312d6) (ReplayFast.packedGroup 6 0x30322d8c2030b62081a1cfc2f10a5a10e41a7834b070a0e7a211c301084629923e8c527042617142cb47cf8a420eb444d47cd8fd607c2353c1cf0d4d16c62e385b1181915c625685708f8f1d0c43e87688f6f17dc14947838bfa0a4a3c0c5f71da51dfe09e8aba88eb10dc44384a7081e124444186170c26248c0548585027a097423a477d89563a223bdcd391f6a0bdc1f24779818603923bbc7590e82147c3734757819e0a220a4c56502911d162e6856918c91cc66e28f2a8b371d3c78c8c9f125a166a237c46f113d1c1633a8608848b269c39682450ea91b3e1668a9e8d6f2a5c17e424b8f4e1e6439f87650ea6092c4b844a58eca129449946998a52231229cc46d07561edc29c8cf885c31e2c3a382e10eb100b60168027013519de1bc8c388ccf31243044653885e096c12a83c88b27107c2c9464d9b86220a284c8991d1208b425885088b270eac23689c707e1017e3dd8411081a018c02f859281cb193407280008c9b3d0407280ba8c7f0a745dc462387da1ae22fcc5f90f9d149612c852484e704e413988c48c4310947e2460f8b0a248a194c7d506521af2306c52108720bc41a5834f06160e7a1c3c3ab070d018612a8a070fa610f4021800d0136071447d806101ed17fe12a81cf027e17fa300c1cf0646172c2588e8c8bff08bc41b85d581d601c22e9c43d18fd16ee28f859e8b6f26f41f84329849a129c1944429886e10a22bfca910fa9138e74483f8873f0bc4440839f037a138c00988b084a318841288c230ae312ac746456d8d6e3582299c64b11ee1f52273c3f907c9136624089091ac11356237895b0c95131e21e85e685c30b843e6448d886622540048527061a09ac3e04489896212cc7484479980a172a138c1d704e1119670885fe885303bc416441d8ff6313a20dc5d50c010afe44782be823f009408f4409839222fa0c0ccdf0301024e1f58092880f108430643ff8bb224ea1e6c5130d310f162ed8adc82e7091c0b9421981d208621dcc5d10799052628a81488767223c64140b3876e02ca1d3c00508510e062ed87f886d717b423243618ba625d21a4c5db0c450d162e78c46849f0764127433b816240aa198c7bf1df108760e98756838316042bf40bd87622b42055c7d110b5001e0558006806f00dc0034027804e001a011c023000d00b601680068007000c05e40bb800602ea039c00300e5000600080ba80e300040384077800201da0c0c7510ca61cf2098c88f0f2e1de4475899e80d704a40358491091e234c23c8c0f0c2624d2035c12d0262073c0358181038208c4036801f197636146cd89ef08f2303c09489350be604c410e83310e7908760948935067617cc10e433b804a2732198c73504a71cfc6208732843b337c4478f4f0e121c3403e86bf0faa1d1c12688c083b7093427341c1857a234a0c0c1cf024204d462b8dd9046101ae0988fdd039e04a400d801d00d60c243f48dbf0c7e25fc090814480d7007400d81311fba073c0c0806b18ae001c090830f028a0e0444841818262002c00e801b1fba073c094840f1b6e2b9c09081ff0bbe2bf2098c1cf0252094c03282bb110610dc20741298b920eb41dc87bf076e04a4119823106ce04c47dd88411106060438281c1001a03820e0c309086a104a0c0c9ef070504a61ff87bf075a01947ee8965070502fe20984110922123c0c0404b8be6007400c82dd00f500ae2b080250056029c02580bf0bd61c8a05fc9cd111e02fc3cb87930f221814240870d0fda1afc65e8e1711c61cd205fc9cd0566223c30287090d3602fc65e87d8817f0acc4478e17078d012e053802b0a5e00e40128b7d0ac212a409485e50866223c4e68fa50706209450e847712620a8c0178f510be6172c0e381db009602fc15e84910c3e15dc48182490e661ce4289823c8253009405389cd005614bc7d280390ac204a40e0871683bb2efc67241c1911e0704384869b15861ce42dd8406825300ac2978fa5004a00e405387fb139a0772053c02b0a5e00e4012856b0952029c094821d1f4a10bc1e485e505d60fe42f98cab172e047a10ec02b04ea00ac10e85e5082e04a42548825014e00e4012856106761c8c198827b0eb21ccc3bb846d04922b7a198c6b9112611b43c1421d8056029c01c80250ac2087420b833b06621c8a19dc75d09e61e1c39b839d08610cc61d584810126195435d85f504f711b45cd421d804a00e40948b7d14460bac01580a70ac2245c7088f51043a1db427987870e6e1dec10fc2ad10b9087610e871902d330dc0b4421d8e5a1ccc39e87390ba20c042368481171105a63be891b0e6211b41d58900825300ac053852f007200942b68b7d0ad6158425483ad07660ec413a8007022a137c1e783d707a617944f682391c220e940aa81290bd61e943c4848b0f361ce41ce83010a2610ac69841558ebe1d543ac875d0e5a11b421589008253384400585c90ba204a41518f51017e1b3c00d80190e121c3c65481c30cda195436a862f02d204b46c7857702aa321476b821d19c63ec20aac7730ed21db42d78513165904a619881850b0e15c408782ab025a1f34384870d0cda1afc600876f0ed21cbc06ac46d0fa9029e297818d1099027e5e98742805700e4012802b111e273404f80a701aa340409485e704722fcc50e8f51120504a606a809f004a00ac01c85611a02)) (q (ReplayFast.packedGroup 6 0x4b40a941a384b6131a0cacb470d3204e412c862b0b8e08bc0ca8bca826f129c5b3406f89be03f454f40598dba088c2bb86c900b201bc09b87cd0e36222c01289cd094e140c52380fd041a2b94005888f1e9e1c3435f81730aca06bc4f38c0d00d6068a0d7c1e9008e10720d1c70f0c5e1c2c48f84a7083a0a646ac81af01061cac1ce85ba82e71e3c3ea873e826f18f41118059111604dc10685e7086600940a68417093e05cc3cc87ab10661e3a0b9c9cd111e05cc39a87950f0a14644af86b90fa905ce19885f8826f016411181370bcd05662808315081e187c0759016826f1b7411185770a02101421b8b0900b201bc44586c90c7a04dc0128159029a071c42d87eb0ff630c401741598b9618f464a8615029a1c6c017823103961fec61841378dba016411185770a02101458486c9080210dc20b850300de222c31e8c0d0b96321c64a81a31d9e22ac07d888f004a325430a89cd029a08c40788331157604dc2fc82da80df171428083fd0bcd016636e82230aee05cc02c802502b2087c2e287bf0a062c2409980fd00de291c0ee421f82b21b741118577043e092425385850a05092610f802502b22734447805902e61b742bb863d029a092416482cb0de60cc4195881102e90cc634d87090c090cae805873504ee10c2165c6fd0f950b2631e8059004a087c0a681730dba088c2bb800904ca050442e830d086619743e54249939a223c61e421f82b201640b986dd044615dc10f8025139a1b2460681f10e362b9412f82550491087e12f802500b205cc36e848d03bb120c4094159804a016411c86dd044615dc36481590b7e171c25384b3043e141c186822900463a4474688290c36193422f871b1ad6053465081dd02b908a61d6842f00aa19dc1f2421f8966129c1d6842f09fa1034198888300aa0f9409b83790012198c17b41598446016436e85770d92140428181591052184c24888831956369409b8c0d04c905661d686dd044615dc36487810e36140c0968b09004a016411c804f0452056474881330e26085610a874d0e8e1d0c14c846d043d08560df82150ede3a743b4846d0a3e18b210ac1bf055a073410a866d0d0229b20acc42f075a1b7411185770d921e0438d8b090a06009402c817300aa0f94234837908f60bdc43b84dd02b209260d7872f0e56084e2b28498835f159414c836b0e1a1c3c35f862f0faa020a0a9c32b0cae2302054c13d1e3501660b9856504c2098c2bb86dd0fa203bc11c80a90e363d440a987150aca06fc39882c3125a0162054c1730aca009413082630aee1b743e882230d9218f42fb88050fd609242ca87890e9a02a428f854c82a71c6c156874302a620fc3b441738dba18f401287a7042603bc13182610ea61d945268249035e05ca109c6dd044618f4164873f004a15dc52687f5059616fc10942c98e7e009436e825504be306c3a981bf0af20b240d787cf091a14cc3c745798e7e00943d386dd0aee19fc34288930d7e293432587d50f562b943c74499993e2efc1b5440b92423cac52642498c7a126423689210e121a6c4a682490aee201411186c90b2a102c28388910a0204242bc88830c3a1f2c6c5873f12c61cd22bcc7eb0e1a1afc38186890bee0fac63182b7035a11fc14980a11e822d0c208841715b210cc320440b8aee088c40285950d9218f424c846d12421c3435f82490bee009418a830d003e318c23f840b0efe127c25384b3029a2134432800d09060b842bc885d11be1e62426c73b12a61cca3bfc2230aee1b2476945958b8a1efc280877f0a051266124846d004a088c2bb863d17f21cb43b28d190d9221943e887eb0e821d6402c851f0dd2215c44981f1075a0eca124c46d0bee009411185770c7a01e424c82cb0aca09245fc86c901ea1fac2ca86b91126243c1d98d6b075a07c22cac7d7092e10cc186821308fe171420642498c7a17dc23682cb0ba2092448742cb8eca2484124c249059512662fb82230c7a105c213842b0b2a222c24c82390eca0b2c4904595844615dc3c2884d04260c342e2808b0dfa103224cc0790aee12645fc875912221bf444044998446222c11c85f70ba2243c165c70d0e1e1afc3178577053a03d444682cb0556165430f847f09311f3e0e885f70f9e02a2440c0090cc521ae48f85ba909b23ac3cb441b8f121e3c3c587870c8a1da43ac83ab083515e621e84ef006e025a20dc4a30bba106a111c0250dba14840a685290af2142c42687ab0f1e1d4c3d382230c95213636e8521029a14a42bc850b0c7a213442ec54d0e9a1d3c23684a312a1153642b82e108da1e8c2a6875e90af35ac0df82e1030f061c487484d8dba14842bc85290a16204e006863d10261d343a3874f08da128c419864b0e921c340e286bf0faa1caa409c14d0c7a0c0c0df8813109a18b438e484d8e761ce4399864b107f0e7447685ba902700340e283b309831c244a684c0838b098421e81c5102520e621581da8dbb1b7439345338f56293429987a6905b17dc78248258ae2132e26583e4867f0cfc30245798a5a053429389670a1615e43d580250b9a1e9c410c94f0c9515e6296852712ce142c31e85790f5200943d2846d12a118063008f4c9017148454245f990220f1a292c5250bf11fe6575845e8b1f17dc2c747f58e7e1e3c3b287d511ee24823f4c5b1024622941f2820105d6) (q (ReplayFast.packedGroup 6 0x23d407184ee86cb0b8c1f0435b894e148426e41698b0205a21a6c36f0ab90cfe17183e485af172c3df82d7062e0e2c486870086671b3c69a40998952026214dc26300862de461687b107ca20f42c842518a5e0942122cc81028508fe2e284ca83c7078c1228743047e1caa0f6c1cb117a0a6c2e881ec865728fc74642bb980a10b46fa8b1b07ca288c0048e8d002a0c1415d430389b6197c2b942f787c60f942dc82f685f738b461f823085df001425b81aa85cb066c5ab42cb8952137426d871105de0b940d542c98a4e0eb41ca42bb86ea0d1a136c2eb122d092e02187e8849303b469c828e844b0eb42178d8b082203b43bd421f806e0f8a0f7c0e7000107760e8853f030a1f9c3e241ab8aae15741c7836482bb213c1454153869a12f20a0c1950c5606ac0c740b5810a1bc2033ce7900ad01664a4887c80670074743401780b21c8400b815300b21b741118577004a01bc033826304be02ac019876f0e5e11b410f40338aee088c36e8153002e019c12f80ab04c600ca055c88f02d235aa019c0250aee18f40198303015500ce2ee873f0e721cb42b28481006502ae61b838712fa02d2033c2230dba054c00b806f004a01642bb8a07111e11f44e680ab1fca385c30a80670282120439c80b584860772055c025140e273423e888f00de15dc7f28e1700ce050423f84810c3e1ce461b897c80df11cc12c80ab1319005e0a986dd044615dc31e80170ea61594012874d090211b40378743097e1cac21080f5092e1ae4449864b076605a43a7406f88da12042b285dd070e1cac73c87410ba200ce0e48538802f1b740a980331cf2005c01281ef00de159474e8d190bae1e62037c059002e009401981ef0dba054c73c843f044615dc31e822502ba02d425388911a2e01bc2ad89c30666025c060845c816b18f401283b30e121a6c4e6888f02a6016436e857702ba22441858307130202d440785f701ae227481242258c7a2cf41d941ef82a6016436e82230aee18f40b48e79029a35ac0ae844f0ebe1d94236851b067d05766b587a314fe400c3b887ab0bba14e2019c017004a054c36e82230aee28cc0ae8169060600cc2e687a30e760e1c3b8416982d2345a019c0590dba088c01985f703de1cbc10fc42100cd07be2bb871303bb0094210805301ea0e1c3d3890f0e121c3436586bf1739061e32a85dd04d9057600b8059004a273470b847d111e019c46d81418d0e1c4a06bc5f7003a006416e8c6280cf1dd42d7872f19c2243a019c1bf0e363d3c14c870f0c5e2a6c536872e802f00940a986dd044615dc25f8009002e0ad415d82bd003e35cc1858d65028205341128a07111e159c17d861b0e1600cc1cb40178dba054c2bb8223097e005c2df85f70a02140c681839b0e360c1c09f80670532228406b81691ad60574384870f0cc218bc54d893c81af1c6c14c805908fa273470b8186802f1b740a98577044612fc00480590c3e005c2e285c7094e12cc06b8489064e3d343948417087200744e6805908fa2f6434f871b1ea2061e0f789570495035e2e38237150613f42f1865c802f11fc25f82090aee18f428085031a060e6c17f830710aa04fc06b885b114237842e5871b1ea20e94602888f139a385c7aa824b0e121c3c2be857b0caa18bc1f98a9b002d05a621c8de505e2301407e83ee82ab1e444ac879c82a7088c36e805903ba009410f81530f421e6c3c3876d09e615941ce81690eba055400587370faa1ae435e8893123e192c2dd879d008e1d2a0b4c4f30c7a0ee20aac4f30f4209842638a9312ae1e420a9c71d0aee1b7401281dd0446087c0a9841f02d211b45cd81550d7216842ee88931d3a26ea0b4c7a7049227344ab879282ab107c012863d090211b45cd86bb0d72195444986b107ea0fc4205864b0892013c17f80a10a0e22442808a3702121d842e285c71c8a3b3a0a9c21f004a077402c82230bea18f40a982cb111e11044e6840b0bce3b0412f818682a7002c10f82230dba01640ee80250c7a17d4165840b02aa0cac3d3876f0e72054c61b81690e9a25f412f80471a0a1e8c60285cd05910cae2bb86dd03ba087c01285f50596107c240846d04f619f448786bb0b4219541fb835b09fd0b2e012870d0d7e09ec391426d87ea2e7c365421f8aee088c36e805903ba00942d383a508fa24ac10f83ab0f121e9c20f839d04921ce4245824302a630dc07a81690e9a25f416487090e1a1b2c35f82ab04d90b2679589d10ebe0a5412f88071e0909263d385650f120e7431e87d300ae1d343af85bb11da102a10fc7a10f0e13cc1ce8565121e1c2c386891f0d7e16ec3ea874b0fa61cda0eec57704461b7402c81dd03d211f4012818683d31ecc34c8139032a11042e3808d1151061e4e68a9303d2061c3cc87a70f42188c5cd4187939a223c0c387490e961d341a288f71735061e0df851f0aca061a0f4c78f12ae1e120eec71d0aee088c36e81a3001606540128059073a077439f872b0e6e1ce413d856510d61af20eec42b073a15dc11186dd0346002c0ca802500b218f407a81530ea61d2c3a6848109361aec35c8655112607742df85c5094e00a43a786010ac621720eec0250e9a0eac240850105fe0fc42d081af8aca26e20a9c42b073a1b741118577049a054c04286f1029a16ea042c24d01ea10ac04241538a3e129c448850305fe) (ReplayFast.packedGroup 6 0x129c24881f3079e172c78288ef181a0bac32f84df03ee0f9c72e858102b240842af43cf911e0f3c21841f3911e21141ee843b001a1154253849106a2179c0f985c9180a100421880fd05e60f5c7398205033e15cc2c08d8e83e7223c2e58c0d03e61ed222ac599075a10bc22a443b8876223a298c5d10ebd14ae2c1855e8a37007400c8a688a23223c13a85d119c9141e2e8874089ff06fc31644fd873a1f8c42344ef8e6e18c43c3412b8256362400544cf8ee21cbc3a185af18d61da2265c7a30a6e1dc2248c88f09ba136c08d82eb1da109ce2538272880f03d4203802514fd07c628d8a108283142c44785cd03e235ac0a087710922097c44584c714a61cec2e684a0892317340a087711ad61d3c24882610e76120c28a87a9091a294c250c025145a126e1c380250f451246285888f0bce10e424141419ad6142c447826b0872120c2e6888f0a1609ac21c878b0346002c12a851302821ea2245cc05075a04fc200447d86262a1a22ec133180907c644781f104ea21141ee825f2076094468444358d0e11b4012875e87e3223c13a872d01ea169c2d0875d0fee0e1c24b87550d76362432a87591ac20fc443d876283e3223c21a843d085e10e420b85d119be11740f88cdf094e174422e8025001a142c44785a70b421d1c3a5874d08fa09ec24081cf0bfe1aec23c86550c2216da0f8c4a7004a223c21e842f0872169c24481cf0bfe301423c81f10c2a1c6c4508299009e147c20b888f0b421ccc372878717a21a8c54d44898a3e17d43c344878e7a1e943b9846d070d00ce253888f09b61374175811b151217bc01986ee88e7023c00444358a16179c2e8888f0b4e10d4006847305d6337c22e826b04c23034012847d0bea1d1c3c487690f0e11b43e783ad0e3627cc24c85650f1d11f6012851f073a1cac3a6874301ea10ac236849d070e1b0c3a5862f0f9e338c38d44738a16179c285888f19be0fbc22e843103f60f9222ec7410a3e1d6221ac50b0bce174444782f1086a11743b1860d045600240b4808f07d111762e8850b086a14543a04441804a11ea0afc2f106fa0dd40af8ad4826704cc4294169894e06f40b48e5c887710e421a43dd8242307412f887307ba16c221ac88f05e210c41f2857113f110c644785c5180a046c26f4423895217cc4e784e0883b03b431c440f896e15721a6cf1b081d0d2632d8556859700ac16540d981b21e7a0f1c75d07561d7a029c1c903c6014c399873b0e560c042508aca80a707240298349094216f436086730d4a086c211812f0e8d0d263a783490f15040e08180ff0699102e0a68604869b0d3417744058bf630a41b782ee846708cc2ea822e867f2104117432f8abe0e3435542d7919e14ea12bc0e50821068660685c90876010c19f405f8a560c3421a805e826f09844438521094e06840238873026e04842e181d101223aac1bd8d49066e1b842b9424f84ae093a0e3c7e7030a3e3a055c52f1f4a200c12f812104a201ac753408186c6182201dc9c1128e155a017c02f0156098c29484af0b02140c09985010be6020450282d70b920562017c0ab0a5216041318081095e1a642818133005e1f4c01289cd111e14042f98a050076275c42f8d25038215840e3832e866f137c1668826838f14a425780250b021a640408503026600bc05587d3139a098c5028a93007617cc4eb885f0a0234940e08561038e11f444782ff0bd61814384870d0caa1afc107c481173614441f841c78eda1e6c3ae85eb077100ee549847d004a273419b8a9308fa223c25785810a020bfc01281c700761e4c3c28795090240a201dc47d1526071c44784af0b02140c099850105fe17cc01283f708fe29fc6fb82b9003e3a3c01d855f0fd6251413c80271cfa1a4c34e869b041e1c24243829d17510fde44787f0866f1e6c2f58154838f16ac2ee876b030f25643b840ab866e14a42c084af0d32140417f8503025a0204099802f004a071c2f980ab0f36122c3b78243186e108438d84050ebe3c141fb83a5030e1c22202c5dd01ea102c202847f055637da1fbcf0503a230144ee83b30ad21e8a055c3370a52160425786990a020bfc281812d010204cc0178025038e02ac49585af0eda11b407a8421092e1aec35c865511261ac41fb84470b420d444dd8561038102ae19b82430a52160425786990a020bfc281812d010204cc0178025038e17cc236838701561074233847f1bee0aac3ea878711e20ae438d86cd14a6099a20ec46d070e14a435c86c3112618bc4908ce30eba1c6c12f81d11ab2192c3ce40ab81ea090c29485030266140420b842b1c2e30743c384790eba02ac183829d0cce1fac156871a866f14a42c084af0d32140417f8503025a0204099802f004a071c39b87390e5e11b419b83b90e590cde39785dd0e720eac236848105fe14a460e841707ee1a9432a88930d76192c46e873b0e660cdc02341c7838e17ac39c41c78bd6071c121876e881710844e541c78b6a16cc2d585eb0f36122c3b78739084228ec1fb4159895e160428185010be600942e58a5b0a3a34942ab8013158100be25785810a0217cc01286c916121efc4418abb1bee056440288b9086e1c6c16b89e1139a1fec2f681c705322eec0174409910637e2202c23b081110062e2864e87fb14c4434438f8ae2137a1c5c4cf1939038e1d6843d1546))))) (q (q (q (ReplayFast.packedGroup 6 0x8fc26480890d4e19e4069801506ea092c6a6822f052606b434f423f882e04240ac85a70ba21d8c3fb84a48043223c60285e70586216c453880d15ce2094010823e8587223c25582eb126a1bda138cc05085e138c2f2820509560bac49a83c8840b216c7448ae68213223c03b804d02b20d442d185cd040a35ac3b8873b207601fc1388109180a0ebc1638837114203f408282ab1092153414a8f19049a0b0c33f8893145a182a163c88f02b201341a88077040a35ac2e68771207609c408483b1180a10e41358009039e09540ad81410b4201c400d80eb063e08bc09680fd020a19442a683d7068e0e64111840f06ee3082111c7ab044623fc71d4109839e095444785cb1e9a22dc08482bb9d1a1f2468e410980e2042427842719ad6223c21c826b039e095481d83ad1f72172c45b827105c638c425c81090c3631e2138cd6b111e40ec1d68f4d111e30540368045039e0eb42e5903b001210e412a802508f607ac1ba82bb068e28d4084830904e2352a102c5d1111e10e44b283a10eaa17946c6820482970bc41a5834f070a314c5b989f880ef223c03b814b1ad6141c29782c7087206344b282f11606288c0af8440858f052c6b5804d02b205041a885a70b4a17443b1872d0eb20e5c3ae8301130a1aa436b82c71c810e5e0a585d10eb201343968d6b00ee141c297820902b205041a8888f075a10bc1e482eb07f20eec1cb8d39002e346402a846907aa0bfc48c847f085613f21eac01719ed0eee1ed83f8872f12a40158917139e1372163c2c7095200ac494414b82960e5c1d0c52d08750e5e0a58077041201340ac800b1ffe1c520a5c077041201340ac888f02b601fc12f903b0b9a1cec3c58243072e0eb4217888b004a03d421587a3088a1aec35e86c30c86247c317814b1306338c1c487ab0e360f9452181d106550e5e10485a7080d0e261bc8b330449052e60a8e0d07f103562d385d10e5a1d743fb843480ff17343a74077809a052c0048159028201dc00b81f900fe1eb439e8565116a1bc435f80250f4a081406a878c80ff050403b8017009a169447086db00fe04bc1048a3111810816447852d08760e7a0fcc5a502b605346b488e080f3173439d4077809a05640a083510b4a01e40df807702b607e42b7855883f300942b08d6b0296223c2e68a2d0e76126424d871b14a62dc401a415b8b9a1ea203bc07900ee052c6468171037e35ac44785a30b8e12d425b8e8d040a282c14a89ff0e3610c40fc407982b20d44254802b0aba01de0b8888f0b46174438b80790e3606fc03b407983a2061423c4077853227fa026c15902820d444478079087a040c0ad814f0a0e013412d80770ba2284c5f981bf195a0dfc254802b128a3b7c17587ee86ff1d8c3b28bf90da23d0a03bc88f075a013421e814102b2040c0ad814f0a0e01e42d385a500ee11cc2e8876314261d643ae87f7083e04bc1ff40778282056403b804c8233174468c4077911e0ebc0f583d30b8a040c2f084db00563972026c88f087a05040ac810302b627dc0068077009a0f5459a83890135032e68c877680ef223c0a08159020610f405e8077006e01040ad89f7001a053c2838351004a14c406583ad07ae04641548015072e005c116856106fe0e8400d80f7000230bc45783a3854a1c6a1cbc02b1852108a08cc4ad023213842b08ab1045b005c45a86eb0daa174472040cb895a229c65680c18ba22fca03bc14102b2040c447843d017a131c0ad89f7001a053c2838351166a08fc04d805507c60fa406f831b0b9230141d782f309a6135c03b8531019608b400a80c1074622bc38d824b045e2b041778017054b17442368d190dcd092e42086190c360e5a116c00f105d032e06f82a301960aa40008459045a0a92026c88f009a03441ef844100260df40c584ad10b2305a0c5c14f006e12ac3f7404d911e131c21e8b3507ca0334026818a829f10f4130824a820735ac44780430206087421e8f63180a0f8c1f28379187211e40e88261098e1ec40f5847b1a9603347a44103911e35ac13084c7087a010c3d885a50a6a06845bc82031416066c07e83bb07d2133408180171a96329c2e687a90ee23c640a7874e8777098426382ed06860eea2bcc439082e1e6c56c8787108e1bb422245718dda211a2b3c7a50f4e1d34134873888e70bc44fb8b030a5a2dcc1f4818d08e506f62e281bc89c7138c175865289c70eb4329817909c5151e60283e6888b0e74222448f891e3ce20f5c0130a8d05660ac852103d635aa2adc58114b515362b0840f029905de15a8177115d14ce74683e28497010c1258c03180907ae0ac8351111e148429385290a6607ac030805683d7223c0f5854d075a18042e58c0d06260bd417382248a9b223c24885398c0217fc60245338bc20562203c7710f3a0e7420341f38b9a1e2c3a785330e7505660a0884502b207cc2f3826b183a098429bc5cd0e761d3c248848d0f1614ce042839d0de21a142cf8603032d128644783ad0923294c2e6873b09421dc20f9c159108a223c21c842f086207cc2e48c0508020f4407e820283e721140ac81f30863095401283ce83e7223c21c843d0016056442281f3004a0f3c27a818e879f223c2178a53087a1734516873b09361dc20f9c159108a223c30081eb1e0a223c217843d082e169c01285cd119905664228351111e) (ReplayFast.packedGroup 6 0x13ac36d862f0b9a065a026c033111e008403b8d6b207610e40a085f30bee123c00b814d0e360134044c1790b9a166a026c04d1082184c6d98c78810b0084019888f00ee35ac81d84390b7e09ac2f38239010a0b240d482ff0c262462042c88f004200cc03b8d6b0872179c130826b092101de21c85c10b7e14b44fc4033804200cc03b81d90a0d01de0198d6b0446223c13a822d085600942988085011100ce01085f3004a02142e185bf028200cc20b807713ba07cc0a68017018101de01980210be600940428141111e01dc3d080170aca15e2084c5cd145a1e8c07a84d880ef223c019843d004217dc38d85f3004a050400b807702120a6424080f50e9a1e9c0df824d0aca3fd2084c4810e7101de01280210be600cc447843d002e1c7420b8141025e042439c80770e7d04be3a6875300ef11b403b41098e3a00842f98141002e055a060c5cd14fe28b427e407f8f4a1eb4236848100ef159427e40578ed21ccc61b8786806700842fb871b0be60094042888f0b4e01dc02b807f015200cc2fa40a98eda1d2c3d084f3042500ce447802100ee015c01280850bee17cc03f80170e36050401982150532086c4c186648067107c01080850bee223c03b8057004a17cc03f80a9002e16fc0a085a70b42148401986110ac2140442382ff127e1baa054ca5303e6107c2e68a7f123901fe2e185bf0b4a277460e801702b6294c0f9814d079901de01085bf111e0954135861100fe1a64128807680ff00842e182550c2a08c40278c79025a17cc00b826b010a223c00681c500fe148438e814101521cdc0ab874a815305042d385a5083e2ddc10a407f8282294c0f9807f029a0e7420f86951169021e12c85290441015e21e85c30b820a6c02b4085911e10bc08480a9018202141168223025e0f241fc83bb1a72015423481590e36021c2838021028216942f9801708560e74196868f0d1a224c41a88e109ed05662fb8020825f35ac44782651111021e2e88754810b030405481090042050401285f30bee005c38d8159010a085410d87c7025e021c3a3421b9466168437586e90cda224c7d1856506d611b42b3421582821cf43a8878d016a13ea042c1410b4a168410a866f0fbe3e8c2b288470dd61bc436a84eb0e7a02143a842158b4a168448f86d71191056608480a90182223c51980210bee1c6c2f9802502b216fc2d485a10c22184c4918829025a013c112821b0cda1a041128a33042a2572112ca33042a1cba10bc44d07f107ce2e6878a82b3056406080a90212050429b415980420424054815905fe223c0608535111608e40d440c181520424447842f0042170c2e085bf028216942d080c113ba3074436815902b60bfc0f9846107c211a42f985f7029a005c38d84e90da6224c1b541f3911e10bc02a838907c9030644780211ad6088c054822d02120504215839d0bee184c6c582ff13921a0c28840a9911e10bc01085c30b8202a413a829b1ad502a6084888f00ae35ac447810900ae003401080a90bee0302054c88f085e00842e085bf06a211f4308840908ea02a449141a980fe05e401081410b5216942d0815b025e13b436d8673042e17dc2e681a882b3223c21785c10822089412489188213223c21781090bca00340ac80e3111d05660ac85f300410566010810903e611a4134888f085e17940a08017047e088c1168159085609c4290832884e310ac1ce832d0d221bac4c184fa847f005c010810903e611a4134888f085e09ac01285f7047e1c6a134c88f085e1794283872b0e8e09543ea88890d7a1d44125c5f3123e021a0f9c88f085e04242f28021028216840f98255111217cc3098d8b05fe092c3a387530ea2390c479424b911e008421781f30be6005c12a8109182a0bcc13584d7184e1c6c4448be3047f050411f87390e7e159423686e6847f050411f8a8b0f1e15941268268847f05040ab422d8ba21cb2111c5d10eb107ce447842f02121794283802103b3050401285f30bee14c400b83a282b317443b241099ad6223c010842f009a019413585c1028201dc29281f280ef17343c5839d1ad600840a085a102b617cc30a814d18f204b4111404d8b8222cc41b88a111aa1042010c0211ad601dc0bc81cf02b2042402685cd0e7617343c5815b1ad600943d18a2d02f6294c2b68b9a82f717340128a2d0f16223c1d68cab04521f5435e891f13061eac521832a82f317343b8402180ee00840ac804d0212002c2e887551ffe1d0c3b487730e5e00943b7811988da20e2010c04d02b20d444478021095a05e40ec83ad023200ac614817b0aaa15744e7810509c20bcc1eb83d3002a08b41518b41046e2f643b3807084670764119422d84aa300a08cc88f004205e41d681d9095a04240268159028208b408c82550236300c0ff804507ae368412a81d9054e329c15a810513ea228208cc1190a0d08b64478259047d0086084804d02b205041a8888f180a09c4010825504b2141c1258119823208b2125c88f095200ac4538555150e0e4c18e4021911e0564026810904e2008411fc2510bca105c01285310113174423683f08043223c0ac804d180a008404484ab05d624d41604089911e05640268021021209c4602885b114e2b9c2548e910112134474b823e811301344478159021209c442d8ae717b23a4460288a709520c6c010835107ce)) (q (ReplayFast.packedGroup 6 0x93c5dc82950402059c57387c9042d093e09a8417158d093609a85e300f605d420b80250e4611c4563822f804a173c5dc8111052a075c15a8c51115d05d609a843f02ea1c72108c0250e46079e2388cb1177105d609a843f00f6084c0128471078205d20dec73d0bb21cda0bac8df057e1aea09ac13500f6084c01287230bd611c414a817502723d4473188af01422d0c34487030c9504e6012813882eb0a5410980250e4617ac1d484710b9e06f435c81750d2e1a2422480a1115e18ca0dec295004a1c8c2f588930d62181422384490ac20d4405088af1ea23d3c135884909ae108a0bac213004a1c8c1d484710b9e237c55489810e6e32cc3c34135804a1c8c03d809b02531064390409b958e2ee203dc07b013604a401284710b9e04d47fd817504aa09ac285813919a6221407e8f670f7d05d605280250e4611c42e7810d0e121c3c34d862f0e2e0a74561819703ce1caa086c5eb021904d604d8129004a1c8c1d484710782402c09a81bd02ea236431f4135804a1c8c1d484710b9e04e433a8bb880f7026c09480250e460ea423885cf0866178c11781350906084409c8cd30be6221407e83fb00f508460128723075211c41e0817504221a842b4862f1cc6065a117c3c1039e075c17c869b02e904d620b8129004a1c8c2f583a908e2173c09a82b50cea3e2a09ac5e30866026c0948231045e01b42018135003e36bc0a68211804a1c8c2f583a908e2173c1e0833102e9026e21b806504b60f0404d8429049e1efc05fc3571541026e12d820d086e01940948fe5049a084404d8353017e185c209424d804a1c8c2f584710b9e3f0c2054129811204a2102c4a9005617cc687818e82530094391847107820c3c11c89ef0252402c18580ab02723f745dc82050e121c34255807d0d7e24d40c085f304a603d41268b1509390c2e1e0830a861f0f04187830b8616105c213900b0bca1cb439e872b054a052439f430f804a1c8c2e783c10156095409c89ef1fba04a403582051772329c63c84ab0e121c6c155893500fa099c2f9825303010c2e01287230bd60ea423885cf07820c2c187831b054a0f0c34d870912423b0218dc1d7004a1c8c2f583c1070624941da8e9e861f0ad40eb85f704b22acc1d3812904621df44aa430b804a0ba623885cf158e044216ec33d01de1492165c3a90ce90b26563840a858f1da41b08770858701445e842c18e5a1d743aa83ed0d4a2e3a152c0250a5a17cc165420b805e082a151c7130782402c38e83c1111e11ac1d4857e84e31cdc3c3874b0a3e13fa0dec72d0eb21d6c3b0846b0c4a0d8207dc0c901f5030658c8463087e0094178814b04d2030404781eb07ca39740de4269887211ca131c1d10bee12b408d880f031e298430f420b804a12bc2c085f30a06140418583070d5606760d6845a8117022c10540af861a362c6f486630c2e02bc00440fd804a073c44280fd1092080c13180cf056a329c450814501ca192207ec8850b8a17cc64680fd18f218642af855706e2067207ec0fd0289098e2e281cf0be600944248203019e39247c782a71842161c0c88ca90ab904de15a8e12822f0eb421780250ac205342f981170b0e162400f88830776362c60a83c9186a31540f58a430a7634aa08bc14d0be615840128137022e0eb421782628493005c2f98577004a10bc1d6813703d61334124826386f20dbc1e483e50aaa290c25a8e8c8493005c2f98577004a045e08b8c390f7108fe11f8229096a12dc01b423f8be608fc3dc83bb0fc108fe2f98025022e3054009836f099a155478985871106007c0318828846b08d43a082a519d108d60f686e9036108b62fb8cac8033006430f422789560edc416422589560b3c26d4221a01a129c2908484843712a42f985210b0237dc26188911246275c6928555121a157c6c08d271b36050a0f4c0c501c9063e254802b09b9048609086a682730a5414c86a70e36048615a88af0ef22282023c121008d02ee0e885f7044e080414580c300460ae405d40478a5221b402383ef07ba0d04048408d8a5209646d381390f6601bc0c7800b087a02340f486190469085e68e8e90842b077c3cf42138e42077e24081d9804a1c8a0e3cd3f06d506a6293839a834f0e743c641799a4a0c641c9855482d70c3c4ce41598b8a0f8a0abc4b7038d05060be8bdc826f305402a83f90f7231bc78a412f982a085c02a412b8a52096419e8221064604aa096c263098d045e1d6842f182a288c23d41158cbe136c1a781150c4e15ca08ac4db069e0d2c2b58b04812314bc1d3825f02423acc042800b012204dc64d8e01040e303477684df033e0ba401c8572821f12a4297802f014e137426d811505d61fac23c40c18952077c60283b1102a0614053851d0a5616043554089996610dc2f2800d01c610a2042c1210a5e097c0b5816f034e011c5f288490cf501de07a88f8803b0bd43f54019803a006416e404d877e290a019c4a706ba1372010c0330042223c03b8d6b2076170c2e08141004a17cc2fb80170e36021412a804d1d5a2dec0f58d4a810b0534044404d804217dc0268033111e01dc6b5903b0872170c30a80850df2352c0ff8c7518f21242042c88f004200cc03b80850be6005c012852702b635ac81d84390b8617042df81410b4a16840f583e107c60b8c746811703fe0a540c8810f025a) (q (ReplayFast.packedGroup 6 0xc402ece17042600a40128723075211c42e783c310de1a6c35c870908ce0d1433e4047805a0f040188e17042600a401287230bd6017402383b505810176017802d078200c470b805c80b719d42054031806200b41e0805f201600bc02d805c80bf14a4219830d0f76103430b86fc80b700c429484a700b60c343dd839480b700b402d4031805200b4004803100b7009415187228063149c219830d0f8100b61e080311cf2149c016805f011500b60188fe50062149c014820b002e39e401287230bd611c42e7802d094e041c5ea402d806201ec10985270052082c73c802d004a1c8c2f583a908e2173c1e080950b16163400f809b0bde0c1c19d805b0e363d447aa80a90e06106434488f9089203cc04b409b878200a401680310a4e01ec04a858b0b1a007c109820b1cf2009439185eb075211c42e783bf201a172c38d8f511eaa324c05487090e06141420c86550d120bfc47c83f3089203cc02780978142054204ac0250032140c0a18c93194501ee01885270052082c73c80250e4617dc38d8f510152106404d40318052009439183a908e2173c1e080310b7e17dc2f9871b00f62a4c04b809d1e9e025430887090e1a011c28086550d7e059c17f820e80f717cc2e085bf004a1c8c2f58437081201ec2c685030d92184c09e834c813b00c42fb871b0be616fc01480250e460ea423885cf07822a4c04b8f4f01521c2438686550d7e18444de820e812f0f0454980170052009439185eb075211c42e7850b0a4205340aa81871fae08f40e68a990f16128c0b64031805a00a401287230bd60ea423885cf0062142c29085290bc2177c03d800d0b0212bc6fb812108fe1c24381870d0d361a2435f82c7088e237c1a887470382332c24c8f7b05c21c6c0f282d71c26035c04e8855174d00c60168029004a00c40178581095e37dc2808503204e025c364888320420cba04bc019048900c6012872308e200c47d28213012a011c0b383ed0d721ffa04ac3c1152617ac23885cf0596102a018c017005a009439185eb0b9e0f040188095200a083407b84a70c1d025601483c10032055c253889112461bbc19b4031805a00a401287230bd611c42e783c10b16163430b801f012a03cc06f80dd012e084c549815711f2125c25382950d721adc47e8030812f005c01680250e4617ac23885cf078210dc8028409041a104c2e285c90472025c19b80f6812f005c38887b70e362b7c06540958b1a162c00f800d0782025421b900500c6025c4e18150812b16342c5800d0052009439183a908e2173c1e082131526055c25386b704c2308c2f7814305fe3a1c19b840101b6172c41685e903ee1c6c384809501521954262415787822a4c02ec14d00b9041e72d840a805b00a401287230bd60ea423885cf0782185430c802d1cf2149c3e88fe50416005c0418d1708162f543848419151d020e0cc8dec805b186401480250e4617ac1d48471078200b40418fa5005e084c54981070a020bfc0ab804702ce0fb435286b9041d059e10987870eba0a74108415787822a4c0c381550bba0fda083c3c1152617ac23885cf094e0b22041c02d0c36186430a8029004a1c8c2f584710b9e0f040418017020e140c2538483081623b40884107878200a430a86190c3600b40418017004a1c8c2f585cf1bda06cc37781071c3e0efc523900501ef120c0a6823d05c1020e01284af098614042818ded1926387c1df8105062a2142016c61b0c32185401480250e4617ac23885cf0a4214a42f085df001a3e3403d84af02421c24387869b0c5e0b1c016871b0532327c04183610e9d00b60128c63003e00b47bd80f7185e027420487bf01ca055c3e2402d895e07042ab835f030a00b44a241218bd611c42e78bb90c0a3e2c08682950ac207441a44111836215a43c5887d0e9d01ee2948521002e102c476850b0a4208ba02ec0250e4617ac1d484710b9e0f0408840298052186c03d812101de0f0425f8a930052184c30b825b004a1c8c2f583a908e2173c02e81d7194e0bec118813f07220e3463d88910962332c088c67507650176090807b097e00a430980ef004a1c8c2f584710b9e0f040b386051f1604442b085211186073c02e88a082cf0f0454982ca805301ec09080ef0426096c014858b10820bec0e781d7097e3d44108871c8053085c6cd807b0242096c6c280ef08e2173c04681670e121c2c34d891f035212bc2538029097e005c117c14d036106a6090807b01de11c415e80250e460ea42e783c103521f6210bcd9b00f6048407780250e460ea423885cf0782187c0438167097e21e2090c07b024219341e0807b024201ac01282011b3605d430f85bf1612402c17442018b1616346e38841003e261c3de87bf10fe1b6420a406b89ea220c03588410b1605d2035c255039e0b744508c7900d6124a0bac84112d20c543df85090829059e01287230bd63d3c10d8f8a824301ec01287230bd611c42e781351772181414a856102ce13d4424812117c23d3c2f985811be1059e2e7847100f604d401287230bd618142b08bb9052a08bc088864b04b22d6c731871106b504d623883c11c2e009439183a90b9e19d203dc0250e460ea423885cf026a105c33a8167026a178c03d8175004a1c8c2f584710b9e3e2c5dc822f052a04820b3c1350bc605d403d80250e460f0412681cf1fba) (ReplayFast.packedGroup 6 0x207bc0d3055101c615a81d718f203dc450405f935612dc0c2882a80330ad42fb81d70032017c09b89ab0c9206143f080c51c162284026cc6d0099017e01885f703ae006451f82b5180a11e407989f3124a3ee43fc805f00aa0f9c21c804b187205144f28176803317dc15a803103ae01c423c80f900323a241698c148033301400c8f4117b20b4c6e940198bee1edc5b6869f02c2006207cc5f70062075c60282b5114208c412d85e300bd01c62fb82b503ae0264038823706ce26fc66780c504320002038c5f7056a00c40eb80f7194e31e412d87f901f2015403840f99f3a03b46cd40f78bee04144df81e90f6d02662fb80170e4617ac15a803103ae261c259813f201a32ac6538c791ade084c11c825b013205dc0b880ff0bc20a545a884dd1ad6053472780d70e1619fc37189b1103e065a079cc05087a087a078c7d30255037e06180c700a903761b78a2481b70eb40eb85fb147e2bdc74440d791261ac423689bb0b4e008422340cb8e921e140ed87348157149c16e881c80f701ec14540a987c2174c1f340a7885a2c4204fc5810be612dc4f98e090216212c0c9409d984a0bcc270811b03fa151a048cc0506ca024204dcc0506ca022a04cc1d702ba07a41494097980a004417983e718fe2bac12e828c812b00943d2408f8a46129c047843913f1023e178822b0a46023c21c816907d1023e1e8818d0a460bc425381150012023c58c4091980a0f841f182ed1de9022e6028532810711a42368723075e3352040c88b075a10bc1e483e503f60e3a034c12515a9017e3fc83e307ca0de423d80c71001016617982eb05e20eb401280a70be612a42e58179023d01362fd81851356279417740358f6a245a018c0270e3d00b674782d880531d743ce844f0e95009e013805f005a009439185eb08e201a401480ab0062188439240318f1617ac23886210e3900a6013805900d2013423f805f005a00a401287230bd60ea423885cf0782020429a90051466402c018818706d21c6c01a8295010502062f9802b09520204102808b0f7e172c60680910bbe1032048cc35059a108a045c4a9000a046c0e98a43162600447248b3104c207fa040c4a910ea061477f8557036a051a02cc069004e017c0168029004a1c8c2f583a908e2173c00b80810f1e109431087ab100601643a940818b9e11c4012872307520d8c1a24069804a1c8c2f583a908e2173c0348080810711c42e785eb0c120ea41b1406980be013423f80270866268c44a80250e4600b4014829505321c6c69b80690106192c2b481f10981020e014802d00be009c026847f05321c6c21989a3052a34dc39280698866225423182270a5a00243e08309003e098c03482b0809b11c4026842711ca2b1435d404d8e26017c01380250e46173c802808b009a020c325408b88e2173c32c404d8e4a017c01390050a16098421b804d03a200b401480250e4617ac1d484710b9e200c2318bb5044e0034008882f1c8a046c0ff829503ce182454587690e121c0c36a8689078a111c0158351185101ee0f78290809b009c02f802d0052009439185cf07821c6c0268425084e01ec802846f01071c244a6805c80f7105c805872f0e7a225414c87070e55017631d871c809b2b1c38d80250e46173c23740278b9e00943918213004e1c6c23883c100ba385c026846711ee11ba026c3c100ba385c2e780250e4600a41098027075201ec02684d50d8d013602f825f0782017470b804d004a1c8c04a83fc80f70174014802d004e01ec38d405d811601360128723005200b402f80270e360f04549804d0122205c0dd404d8bd60ea423883c1102e0552013c3c1004e2a4c10980250e4611c42e788090ffd009e02f83c1004e0134231805c809b005c014802d004a1c8c2f583a908e2173c20587090d361b54026843f1ec6054c20c83c6809b17ac23885cf026a102a013c0250e460ea423885cf0782009c0458e17078e00a401287230d2e1a6c34587090093192c02340278782009402f85f7009a01240e8802d08ee1c8c231852d005612a449289d7012e02642aa8015044a32a40138007003603e2024c05f03a217dc01680250e460f04041804d0b12161c00f82b90092118c296802b0952249404b84db11fa0b440584049810616242c3801f05720f04012805f0bee01340e880290e46022c04b89d5051601240a040978782385c04ac5eb075211c42e782950e09012607d804901e201cc748408b80be10fc13085e70252009439183a908e2173c1e3869d0ffa18ea041c57700be00a40168e11004a1c8c2f583a908e2173c041843f08c609847b1840b12ce05342f3870919f2142c34d86d5097a10647304083804a1c8c1d484710b9e0f0470b83c70782385c109847110de1a6c35c8709092e0d147d0407b88e2173c03d8709113d01ee519866d102e3ca202fc717005200943918719047617ac23889210392173c1b9405b804a1c8c2f58cbd054a005c02d8e9d013d016e0e48822808f132c3ce403188e21ccc310873a805b017c023802d078200c470b82130052009439185eb075211c402d8527099e0f2c0aa862109361cea02dc05f008e00b41e080311c2e00a401287230bd60ea423885cf00b600942f98581095e0254041850280bf011c0188029004a0f0429084a700be17cc2c0821b0c36025202fc02d0782)))) (q (q (ReplayFast.packedGroup 6 0x17ec57b80370022017c0128723006a28fc0e884b50aee006438c8c7f087a01042f585dd00c605f42a8801505ce00741f087ef05fe11a46b5858107721d847bf876280c712d42fd82890aba20ac16783e08083007c39040358bf600dc008805f096a007c00c80350082032428b81d480a7160418e4035806e004402f85fb006a0b3c2a88bed07cd00d600785fb006e004402f8a3f03a212d400f80190e32157478980250e4600d421c843d001607042c38e11063a17ac1098a87138235ac0e185e30bbe05bc38b8053005100d601b801100be009451183e3006a0b8c23480cd03aa17ec51f81d11ad61c8c00f80110aee006403981c1021a1c24031850b025a120a031c94d021a1c2c386891f0d7e00ec59d8569115a069a01dc79d17361e2a00fc011006e17ec1d68af70076007c031800700bd018e1d6842f144612d416782cd1e2602ca02fc5fb00c5007e01d85fb075a2bdc008803700be005404c80c7003e018e3f5854f1289007e2fd83ad0076017c00a8099002228fc25a82e706b207440b58f1318fe007c03187e51051031e2fd8023147e12d41ac8f6c80bf00ec2fd83ad15ee10bc01b817d00be0f8402a80f90163171c3f582cf1dbd017e01b803b02fa004c2fd805f16da1fac3ed847a80bf00dc1d6842f0076017c2fd8af7002209f451f807581621f8202fc17d0bf60a2c14485c70fd63b7c3ed82d504ad00ee2fd83ad15ee10bc00880370a8202442a2854316e211e429d8945051200ec00a8b7d00be01d400e83e5060a0c4c11f8aea80eb10bc1d682cd081a114c0f5405f885e0eb41f082cd0fca103201dc00f17da19a2008c0370bf6384c602805f02fa060c03a85c70fd60044217803b0122005451182cd016502461be86c4807715543e1835914460052008c05f00ea1fac0e885c7006e384c012818302fa30142fd80110aaa1f0c3f7835905aa00ec0738015144610e421e82130e4617ac00580190e32178c2ef81c302de28dc01487171c22014e1d58053090d004603a87eb018e0b3402f809103a2171c01b8e1302fa301400c80f307ce0f8421c843d063a31fc008802f01da15d2079c0750fd6031c166805f012207442e380371c2600940be8c050bf600640458439063a00bc26680ed8bbe0cca073c07503a235aa048c0370bf60244063c05f0a9601d43f585c70bf62a1c50c82f481230e4430f408b87c228941be836f0aa901d601b8e1300be05f460285fb147e11e449280e7051a031c03a808b07c202444f28c3880eb00dc70985fb147e039c602807501fe3b3a03ac42f006e384c2fd8019147e031c079807501da187a063c0370bf6039c1468e13180a28fc02f817d01a6005406381051d9e0264193861e820b00dc70985fb01ce301451f80fe818f00dc709805f02fa17ec073828d01a600546028a3f0032006c06380ff97ee117a063cc05018e3b3a073c05f003217ec01b8e1308f212bc4d2849f180a249451f80250e46060c0be8719000e008c13f801517ba02644e08e1101fe0de46b5821307ca17ac20b8439087a002c07340ff8bf600dc7098479095e00646028a3f0046017c0be8007002a0264708892504fe2f744e08183134a127c01287230e3203cc0ac8417087235ac109800b0bd6039e2f181c302ca00a438b83ab0c52024a02fc0371c2617ec02f80e70b8e3d743f540e78bf628fc73a878280bf00dc70985fb00be039c07cca3f00460a4a073c0e700be00dc7098c050bf6171c0e887eb0abe0b3c1f0843d18fe2bac3ab40e7806e17ec5f680f908f5017e073805f01f30df41b7855880bf00dc2fd80e717da017a073c0371c2630142fd83e307ce10e4136901a80bf00dc7098c050bf6017c4a28c6f08f60f9a02fc0370bf6384c60284a908f603e201bc5fb006e0a1402f8c05050628fc0118479124a039c3f080f9000e39d4407847b06aa356c2ac40f982b20f9c21c901a80bf00dc14285fb15ee0ebc1418a3f096e07bc00881ab01ce1f8407c40378bf600dc57b818500be049c407405f806e1f142fd8185096e001402f802518da203c2c380f9865e3dec015810f043503ae0c28c13080900de2fd8037147e0a0425a80eb205e157a075c03706be203a01bcc05128a12bc48b87eb00be009439182ab00320ae415b801f0c3611b439185eb0e3203ac7488037077220a43ae87f703c610d439640eb8e4617ac24f8c050e323b3c02780eb1c22250c3b18d070ec103ae247822881b71d7440c8758818f301404c8075087a210c0794099885e0a3a02fc5fb00be171460287c5054240bc0ee405f8bf6074451f8af70a76249c5fb8ecf01d6017c3f0809902fa09e45ee40998bf606dc2ac8d5b1849017e2fd8553036e30941b7836d07cd006601281d70bee0ad400c8259189a09bc118805f0d3e039400780c508a1017e39185f7056a075c00c82590462013c018826f180a27ac6c48a3f021e036c7a08c7b1d22084c457829501320f8c20b807108da17ac02f860881330a5439185eb08d2034c23d837907ca105c02f860900e301e4529815b021207ca02fc7090e1a195435f846707560fd42ec8670803300c402f8c0500320ad42fb81d703d601c406980f718f2228407287b7035a05143f9869e80e30ad42fb81d716b622bc06380e5046e06b40a287f30311017e00c85f7056a07ac02f809900e203dc4578219018e) (q (ReplayFast.packedGroup 6 0x1401287230002001c008863d0032005c109801d00461e842b280d70da61ba40a9898300661e1a011c0250e46001400e800104260044003863d00321c6401182750066002c7ff83ab1c2217d41808593006900ce2978001000e10e413489f705e206340af8a24804700943918005003a0004109800700321c6423683871032008c0198053001200de21c852d029500ce0df851500321c6412080250e460014236801d000e00440a7837f0292016c3c740238bee000400387470e5614b4060401d8002084c0088017000e18f400c871912ce1eac3ce814d145a035c1e6849b0da61e2c39d87dd08723d8c3a74005804e001c39387950002009453b879100221e64159888f0e4618f400c8719139a00143f686870e9232f439a40138f56053c39f40018022005c0098001000e18f400c8719004a1c8c00e87ab0e9e1ea4002851503f1007600880070002259c00981f1029a173401288210e45004e0008031000e004401287230bee005c009814d085e0eb400e8fa51ec6142c081823d0eb2074414d401d800200c400385f7085e00746b5807902b6074444a817a803b000400880250e46004c0a689bb0e2e1c3c317870b0dc6247c0008031000e004401285f7002e053421789670c7a006438c81d1112a389443680410a16354c29e8a5702e2090c07a801d052a0b1415587b70432301a00ec25f002235f405d40138002004400c87190392053431e823b1861003e80589cd004e032c3cb4005835e24143ee4001804e1c7c1d6842f0002001417580bd1446003c22083e5002602440c5400f885e00041d682eb07ca288c1138c7e80030eb411680010fd610bc1d68011003a3a441f18023001e034c2c74023803a3a44012842f0b59007600087eb085e0eb4003882908223b3c1c88e8d1de60c644fb852d004a2b4c0f5847b02be02440344001885e0eb4003800100463d0405384e68003037c1d68cad0bfa039400080e91051001e00c8031003a00dc023856100aa01d4253808f0a42202c26e82f305d61c4401983ad085e01f4144800703721ebc2a483e2800f015400e8037008e158403a84a70062148426e87110032023c40582eb006601f4144805f000e01ea03ec81b1172405a03dc42f004616b2019c4a700660bf428d814280eb011c039c011029901560088047029a011c2b08037003a00c4253808f0a42202c26e82f305d60b940cd8125006603dc02a40478bee011c2908031006e0074110808f075a100400c819d0762301401985c900be004443b8b5100f5017e01b801d006217f41d78220808f0094391803100be281c11c8047042600dc6b58011002e007431e80190e3226ec06b87090dd219841578bc480bf00dc6b580470022005c00e863d0032120c0128723047a106a023c1d900620eb40088017006e00746b589bb0e16247c0238597015d011e24181b0806f007400c803100ce00240e880250e4617dc023803700a711b400880170c7a006438c821300a6159433e87a080a711b406b82710d4a1ba41d5804d091206c2023c011002e00943918019003a00c4033863d0e32023c246814d0426035c35286e9008e262c026c72b077a1d2a01bc455195602e4020401d8062004431e87d3003a30741ee903b082e10bc0a6802504261c8c06b846d003f1ae401e401d8062007c1d687d30032004431e8719004a1c8c2fb80af201a00746b5814d13761c3435f8037009311b41dc4041885e0eb422b403d892a125c1ce817e806f11b43eb401f804a00c43e980190e3203540088723003e05344dd87090caa00dc3ae83bd0e5900de00880310fa6006438c80d50e4605344dd87090cc21fec15740358e46078c3ae872d08da1a1a00dc6550035007e0188529011e04cc22e801d894e14a401887d3002217dc3e6803d0622202c181880f06fa2d4404b401b87560ef437a84a30e7d005600b863d0e761cfc39984a30ac6146459786fa802300c401b8015180a0ebc00e8037002a30144d58c250bf6007c10983af0e4617ac32480a101d6031414a83b1074a004400c801b0ac22df41bd8581006a0fa402184a10c0e1c0c3448083089100d61d787230bd6301421c843d07a2128410e860709061c24387894d00fa18bc0c08831032d006e01b8015180a26ac14f801f04260ebc39185eb0c920314000801b014203ac1d885c9074a171400c8c29013a0d4422586b30d62195435c8035082e10e421e83d10bc6177c18b821d040631d4282809309e6119a01ac037002a301432480a1075e1c8c2f583a5003e084c614835108961ad438686b30caa26ac062800100362f9c2e280eb013a00641f480430091007632489ab018a013200ac0110bf62bdc00a8075002a00dc2fd8a3f096a0a1c00e855d059e00d45f68ae8806b00542fd8a3f050e12d400e855d059e0d6401281d108f602a200ec037002a17ec51f8287003a2fb41be8440803b17ec51f81d1002a00741f383e10186174a00ec5610bf628fc17581d1002a028400f80190e3235ac10980250e4617ac4dd87030d1211b422483b903c500562fd8011006e017c51f81d1002a1514144819f1826007417382eb0ae900761f383e1019e174a00ac5fb006e004402f8a3f006a010400a83e5003a0f9a00ac2e70162005200ec439004a007c2fd8a3f00220f6423d8359003a0e4c029406387c60f94173847a8083) (ReplayFast.packedGroup 6 0xfe44780010e3627340138299113e1c3c317803915663cca01cc88f004e000438d889f0e1a1afc39a80f51c2e084c24b400380a60054001903b001200e401b803f04aa0154119813b01f900fe00a800300a640ec0048039006e000438d85ed04260094391846d03760eac01f86b30e12111c0108f8a807f1c64000871b0cda195406c8979009900e600183ad007e00e4001803f20760054442403f887214b4497403980a6000c21c803f0be600e201fcc0d13460c1420e883a8073000c21c83ad1486026c51f8bf7007200940f540398002352c5ee401388da084c00887330e8e00f458e8012802311b440c400380a60054000871b004a1c8c001825f04aa004402b81bb042609ec1d5841f007e1aea001c015000600e42178044807317cc00085e7007214d408e8113180a01441f283e316520de42668d2880a307dc19540398be6009400080390952046c26b89cf180a03741f040458be600943918053002a105c2ef8045007212a408d812309b621c429f4045842611b4000871b0bda0112001c0250e4611b4000871b0bda014c00a8003082e10bc2ef8213031e01160388f8b0e1a1afc01e40038be6009402980150002014407d804500b221240ff80110b8e1724606851700060754637808a80b301142f98025000239240fa82a7147e30840c882ef1d1901462d88203040e17240284053800209842f98031038a131c21e8043029e013c0068163043a081c60280519c920bda027c043087a098426381c5000206841a18b79040635341f4402f8f2e29dc3f6401b80361bb401e401b890606c4322839d0b3a3c642b18fcc802b0054000871b004e00bc02787870f22084c00d82990e6e10ac27786b90d86224c317874515361e741ee874a809f00bc02785290a42003402880e100d6193421783ad0c02103430a84f880a300bc0278529001a14840138001004a1c8c2368051038a1e542b482da80a3009402785290e4614842858537008d013e01380010e364014028804f04be222c44787351e3a400401282670e4501468028255111601aa027d005004a1c8c519803508da1c64000871b0bda011c2d085a70042013c671895c809f000438d86810cfe19b43588861154e111a023c46d14661c64000871b05be0cd444f4035804e000438d8f1d129500be73c848d1cf2009c00a80010e361e4439b8a07011e08e412a84910e3200941b48722802b000438d83eb002a223c0128723139a009c14c889f0e121c34387866d0d7e18bc5cd87851cf23ccc0238960802b0094000801b07d61c6c39180350e3200541ee808f00ae09ec35d86c30caa18bc64f804c802b00d438c801500021c6c39185f100360fac236802f146612447c5833505bd00d600a801b07d6073c2ff8c0513e5005639183ab0002006c0ef83eb002a16842ee871904aa17fc6028035126e221c20b86110c2a2244450846d1e9e0bfc02786fe806b000400d83eb002e095450380470e3617c40ef8483029a11b40d282990069006e03087d300cd00563918015082e108420f8c1d0e7e1cac3998a07011e095439d801b0e310056391805100b200540438255140e005c029872b0e6611b44744053802e014c3a7878b016a21f2029c483002e077c7e68563122606c200ac0590e460eac0ef80010e361c64029805b0029014e000805903be0fac48e87190e461c6c02d80530e7d016e1d586ae80b31c8c04782c30e46077c32a86bb08da00f2028c05100b1014e395801b80021c6c0e685f10ac6005c4c586eb0dd2014c00d401580021c6c38c81cd183a40ec1e7801480b3000438d87230be2077c1f58bd10d4a195444986bb00b230741ee903b1fd2011c1e781ae80b30fac02c81cf0a7217fc253847880b31c8c5e886ad0ce6000438d87191466218202ac1cf14160aec573405380423bea023c52900de002c046861703290106393802503c20094391848100021c6c2f8829908da20643998223006b108403b4033814a0fac393800500461c62015c239014a02242148535098d008e01287230e4e003401580e300461d043ac81190e5900ae0128429001d008e000871b053210bc1e480250e46337c0f6867f0dd2008c02c82490221008e000871b002e08d42b289b0803b007400680e10e561d1c12a8727004a1c8c007846d075a10bc44587d50a6a209435e824b1269007600680e10e26004e0df80010e360a6443340058412001439080118be6009400083ad085e0044009812f03d6007402084cd01a20f7c23d83c906de290c5fb84b51a550076217852f00b20202009c275047d001600287210e3a009439180010e3617c423680170bb6000438d80130046144c00e402380021c6c156842f041205344018275079234647d583f8803b000438d836b165e1c2a009c75319be0e742b281c6802317cc00083ad085e0044254802b00b232ac51183e509c204040568c1f04b900461d685f30a6a222c11f804104ca3da45fb400780021c6c2f881ed01ae34642b28012800b00045b4871a8003009c38f80050002009400380110e4500661c5829a802317342868dcb1375001e00284bb00e500060028001000e004431e87ad002e158c10a809500323f2406b86e88033001c00280190f1a146400e4019804a001c000879f003210e47b18486803b009400380010022005c3cf878d083e01fa002c0070e4e))) (q (ReplayFast.packedGroup 5 0x1c6c0128723008217c41d58037001e1cf40de86350e75003e000871b052e03d421088d6801b0024002800300021c6c3ae87370e960a5c54d80410d0200dc3308a030f390016000871b004a1c8c2f88005097e023c23680010e36000c50b870f0c5e3d44006874115361cb2006c00300023d4438d80a503962eea002c0010e36009439185f100060014290846d142e00a438686bf173600ec3ac844f0e8d001e006801d0e6d001601280030346122c003800503c2003620f8034800f009400084af009616044f9809f0a0200b42ad4005802e0094391800300021c6c7a8821308da006c01e84bb0d721b0c00381ed0c5e2a6c3a04003800a00340278027002a0014130800d087e179c2858fe500060004098400d802a003405189cd002a00340518005001e4014013802e801f003400180150002142c00780270261003e2858015001a028c39180030a5e223c00b814d004e08f43c2400d800a09840e284c7087a010c3d8800d02c6087400c8207180a303441e8062800b0054000871b001e004c12f80050042009439180391116045c285846d09820daa01cc0250e46231c00a8003001e008400b80270f2e1e1413b87990e6a1e54323850f0ac615c2010c01304be003c005852f18460212002c0050026097c00780030c7a00540128723042611b401c8251029a035c35c86e91c3a03d424b8421003b10ac3c34005802a003c38c80010e36009c00e8021000a1e42010c0010e36005438c801d0006004c007800b1ffe015c10989671c2218f420f8301039a30dc03c86370756076200ec73d186e1e7a009c0150e4e009439180150002009c001800f19be04c4010846d001e005466f8003002e004c01f801d0d061a1448f86bf036215940b9403f8f0e1d2c41c8736802711b400783eb03be004c40c803588421cca010c0250e4611b4000871b0e3200141f581df1032015a007c015001e00fc010825513ee00d201fc01504be40ec01ac0a3007d008600783a1004a011c391400f802a1c9c0128723004e000c31e8443001e008421c826b0a16053423681390982182a010c255007d003e22180030c7a0054000800f04be40ec44a8ab30e6a105c1598a7708c9003e38a800f00421c6400a800312ce005c01a851511c100d638c85db000618f400a80010e361b4c36d86df0ce63e8c4b99006801f1c64000871b055a28cc000871b0e3207341c0866b112611b444f4003802a014c00180a3001e00d40139000801f0114000871b002a000c05187230be2223c029800f139a009c7c587350f0a09dc38686bf0c8d003e02281cf002a000c051805309522774007404584aa005400180a300a6) (q (ReplayFast.packedGroup 4 0x1d6c3cb829701de0b7405587351e661d243c288d10d01002e002800b0c9a08046c5882902ea187c18a831300da3a242e189df1b4a0cfc2f08da680171c9c004c00b001213940018513001a003c3ad400d800a0c840018383001a0094391842f0bca045c1248d6b0479003e004839d000a0c8400183830016003401280010e361cd44e681ed0d72191a006c25900ca10dc05f400b80120c84272800c8013002c0048d890e39002600184e5001235ac0008f510e3617b4012872308da218c387862f001a003c7968196801f00140d180e306720c92006c005000600ac0114009800a10bc00185e5011200241cf803280171394002878508663fec3a4851500061d6c3a48247000204c415280b6800b0014018400780061c5a002c003000a362400580070eb2000c3ae87f7004a00443914007800a001c096850b04ea002c6c480010e360094391800f08da07b448386b90e1236ec01d4007800a362400380010e360094391821308da07b400f400b800a3624006800b0e4e0964001852904e603c2006c7d30e4d0016002800d03460094391872708da084c00180011ea21c6c2f8800f002639a43ae874b048e2eea009c46d00021c6c44f8709129a206402e400f88da084c0018d6b0ba232cc06d400d80061c5c38a800d0006029400480050002) (ReplayFast.packedGroup 1 0xe000c38c80010e3617b401280490e45000e01380050006000438d80090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1818810 : (runProg 6 (evenMask 217) (s1818810,get4 s1818810 0) p1818810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h2 h60 h63 h122 h123 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u127 := (R (R u2 Z3937 2) u63 63)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R u2 Z3913 2) u96 96)
  have u48 := (R (R u2 Z3923 2) u112 112)
  have u56 := (R (R u2 Z3931 2) u120 120)
  have u62 := (R (R u2 Z3935 2) u126 126)
  have good : Claims4 f s1818810 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z1318 u122 122),Z2201,(R u62 Z3168 62)⟩,⟨(R Z550 u10 10),Z1465,(R u48 Z2383 48),Z3616⟩,⟨(R u65 Z826 65),Z1754,(R Z2641 u123 123),Z3861⟩,⟨Z1043,Z1958,(R u127 Z2843 127),Z4084⟩⟩,⟨⟨(R u65 Z396 65),Z1350,(R u48 Z2230 48),Z3318⟩,⟨Z580,Z1513,(R u57 Z2490 57),Z3715⟩,⟨Z886,Z1799,(R u124 Z2675 124),(R u2 Z3919 2)⟩,⟨Z1105,(R (R (R Z2062 u72 72) u112 112) u120 120),(R u57 Z2914 57),Z4127⟩⟩,⟨⟨Z460,(R u32 Z1380 32),(R Z2271 u112 112),Z3433⟩,⟨(R u70 Z661 70),(R u32 Z1595 32),(R (R Z2564 u18 18) u34 34),Z3763⟩,⟨Z942,Z1840,Z2727,Z4032⟩,⟨Z1190,Z2117,(R u121 Z2940 121),Z1190⟩⟩,⟨⟨Z506,(R u124 Z1417 124),Z2325,Z3566⟩,⟨(R u71 Z720 71),Z1720,(R Z2592 u122 122),Z3805⟩,⟨Z992,Z1892,Z2753,Z4056⟩,⟨Z1263,(R Z2164 u122 122),(R u128 (R u124 Z3096 124) 128),Z1263⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1322,Z2209,(R (R u62 Z3181 62) u64 64)⟩,⟨Z557,Z1475,Z2421,Z3620⟩,⟨(R u65 Z834 65),Z1777,(R Z2646 u123 123),Z3876⟩,⟨(R Z1053 u69 69),(R u71 Z1994 71),(R u127 Z2847 127),Z4104⟩⟩,⟨⟨(R u65 Z405 65),Z1356,Z2238,Z3333⟩,⟨Z610,(R (R Z1533 u96 96) u126 126),(R u121 Z2519 121),Z3721⟩,⟨(R Z895 u66 66),(R (R Z1823 u4 4) u34 34),(R u124 Z2682 124),(R u2 Z3929 2)⟩,⟨(R u71 Z1144 71),(R u57 Z2070 57),(R u57 Z2918 57),Z4147⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1387 32),Z2299,Z3439⟩,⟨(R u70 Z670 70),(R (R u32 Z1612 32) u64 64),Z2568,Z3778⟩,⟨(R Z950 u67 67),Z1848,Z2734,Z4037⟩,⟨(R u57 Z1220 57),(R (R Z2141 u10 10) u34 34),(R u121 Z2944 121),(R u57 Z1220 57)⟩⟩,⟨⟨Z513,Z1430,Z2329,Z3572⟩,⟨(R u71 Z727 71),Z1725,Z2615,Z3827⟩,⟨Z1000,(R Z1904 u69 69),(R u62 (R u56 Z2764 56) 62),Z4065⟩,⟨(R Z1292 u10 10),(R Z2169 u122 122),(R u62 (R u57 Z3110 57) 62),(R Z1292 u10 10)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1339,(R Z2220 u123 123),(R u128 (R u127 Z3239 127) 128)⟩,⟨Z568,Z1479,(R u127 Z2427 127),Z3654⟩,⟨Z872,Z1784,Z2651,Z3881⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R u56 Z2862 56),Z4113⟩⟩,⟨⟨(R u65 Z412 65),(R Z1371 u123 123),Z2253,Z3341⟩,⟨Z618,Z1571,(R u121 Z2528 121),Z3735⟩,⟨Z926,Z1828,Z2689,Z4018⟩,⟨(R u71 Z1152 71),(R u121 Z2098 121),(R u57 Z2923 57),(R u71 Z1152 71)⟩⟩,⟨⟨Z480,Z1403,Z2305,Z3509⟩,⟨(R u70 Z677 70),(R u65 Z1675 65),Z2577,Z3784⟩,⟨(R (R Z974 u4 4) u18 18),Z1852,Z2742,Z4042⟩,⟨(R u121 Z1249 121),Z2147,(R u62 (R u57 Z2953 57) 62),(R u121 Z1249 121)⟩⟩,⟨⟨(R Z522 u67 67),Z1450,(R u62 (R u48 Z2341 48) 62),Z3578⟩,⟨Z735,Z1733,Z2620,Z3831⟩,⟨Z1004,(R u70 Z1941 70),(R (R Z2801 u120 120) u126 126),Z4070⟩,⟨Z1297,Z2191,(R u57 Z3124 57),Z1297⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1345,(R u48 Z2224 48),(R u128 (R u127 Z3246 127) 128)⟩,⟨Z576,(R u62 (R u32 Z1485 32) 62),(R (R u48 Z2459 48) u64 64),Z3708⟩,⟨Z878,(R Z1795 u67 67),(R u56 Z2659 56),(R u2 Z3909 2)⟩,⟨(R u70 Z1099 70),Z2011,(R (R u56 Z2880 56) u64 64),Z4118⟩⟩,⟨⟨Z453,Z1375,(R u124 Z2263 124),Z3422⟩,⟨(R Z627 u69 69),(R u127 Z1576 127),Z2537,Z3759⟩,⟨Z933,Z1835,Z2712,Z4023⟩,⟨Z1158,(R u121 Z2106 121),(R u57 Z2927 57),Z1158⟩⟩,⟨⟨(R (R Z500 u3 3) u9 9),(R u124 Z1410 124),Z2315,Z3515⟩,⟨(R u7 Z688 7),(R u65 Z1682 65),Z2586,Z3791⟩,⟨Z979,Z1884,Z2749,Z4051⟩,⟨(R u121 Z1257 121),Z2154,(R u57 Z3013 57),(R u121 Z1257 121)⟩⟩,⟨⟨Z527,Z1456,(R (R Z2378 u112 112) u126 126),Z3591⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1743 u66 66),Z2630,Z3837⟩,⟨Z1035,(R u70 Z1949 70),(R u56 Z2807 56),Z4079⟩,⟨Z1307,Z2195,(R u121 Z3148 121),Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1319 u122 122),Z2203,(R u62 Z3176 62)⟩,⟨(R Z552 u4 4),Z1466,(R u48 Z2384 48),Z3617⟩,⟨(R u65 Z828 65),(R (R Z1768 u3 3) u33 33),(R Z2642 u123 123),Z3873⟩,⟨Z1045,(R u71 Z1988 71),Z2844,Z4085⟩⟩,⟨⟨(R u65 Z399 65),Z1351,Z2232,Z3320⟩,⟨(R (R (R Z601 u5 5) u9 9) u14 14),(R (R Z1529 u96 96) u126 126),(R u57 Z2493 57),Z3716⟩,⟨Z889,(R Z1820 u34 34),Z2676,(R u2 Z3921 2)⟩,⟨(R u7 Z1113 7),(R (R (R Z2063 u72 72) u112 112) u120 120),(R u57 Z2915 57),Z4133⟩⟩,⟨⟨Z463,(R u32 Z1381 32),Z2276,Z3434⟩,⟨(R u70 Z664 70),(R (R u32 Z1609 32) u64 64),(R (R Z2565 u18 18) u34 34),Z3764⟩,⟨(R Z945 u67 67),Z1841,Z2729,Z4033⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R Z2138 u34 34),(R u121 Z2941 121),(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z507,(R u124 Z1421 124),Z2326,Z3568⟩,⟨(R u71 Z721 71),Z1721,(R Z2593 u122 122),Z3806⟩,⟨Z993,Z1895,(R u56 Z2754 56),Z4057⟩,⟨Z1269,(R Z2166 u122 122),(R u128 (R u124 Z3097 124) 128),Z1269⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1325,Z2214,(R (R u62 Z3182 62) u64 64)⟩,⟨Z561,Z1476,(R u127 Z2422 127),Z3645⟩,⟨(R u65 Z835 65),Z1778,Z2647,Z3877⟩,⟨(R Z1056 u69 69),(R u71 Z1997 71),(R u127 Z2849 127),Z4106⟩⟩,⟨⟨(R u65 Z408 65),Z1360,(R u48 Z2241 48),Z3335⟩,⟨Z612,Z1534,(R u121 Z2522 121),Z3722⟩,⟨(R Z896 u66 66),(R Z1824 u4 4),Z2683,Z4015⟩,⟨(R u71 Z1146 71),(R u57 Z2076 57),(R u57 Z2919 57),Z4148⟩⟩,⟨⟨(R Z471 u66 66),Z1389,Z2302,Z3443⟩,⟨(R u70 Z673 70),(R (R u32 Z1613 32) u64 64),Z2570,Z3780⟩,⟨Z951,Z1849,Z2736,Z4038⟩,⟨(R u57 Z1223 57),(R (R Z2142 u10 10) u34 34),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u57 Z1223 57)⟩⟩,⟨⟨Z516,Z1431,(R u48 Z2330 48),Z3574⟩,⟨(R u71 Z729 71),Z1727,Z2616,Z3828⟩,⟨Z1001,(R u70 Z1935 70),Z2785,Z4066⟩,⟨(R (R Z1293 u10 10) u18 18),Z2170,(R u62 (R u57 Z3111 57) 62),(R (R Z1293 u10 10) u18 18)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1341,(R Z2221 u123 123),(R u128 (R u127 Z3240 127) 128)⟩,⟨Z571,Z1480,(R Z2430 u112 112),Z3656⟩,⟨Z873,Z1786,(R u56 Z2653 56),(R u2 Z3903 2)⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),(R u56 Z2865 56),Z4114⟩⟩,⟨⟨Z417,(R Z1372 u123 123),(R u124 Z2257 124),Z3384⟩,⟨Z619,Z1572,(R u121 Z2529 121),Z3737⟩,⟨Z928,Z1829,(R u124 Z2693 124),Z4020⟩,⟨(R u71 Z1153 71),(R u121 Z2100 121),(R u57 Z2924 57),(R u71 Z1153 71)⟩⟩,⟨⟨Z484,Z1404,Z2306,Z3510⟩,⟨(R u70 Z679 70),(R u65 Z1676 65),Z2579,Z3786⟩,⟨(R (R Z975 u4 4) u18 18),Z1880,Z2745,Z4043⟩,⟨(R u121 Z1251 121),Z2148,(R u57 Z2954 57),(R u121 Z1251 121)⟩⟩,⟨⟨(R Z524 u67 67),Z1451,Z2360,Z3579⟩,⟨Z739,Z1736,Z2621,Z3832⟩,⟨(R (R (R Z1027 u5 5) u17 17) u22 22),(R u70 Z1944 70),(R (R Z2803 u120 120) u126 126),Z4071⟩,⟨Z1298,Z2192,(R u127 (R u121 Z3142 121) 127),Z1298⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1346,Z2225,(R u128 (R u127 Z3247 127) 128)⟩,⟨Z577,(R u62 Z1488 62),(R (R u48 Z2460 48) u64 64),Z3710⟩,⟨Z880,(R Z1796 u67 67),(R u56 Z2660 56),(R u2 Z3911 2)⟩,⟨(R u70 Z1100 70),(R u56 (R u48 Z2019 48) 56),(R (R u56 Z2881 56) u64 64),Z4123⟩⟩,⟨⟨Z454,(R u32 Z1376 32),Z2264,Z3424⟩,⟨(R Z628 u69 69),(R u127 Z1578 127),Z2541,Z3760⟩,⟨Z935,Z1836,Z2721,Z4025⟩,⟨Z1163,(R u121 Z2107 121),(R u57 Z2928 57),Z1163⟩⟩,⟨⟨Z501,(R u124 Z1411 124),Z2317,Z3522⟩,⟨(R u7 Z697 7),(R u65 Z1684 65),(R Z2588 u122 122),Z3792⟩,⟨Z981,Z1886,Z2750,Z4052⟩,⟨(R u121 Z1258 121),Z2156,(R u57 Z3014 57),(R u121 Z1258 121)⟩⟩,⟨⟨Z533,Z1457,(R (R Z2379 u112 112) u126 126),Z3596⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),(R Z1744 u66 66),Z2633,Z3839⟩,⟨Z1037,(R u70 Z1950 70),(R u56 Z2809 56),Z4080⟩,⟨Z1309,Z2197,(R u121 Z3149 121),Z1309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1320 u122 122),Z2205,(R (R u62 Z3179 62) u64 64)⟩,⟨(R (R Z553 u4 4) u10 10),Z1468,Z2419,Z3618⟩,⟨(R u65 Z830 65),Z1774,(R Z2644 u123 123),Z3874⟩,⟨Z1048,(R u71 Z1991 71),Z2845,Z4102⟩⟩,⟨⟨(R u65 Z402 65),Z1353,(R u48 Z2234 48),Z3322⟩,⟨(R (R (R Z602 u5 5) u9 9) u14 14),(R (R Z1530 u96 96) u126 126),(R u57 Z2499 57),Z3718⟩,⟨(R Z892 u66 66),(R (R Z1821 u4 4) u34 34),Z2677,(R u2 Z3925 2)⟩,⟨(R u71 Z1139 71),Z2064,(R u57 Z2916 57),Z4134⟩⟩,⟨⟨Z466,Z1383,Z2278,Z3436⟩,⟨(R u70 Z667 70),(R (R u32 Z1610 32) u64 64),(R (R Z2566 u18 18) u34 34),Z3775⟩,⟨(R Z947 u67 67),Z1846,Z2730,Z4034⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R Z2139 u10 10) u34 34),(R u121 Z2942 121),(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨Z510,(R Z1422 u96 96),Z2327,Z3569⟩,⟨(R u71 Z723 71),Z1722,Z2594,Z3823⟩,⟨Z998,(R Z1900 u69 69),(R u62 (R u56 Z2755 56) 62),Z4058⟩,⟨(R (R Z1290 u10 10) u18 18),(R Z2167 u122 122),(R u124 Z3098 124),(R (R Z1290 u10 10) u18 18)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1330,(R Z2217 u123 123),(R u62 Z3183 62)⟩,⟨Z562,Z1477,(R u127 Z2424 127),Z3652⟩,⟨(R u65 Z837 65),Z1780,(R u56 Z2648 56),Z3878⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R u127 Z2850 127),Z4107⟩⟩,⟨⟨(R u65 Z409 65),Z1365,Z2251,Z3337⟩,⟨Z613,(R u32 Z1535 32),(R u121 Z2523 121),Z3724⟩,⟨Z898,(R (R Z1825 u4 4) u34 34),(R u124 Z2687 124),Z4016⟩,⟨(R u71 Z1148 71),(R u121 Z2093 121),(R u57 Z2921 57),Z4153⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1392 32),Z2303,Z3446⟩,⟨(R u70 Z674 70),(R u65 Z1670 65),Z2571,Z3782⟩,⟨(R (R Z972 u4 4) u18 18),Z1850,Z2738,Z4039⟩,⟨(R u57 Z1229 57),(R (R Z2143 u10 10) u34 34),(R u62 (R u57 Z2951 57) 62),(R u57 Z1229 57)⟩⟩,⟨⟨Z519,Z1438,(R u62 (R u48 Z2332 48) 62),Z3575⟩,⟨(R u71 Z730 71),Z1730,Z2618,Z3829⟩,⟨Z1002,(R u70 Z1938 70),Z2786,Z4067⟩,⟨(R (R Z1294 u10 10) u18 18),Z2185,(R u62 (R u57 Z3112 57) 62),(R (R Z1294 u10 10) u18 18)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1343,(R Z2222 u123 123),(R u128 (R u127 Z3241 127) 128)⟩,⟨Z574,Z1481,(R (R u48 Z2456 48) u64 64),Z3658⟩,⟨Z875,Z1789,(R u56 Z2654 56),(R u2 Z3905 2)⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),(R u56 Z2869 56),Z4116⟩⟩,⟨⟨Z450,(R Z1373 u123 123),Z2258,Z3385⟩,⟨Z622,(R u127 Z1573 127),(R u121 Z2531 121),Z3739⟩,⟨Z929,Z1833,(R Z2696 u120 120),Z4021⟩,⟨(R u71 Z1155 71),(R u121 Z2102 121),(R u57 Z2925 57),(R u71 Z1155 71)⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),(R u124 Z1405 124),Z2307,Z3512⟩,⟨Z682,(R u65 Z1679 65),Z2580,Z3787⟩,⟨(R Z976 u4 4),Z1881,Z2747,Z4048⟩,⟨(R u121 Z1252 121),Z2150,(R u57 Z2955 57),(R u121 Z1252 121)⟩⟩,⟨⟨(R Z525 u67 67),Z1453,Z2362,Z3581⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1741 u66 66),Z2624,Z3833⟩,⟨Z1032,(R u70 Z1946 70),(R (R Z2805 u120 120) u126 126),Z4072⟩,⟨Z1301,Z2193,(R u127 (R u121 Z3143 121) 127),Z1301⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1347,Z2227,(R u127 Z3257 127)⟩,⟨Z578,(R u62 (R u32 Z1494 32) 62),(R (R u48 Z2461 48) u64 64),Z3712⟩,⟨Z882,(R Z1797 u67 67),Z2663,(R u2 Z3915 2)⟩,⟨(R u70 Z1102 70),(R u56 (R u48 Z2028 48) 56),(R (R u56 Z2884 56) u64 64),Z4125⟩⟩,⟨⟨Z457,Z1377,(R u124 Z2265 124),Z3427⟩,⟨(R Z631 u69 69),(R u127 Z1579 127),(R Z2562 u34 34),Z3761⟩,⟨Z937,Z1837,Z2722,Z4026⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u121 Z2109 121),(R u57 Z2929 57),(R u56 (R u32 Z1172 32) 56)⟩⟩,⟨⟨Z503,Z1415,Z2323,Z3563⟩,⟨(R u71 Z714 71),(R u65 Z1685 65),(R Z2589 u122 122),Z3801⟩,⟨Z985,Z1889,Z2751,Z4053⟩,⟨(R u121 Z1260 121),Z2158,(R u57 Z3015 57),(R u121 Z1260 121)⟩⟩,⟨⟨Z534,Z1460,(R (R Z2381 u112 112) u126 126),Z3614⟩,⟨(R u65 Z821 65),(R Z1745 u66 66),Z2636,Z3840⟩,⟨Z1039,(R u70 Z1951 70),(R u56 Z2810 56),Z4081⟩,⟨Z1312,Z2198,(R u121 Z3150 121),Z1312⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1321 u122 122),Z2207,(R (R u62 Z3180 62) u64 64)⟩,⟨Z556,Z1471,(R u127 Z2420 127),Z3619⟩,⟨(R u65 Z832 65),Z1775,(R Z2645 u123 123),Z3875⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),(R u127 Z2846 127),Z4103⟩⟩,⟨⟨(R u65 Z403 65),Z1354,(R u48 Z2236 48),Z3331⟩,⟨Z609,(R (R Z1531 u96 96) u126 126),(R u121 Z2516 121),Z3719⟩,⟨(R Z894 u66 66),(R (R Z1822 u4 4) u34 34),(R u124 Z2681 124),(R u2 Z3927 2)⟩,⟨(R u71 Z1142 71),(R u57 Z2067 57),(R u57 Z2917 57),Z4135⟩⟩,⟨⟨(R Z468 u66 66),(R u32 Z1386 32),Z2297,Z3437⟩,⟨(R u70 Z668 70),(R (R u32 Z1611 32) u64 64),(R (R Z2567 u18 18) u34 34),Z3776⟩,⟨(R Z949 u67 67),Z1847,Z2732,Z4036⟩,⟨Z1216,(R Z2140 u10 10),(R u121 Z2943 121),Z1216⟩⟩,⟨⟨Z512,Z1428,Z2328,Z3570⟩,⟨(R u71 Z726 71),Z1724,Z2613,Z3826⟩,⟨Z999,(R Z1901 u69 69),(R u62 Z2758 62),Z4063⟩,⟨(R Z1291 u18 18),(R Z2168 u122 122),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z1291 u18 18)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1332,(R Z2219 u123 123),(R (R u62 Z3184 62) u64 64)⟩,⟨Z567,Z1478,(R u127 Z2425 127),Z3653⟩,⟨Z840,Z1783,Z2650,Z3879⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),(R Z2855 u120 120),Z4108⟩⟩,⟨⟨(R u65 Z411 65),(R Z1370 u123 123),(R u124 Z2252 124),Z3339⟩,⟨Z616,(R u32 Z1539 32),(R u121 Z2525 121),Z3733⟩,⟨Z907,Z1827,(R u124 Z2688 124),Z4017⟩,⟨(R u71 Z1150 71),(R u121 Z2096 121),(R u57 Z2922 57),(R u71 Z1150 71)⟩⟩,⟨⟨Z474,(R Z1399 u60 60),Z2304,Z3508⟩,⟨(R u70 Z676 70),(R u65 Z1673 65),Z2573,Z3783⟩,⟨(R Z973 u18 18),Z1851,Z2739,Z4041⟩,⟨(R u121 Z1246 121),Z2145,(R u62 (R u57 Z2952 57) 62),(R u121 Z1246 121)⟩⟩,⟨⟨(R Z521 u67 67),Z1444,(R u62 Z2335 62),Z3577⟩,⟨(R u71 Z732 71),Z1731,Z2619,Z3830⟩,⟨Z1003,(R u70 Z1940 70),(R (R Z2800 u120 120) u126 126),Z4068⟩,⟨(R (R Z1295 u10 10) u18 18),Z2188,(R u57 Z3123 57),(R (R Z1295 u10 10) u18 18)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1344,Z2223,(R u128 (R u127 Z3245 127) 128)⟩,⟨Z575,(R u32 Z1482 32),(R (R u48 Z2458 48) u64 64),Z3707⟩,⟨Z876,(R Z1794 u67 67),Z2657,(R u2 Z3907 2)⟩,⟨(R u70 Z1097 70),Z2005,(R u56 Z2871 56),Z4117⟩⟩,⟨⟨Z451,(R Z1374 u123 123),(R u124 Z2259 124),Z3386⟩,⟨Z625,(R u127 Z1575 127),(R u121 Z2532 121),Z3758⟩,⟨Z931,Z1834,Z2700,Z4022⟩,⟨(R u71 Z1156 71),(R u121 Z2104 121),(R u57 Z2926 57),(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z498 u3 3) u9 9),Z1409,Z2311,Z3514⟩,⟨Z686,(R u65 Z1681 65),Z2583,Z3789⟩,⟨(R (R Z977 u4 4) u18 18),Z1883,Z2748,Z4049⟩,⟨(R u121 Z1255 121),Z2152,(R u57 Z2956 57),(R u121 Z1255 121)⟩⟩,⟨⟨(R Z526 u67 67),Z1455,(R (R Z2376 u112 112) u126 126),Z3589⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1742 u66 66),Z2627,Z3835⟩,⟨Z1034,(R u70 Z1947 70),Z2806,Z4078⟩,⟨Z1303,Z2194,(R u127 (R u121 Z3144 121) 127),Z1303⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1348,(R u48 Z2228 48),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z579,Z1512,Z2488,Z3713⟩,⟨Z884,(R Z1798 u67 67),(R u56 Z2666 56),(R u2 Z3917 2)⟩,⟨(R u70 Z1103 70),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R u56 Z2885 56) u64 64),Z4126⟩⟩,⟨⟨Z459,Z1378,(R u124 Z2269 124),Z3432⟩,⟨(R Z632 u69 69),(R Z1581 u96 96),(R Z2563 u18 18),Z3762⟩,⟨Z939,Z1839,Z2725,Z4027⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2112,(R u121 Z2939 121),(R u56 (R u32 Z1181 32) 56)⟩⟩,⟨⟨Z504,(R u124 Z1416 124),Z2324,Z3564⟩,⟨(R u71 Z717 71),Z1687,(R Z2591 u122 122),Z3803⟩,⟨Z991,Z1890,Z2752,Z4054⟩,⟨(R u121 Z1261 121),Z2161,(R u128 (R u124 Z3095 124) 128),(R u121 Z1261 121)⟩⟩,⟨⟨Z537,Z1462,Z2382,Z3615⟩,⟨(R u65 Z824 65),Z1746,Z2639,Z3841⟩,⟨Z1041,Z1952,(R u56 Z2812 56),Z4083⟩,⟨(R Z1317 u122 122),Z2200,(R u62 Z3167 62),(R Z1317 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1818810 ok1818810)
