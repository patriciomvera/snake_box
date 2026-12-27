import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1095567 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906676941) (lf 155653) (lf 155653)) (node (lf 56628003266595) (lf 3424613) (lf 56628003266595) (lf 56628003266595)) (node (lf 12685107373) (lf 128657491050586) (lf 12685107373) (lf 12685107373)) (lf 999917878962176150)) (node (node (lf 927837191354318982) (lf 1859795) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 14630469637) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421873) (lf 53332555767885)) (node (node (lf 48930482233367) (lf 3211529) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827363070096) (lf 1187924) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1646665) (lf 123709890961617)) (node (node (lf 10671579287) (lf 3522871) (lf 10671579287) (lf 10671579287)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 62129454227497))) (node (node (node (lf 172037) (lf 69826438324271) (lf 172037) (lf 172037)) (node (lf 8486322024707362447494) (lf 3482023) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 35738356211743) (lf 131956831289446) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769429)) (node (node (lf 12013707411) (lf 16711876792) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 1187847) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 53332690001999)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973740197) (lf 17046839422) (lf 101716973740197) (lf 101716973740197)) (lf 128107668906183) (lf 8634112179769926238370)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (node (lf 101716973658265) (lf 123157785346106) (lf 101716973658265) (lf 101716973658265)) (lf 14966972619) (lf 136905372803301))) (node (node (node (lf 79790579942186610048679940) (lf 140203773452463) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117039) (lf 1117015867454570696)) (node (node (lf 99516071190675) (lf 140203773386943) (lf 99516071190675) (lf 99516071190675)) (node (lf 91277957943850287122169894) (lf 13422878792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 120407194820755) (lf 3178785) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638307581975) (lf 139648178307096) (lf 34638307581975) (lf 34638307581975)) (lf 58829979623499) (lf 1062975421309026468)) (node (node (lf 15235080355) (lf 3244363) (lf 15235080355) (lf 15235080355)) (node (lf 1414164371881811994) (lf 136352327729216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132505178579145) (lf 61030211084331))) (node (node (node (lf 1679493) (lf 111225898279995991999184976) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 35738356260913) (lf 121510733439179)) (node (node (lf 84023517546408279781031942) (lf 3162371) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446959) (lf 16644104312) (lf 62126769446959) (lf 62126769446959)) (lf 56630687948871) (lf 1843297)) (node (node (lf 12684894365) (lf 3195179) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 100067638165556) (lf 1515577) (lf 1515577)) (lf 5436448843) (lf 1071984270166999206)) (node (node (lf 99517413531813) (lf 3539287) (lf 99517413531813) (lf 99517413531813)) (node (lf 855786745484361882) (lf 15435874388) (lf 855786745484361882) (lf 855786745484361882)) (lf 5704818709) (lf 62129722712141)))) (node (node (node (node (lf 1204357) (lf 62129856929895) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 3457383) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559221) (lf 125359358771296) (lf 12953559221) (lf 12953559221)) (lf 1777753)) (node (node (lf 401425) (lf 991333) (lf 401425) (lf 401425)) (node (lf 1053944579064422562) (lf 15301640197) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 869299194305118384) (lf 15101305051)) (node (node (lf 84628054252196339615170568) (lf 3244301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12148170899) (lf 15033171985) (lf 12148170899) (lf 12148170899)) (lf 57729259986953) (lf 1013431976714698912)) (node (node (lf 14966579351) (lf 3473723) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 66528037642281))) (node (node (node (lf 1220741) (lf 140203907735787) (lf 1220741) (lf 1220741)) (node (lf 57727649128487) (lf 3252619) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148527) (lf 136355146301546) (lf 34638576148527) (lf 34638576148527)) (lf 66526426865689)) (node (node (lf 14161207443) (lf 1933532) (lf 14161207443) (lf 14161207443)) (node (lf 12684992677) (lf 10201653272) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 69825498701855)) (node (node (lf 50029859676187) (lf 3326231) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916265447589) (lf 102264782405656) (lf 103916265447589) (lf 103916265447589)) (lf 128107132035269) (lf 130307766132963)) (node (node (lf 8264866511433774596240) (lf 3342661) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136902151184553) (lf 131953878499386) (lf 136902151184553) (lf 136902151184553)) (lf 16040845519) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 9372026984762365821102) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402121) (lf 3506559) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866551) (lf 1794139)) (node (node (lf 810733704834072708) (lf 140203706269886) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040468655) (lf 14362402902) (lf 16040468655) (lf 16040468655)) (lf 1026930679425286276) (lf 140202833862815)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 105564391079976) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 12175328513094859710530) (lf 61029808136231)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 119860189937736) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 131407546245347))) (node (node (node (lf 918828892453732484) (lf 111225898279995991730552880) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 12214255621) (lf 58827831861283) (lf 58827831861283)) (lf 35738222010401) (lf 122610245001371)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 11274616849) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 70925010313297)) (node (node (lf 14832607389) (lf 3522861) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 12080283700) (lf 66524279136309) (lf 66524279136309)) (lf 7315497029) (lf 1908841)) (node (node (lf 6641602578041397330052) (lf 3490139) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738222026781) (lf 17046683732) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507910) (lf 13429720636300764741676)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (node (lf 12685058205) (lf 136354475212896) (lf 12685058205) (lf 12685058205)) (lf 48934106603545)) (node (node (lf 1450129) (lf 827445) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 15704342533) (lf 7315267629) (lf 7315267629)) (lf 869298094524989600) (lf 15101305037)) (node (node (lf 119307817394327) (lf 3162383) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550824099) (lf 15435874321) (lf 12550824099) (lf 12550824099)) (lf 99135754527527676485877768) (lf 15772459235)) (node (node (lf 53328528793625) (lf 3309885) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288719529) (lf 131953610063926) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 136904835916005))) (node (node (node (lf 188423) (lf 140203907735759) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582308) (lf 3449251) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216705567) (lf 139654620758136) (lf 69823216705567) (lf 69823216705567)) (lf 66526426767385)) (node (node (lf 1220629) (lf 15839494332) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 12080701492) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 69825364451407)) (node (node (lf 50029859659795) (lf 3473689) (lf 50029859659795) (lf 50029859659795)) (node (lf 846777897163571364) (lf 117657945423896) (lf 846777897163571364) (lf 846777897163571364)) (lf 128107668971721) (lf 130307497681061)) (node (node (lf 2886000675) (lf 3375433) (lf 2886000675) (lf 2886000675)) (node (lf 9150449853405433594024) (lf 12885590080) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 62128917192783) (lf 136904835670185))) (node (node (node (lf 368645) (lf 62129856946257) (lf 368645) (lf 368645)) (node (lf 101716705222793) (lf 1089543) (lf 101716705222793) (lf 101716705222793)) (lf 140200551833759) (lf 1558297154291458122)) (node (node (lf 30238247673875) (lf 70927023808577) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 15301640199) (lf 12819226791) (lf 12819226791)) (lf 43435608825923) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3227943) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 119858042454056) (lf 105015777091735) (lf 105015777091735)) (lf 129207314784459) (lf 13208364209916567142438)) (node (node (lf 55528357437477) (lf 3424597) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911276715) (lf 128656283091016) (lf 105015911276715) (lf 105015911276715)) (lf 14698602707) (lf 131407411962027))) (node (node (node (lf 1433745) (lf 132507192074449) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 12885426181) (lf 129204361732267) (lf 129204361732267)) (lf 35737953509409) (lf 999920078253801626)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030849705) (lf 12214255633) (lf 132503030849705) (lf 132503030849705)) (lf 127008023060679) (lf 70925010214945)) (node (node (lf 2080595991) (lf 3375413) (lf 2080595991) (lf 2080595991)) (node (lf 31339772715033) (lf 125356405981236) (lf 31339772715033) (lf 31339772715033)) (lf 13758980293) (lf 66528037642343)) (node (node (lf 8412526040113757855876) (lf 3408225) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 35738221977629) (lf 126458199326806) (lf 35738221977629) (lf 35738221977629)) (lf 1540282755446259734) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 3375473) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356244527) (lf 131956697071716) (lf 35738356244527) (lf 35738356244527)) (lf 66526426882121)) (node (node (lf 1812127763) (lf 13872528070709319761976) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 16643981317) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 119307280490633) (lf 3326223) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074917) (lf 16107315312) (lf 4094074917) (lf 4094074917)) (lf 128106595147973) (lf 15504007363)) (node (node (lf 53330676293661) (lf 3440961) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297241) (lf 109963645616186) (lf 136901614297241) (lf 136901614297241)) (lf 14027448519) (lf 132506789404841))) (node (node (node (lf 1237127) (lf 131407411994799) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 3187075) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200686117051) (lf 136903762043033)) (node (node (lf 29139004497941) (lf 1720445434923302974) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 12483354682) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 123710025195735)) (node (node (lf 10404368998033204142098) (lf 3195163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 126454038577176) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262138234951729288) (lf 130307497435301)) (node (node (lf 12013838499) (lf 3490121) (lf 12013838499) (lf 12013838499)) (node (lf 33539064422427) (lf 125357211287616) (lf 33539064422427) (lf 33539064422427)) (lf 62128917192777) (lf 9150634525732254580904))) (node (node (node (lf 1417361) (lf 62129722695729) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 1089553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751483038) (lf 1558297154224209946)) (node (node (lf 47832447000599) (lf 70926621089889) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 15704580202) (lf 1450033) (lf 1450033)) (lf 56630151028807) (lf 8265145767599913156766)) (node (node (lf 10537361557) (lf 3424553) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530070) (lf 128654135607336) (lf 855785096552530070) (lf 855785096552530070)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 125905424130211) (lf 3408215) (lf 125905424130211) (lf 125905424130211)) (node (lf 855787295844221098) (lf 14362001492) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698569875) (lf 1062978719843958954))) (node (node (node (lf 1695879) (lf 1085498367919587504) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 688133) (lf 102816082649251) (lf 102816082649251)) (lf 96718788228421268288241696) (lf 53332555817045)) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084346957107568115856) (lf 12886089792) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7896134315035445444742) (lf 106390194929471083827036192)) (node (node (lf 10805829787) (lf 3408183) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 136351522422836) (lf 35737953542169) (lf 35737953542169)) (lf 14832771277) (lf 66527500754985)) (node (node (lf 56627600613411) (lf 3514795) (lf 56627600613411) (lf 56627600613411)) (node (lf 12953559227) (lf 139652339056726) (lf 12953559227) (lf 12953559227)) (lf 122610110881943) (lf 16175177957))))) (node (node (node (node (node (lf 286725) (lf 15906676909) (lf 286725) (lf 286725)) (node (lf 56628540137507) (lf 3359079) (lf 56628540137507) (lf 56628540137507)) (node (lf 12685107357) (lf 131956025983066) (lf 12685107357) (lf 12685107357)) (lf 972895731106496662)) (node (node (lf 1187857) (lf 1859763) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 14630821978) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421857) (lf 53332555767837)) (node (node (lf 48932092846103) (lf 3227913) (lf 48932092846103) (lf 48932092846103)) (node (lf 12282405043) (lf 14362001425) (lf 12282405043) (lf 12282405043)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 12819095707) (lf 3359035) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023593) (lf 12214501430) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 66527500738601))) (node (node (node (lf 303109) (lf 69826438291535) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 3506545) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956087) (lf 136354877866086) (lf 69823350956087) (lf 69823350956087)) (lf 53332287332377)) (node (node (lf 14161191059) (lf 136904768684216) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 1105937) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101716973740181) (lf 92369177608216) (lf 101716973740181) (lf 101716973740181)) (lf 119310502125705) (lf 1876069)) (node (node (lf 106113677893785) (lf 3391811) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614280873) (lf 125356808634426) (lf 136901614280873) (lf 136901614280873)) (lf 16040714443) (lf 132506789388489))) (node (node (node (lf 79791760533807327459983364) (lf 9372026984762366017742) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289447) (lf 3408255) (lf 128104984289447) (lf 128104984289447)) (lf 140200686117023) (lf 1008925627905540248)) (node (node (lf 99516339626131) (lf 17114710238) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 688135) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 140202833862871)) (node (node (lf 120409073901723) (lf 3211553) (lf 120409073901723) (lf 120409073901723)) (node (lf 1396149973103861798) (lf 98967321215016) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 12013887651) (lf 3391821) (lf 12013887651) (lf 12013887651)) (node (lf 1414163272302936090) (lf 139650862661696) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353741) (lf 1630363545496281162))) (node (node (node (lf 1417373) (lf 111225898279995991999184944) (lf 1417373) (lf 1417373)) (node (lf 32438613270563) (lf 11275378728) (lf 32438613270563) (lf 32438613270563)) (lf 70922862583869) (lf 121510733439131)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416605737) (lf 17046683655) (lf 35737416605737) (lf 35737416605737)) (lf 98531217785703672605851654) (lf 70925010329693)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 102266661453876) (lf 35737953558581) (lf 35737953558581)) (lf 6241755211) (lf 1044962122311188646)) (node (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548349) (lf 15704342612) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 62129722712109)))) (node (node (node (node (lf 1335429) (lf 69826572574827) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3506535) (lf 100616656707747) (lf 100616656707747)) (node (lf 12953559213) (lf 126458870415456) (lf 12953559213) (lf 12953559213)) (lf 53332287348821)) (node (node (lf 663569) (lf 991317) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 15301910628) (lf 1417261) (lf 1417261)) (lf 869299194305118368) (lf 123709890977949)) (node (node (lf 84628054252200188107210760) (lf 3260685) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550856883) (lf 15033573472) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485877828) (lf 1013431976446263456)) (node (node (lf 14966841503) (lf 3506491) (lf 14966841503) (lf 14966841503)) (node (lf 101717107974313) (lf 125356540198966) (lf 101717107974313) (lf 101717107974313)) (lf 5302214727) (lf 62129453998121))) (node (node (node (lf 1351813) (lf 140203907735783) (lf 1351813) (lf 1351813)) (node (lf 31338833174537) (lf 3375481) (lf 31338833174537) (lf 31338833174537)) (node (lf 34638576148511) (lf 139653681234026) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769417)) (node (node (lf 12013756563) (lf 1933500) (lf 12013756563) (lf 12013756563)) (node (lf 15906218149) (lf 11274616839) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 52232909938767)) (node (node (lf 32437539397651) (lf 3375385) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916265447573) (lf 105563317338136) (lf 103916265447573) (lf 103916265447573)) (lf 128107668906181) (lf 128108474425541)) (node (node (lf 8265006124671624773776) (lf 3211591) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184537) (lf 136351925076026) (lf 136902151184537) (lf 136902151184537)) (lf 8781650092566125297862) (lf 128108474212521))) (node (node (node (lf 7379382255801213173892) (lf 9372026984762097385646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222821) (lf 3539327) (lf 101716705222821) (lf 101716705222821)) (lf 140200551866543) (lf 52233044189259)) (node (node (lf 810733705035423876) (lf 140203706269886) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11745452199) (lf 14630838362) (lf 11745452199) (lf 11745452199)) (lf 1026932878448541828) (lf 122610245099727)) (node (node (lf 981886983952629915) (lf 3195173) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091763) (lf 109962437656616) (lf 105015777091763) (lf 105015777091763)) (lf 113813212455107) (lf 1612349146718330950)) (node (node (lf 29139809902627) (lf 3244369) (lf 29139809902627) (lf 29139809902627)) (node (lf 105016045559963) (lf 123158724870216) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 131407546245323))) (node (node (node (lf 647215) (lf 111225898279994892218925104) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 12214902838) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738221944865) (lf 120410684874907)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 91880723694654925561987088) (lf 11275477032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 127007083520195) (lf 53332555735073)) (node (node (lf 1302559) (lf 3522863) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (lf 7315628109) (lf 62129454243941)) (node (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 33539064504365) (lf 119861129461846) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755513507862) (lf 13429734148748914294828)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 3457387) (lf 127005875314855) (lf 127005875314855)) (node (lf 7084401006900703232156) (lf 139653010145376) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348809)) (node (node (lf 1712273) (lf 696373) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 15704563818) (lf 4094009381) (lf 4094009381)) (lf 1597507) (lf 15101304989)) (node (node (lf 119307280507017) (lf 3211535) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 15436226662) (lf 12550824083) (lf 12550824083)) (lf 99135754527527676485861384) (lf 15369789635)) (node (node (lf 53330676293663) (lf 3350935) (lf 53330676293663) (lf 53330676293663)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (lf 7449862223) (lf 128108608659657))) (node (node (node (lf 319495) (lf 140203907735727) (lf 319495) (lf 319495)) (node (lf 89464347790445215167578120) (lf 3473785) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216672799) (lf 136904298930391)) (node (node (lf 29138736029715) (lf 2089087) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 12214255623) (lf 3288719399) (lf 3288719399)) (lf 46734143692867) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3490073) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163571348) (lf 119856968712216) (lf 846777897163571348) (lf 846777897163571348)) (lf 8560262142083443769540) (lf 130307766132933)) (node (node (lf 1306066984232058915) (lf 3408201) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 9150449853405433495704) (lf 117660629778496) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 53331750395977) (lf 9150666052579048063176))) (node (node (node (lf 630789) (lf 62129856946225) (lf 630789) (lf 630789)) (node (lf 128104984289417) (lf 1106053) (lf 128104984289417) (lf 128104984289417)) (lf 7084410014100092207262) (lf 12765570287955624935450)) (node (node (lf 47830433718291) (lf 70927023743073) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 15301927012) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3260711) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 123156577386536) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 128108608643271)) (node (node (lf 55528894308389) (lf 3473749) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015911276699) (lf 131954818023496) (lf 105015911276699) (lf 105015911276699)) (lf 14430134467) (lf 1071986469458690250))) (node (node (node (lf 1695889) (lf 132507057856721) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 12885991488) (lf 102815948431523) (lf 102815948431523)) (lf 70922862469153) (lf 990912328639266970)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766697) (lf 12215001142) (lf 106114751766697) (lf 106114751766697)) (lf 127007486173379) (lf 106390194929471084095537232)) (node (node (lf 4228112407) (lf 3391797) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 126455917625396) (lf 66524279136297) (lf 66524279136297)) (lf 14832738507) (lf 62129454243913)) (node (node (lf 1368103) (lf 3440993) (lf 1368103) (lf 1368103)) (node (lf 11658630518499585654812) (lf 128657222615126) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 122610110882003) (lf 130307900350637)))) (node (node (node (node (lf 873787397950718084) (lf 69826438324327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244511) (lf 136354743648356) (lf 35738356244511) (lf 35738356244511)) (lf 48934106505241)) (node (node (lf 1234000593027235859) (lf 136904835801273) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11879686315) (lf 16644087928) (lf 11879686315) (lf 11879686315)) (lf 1450199766641705027) (lf 53332690034767)) (node (node (lf 6789122479188201341064) (lf 3358995) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557072917) (lf 16643981329) (lf 3557072917) (lf 3557072917)) (lf 110514274869385) (lf 15504007331)) (node (node (lf 53330676293657) (lf 3473729) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703145) (lf 12482936890) (lf 106115288703145) (lf 106115288703145)) (lf 14966989007) (lf 136904835915977))) (node (node (node (lf 1368199) (lf 140203773485263) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 3219847) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 46731190542357) (lf 14093889002892771967038) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 12885426183) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 123710025195727)) (node (node (lf 120407194837147) (lf 3244315) (lf 120407194837147) (lf 120407194837147)) (node (lf 1499191) (lf 128653061865496) (lf 1499191) (lf 1499191)) (lf 8560262142083443769480) (lf 1062977070778040516)) (node (node (lf 15235063971) (lf 3539273) (lf 15235063971) (lf 15235063971)) (node (lf 34638576050203) (lf 126456722931776) (lf 34638576050203) (lf 34638576050203)) (lf 101553901283135817486237712) (lf 9150666052579047833768))) (node (node (node (lf 1679505) (lf 70926084186193) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 1187973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588483047582) (lf 122610379350227)) (node (node (lf 47832446984211) (lf 70926621089857) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688749) (lf 16107044871) (lf 62125695688749) (lf 62125695688749)) (lf 56630687899719) (lf 9371954918371161129118)) (node (node (lf 12684861595) (lf 3457321) (lf 12684861595) (lf 12684861595)) (node (lf 828762948696850582) (lf 131952670539816) (lf 828762948696850582) (lf 828762948696850582)) (lf 1053955576194228418) (lf 131407143526599)) (node (node (lf 99517413499043) (lf 3424599) (lf 99517413499043) (lf 99517413499043)) (node (lf 855787295844221082) (lf 14630469716) (lf 855787295844221082) (lf 855787295844221082)) (lf 981902380672499858) (lf 1071985919098699946))) (node (node (node (lf 1433759) (lf 1085498367919390896) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 1089620) (lf 129204361715875) (lf 129204361715875)) (lf 96718788228421268019740704) (lf 53332555817037)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 13422362641) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486430125394151096454) (lf 106390194929469984315408416)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 139650057355316) (lf 66524816023605) (lf 66524816023605)) (lf 15906513101) (lf 57731273269289)) (node (node (lf 30239724216359) (lf 3539297) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399665325) (lf 123159932829786) (lf 103916399665325) (lf 103916399665325)) (lf 119311441649815) (lf 132507057823917))))) (node (node (node (node (node (lf 548869) (lf 8855504637150434525356) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 3408231) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 999917878962077846)) (node (node (lf 139273) (lf 1728691) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 15033171973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171377) (lf 12839366271999003951132)) (node (node (lf 84628054144109948558278664) (lf 3178765) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12550840499) (lf 14362484822) (lf 12550840499) (lf 12550840499)) (lf 48933166964805) (lf 1013431976714764496)) (node (node (lf 14966579355) (lf 3391803) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 57731139051561))) (node (node (node (lf 565253) (lf 69826438291503) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 3539313) (lf 1384489) (lf 1384489)) (node (lf 69823350956079) (lf 139653412798566) (lf 69823350956079) (lf 69823350956079)) (lf 66526426865737)) (node (node (lf 10403111059) (lf 136904768684216) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 1187975) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 103915996995749) (lf 98966247473176) (lf 103915996995749) (lf 103915996995749)) (lf 128106595147913) (lf 59930162274341)) (node (node (lf 123708011454617) (lf 3178821) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614280857) (lf 126456320278586) (lf 136901614280857) (lf 136901614280857)) (lf 14966972615) (lf 132506789388457))) (node (node (node (lf 79791760605864921497911300) (lf 9372026984762366017710) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335497) (lf 3441023) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309487) (lf 1117015867454570648)) (node (node (lf 99516339658901) (lf 17114710206) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 1106004) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 123710025162911)) (node (node (lf 120409073868947) (lf 3277089) (lf 120409073868947) (lf 120409073868947)) (node (lf 1396149973103861782) (lf 100066832859176) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 58829979607107) (lf 1892455)) (node (node (lf 15235113123) (lf 3457359) (lf 15235113123) (lf 15235113123)) (node (lf 1414164371814563866) (lf 13422461000) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353737) (lf 1630363545496281130))) (node (node (node (lf 1679517) (lf 111225344864161882050265136) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 12080021509) (lf 58827831877675) (lf 58827831877675)) (lf 35738356162593) (lf 121510733373595)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 17046757502) (lf 62125695672361) (lf 62125695672361)) (lf 98531217821735768159698950) (lf 53332689952801)) (node (node (lf 12684861589) (lf 3391789) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738222026805) (lf 16107044948) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 59930565189677)))) (node (node (node (node (lf 1597573) (lf 62129856929871) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 3539303) (lf 127004935774371) (lf 127004935774371)) (node (lf 12953559197) (lf 128657893703776) (lf 12953559197) (lf 12953559197)) (lf 48934106603593)) (node (node (lf 1187977) (lf 991285) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 15435874309) (lf 7315234859) (lf 7315234859)) (lf 869299194305052832) (lf 14832853197)) (node (node (lf 84628054252200188107194376) (lf 3293453) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388643) (lf 15301640209) (lf 12282388643) (lf 12282388643)) (lf 99135164195684672269221896) (lf 1013430876934635680)) (node (node (lf 1318945) (lf 3522875) (lf 1318945) (lf 1318945)) (node (lf 101717107974297) (lf 126456051843126) (lf 101717107974297) (lf 101717107974297)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 1613957) (lf 132507192058063) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 3408249) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216705591) (lf 136355548954736) (lf 69823216705591) (lf 69823216705591)) (lf 53332287234073)) (node (node (lf 14161240211) (lf 1802428) (lf 14161240211) (lf 14161240211)) (node (lf 15906349229) (lf 11275395112) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 69825364451415)) (node (node (lf 50029725442067) (lf 3408153) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716973625493) (lf 109961363914776) (lf 101716973625493) (lf 101716973625493)) (lf 119310502109321) (lf 128108474425509)) (node (node (lf 8265006124671490523280) (lf 3227975) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136901614182553) (lf 139650460008506) (lf 136901614182553) (lf 136901614182553)) (lf 1712209) (lf 136905372803273))) (node (node (node (lf 7379454313395251101828) (lf 1974385) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 57349) (lf 128104984289445) (lf 128104984289445)) (lf 140200551866527) (lf 52233044189211)) (node (node (lf 1237015) (lf 70927023808625) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 15033171975) (lf 12819226795) (lf 12819226795)) (lf 1026932878649892996) (lf 140202699612375)) (node (node (lf 1286173) (lf 3162407) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 11274977320) (lf 101717107957927) (lf 101717107957927)) (lf 120410416455883) (lf 1612349146718330918)) (node (node (lf 55528088969251) (lf 3375445) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399648923) (lf 125357748158536) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609906933904) (lf 130307900137643))) (node (node (node (lf 9961593105864873607174) (lf 132507192107241) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 12482723845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 70922862567473) (lf 999920078253867210)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 12080021521) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 118211393167559) (lf 70925010313249)) (node (node (lf 2214846487) (lf 3178801) (lf 2214846487) (lf 2214846487)) (node (lf 35737953558553) (lf 119858847760436) (lf 35737953558553) (lf 35737953558553)) (lf 100344827939109294114947140) (lf 57731273498697)) (node (node (lf 8412526037914533249156) (lf 3318163) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504349) (lf 123159664394326) (lf 33539064504349) (lf 33539064504349)) (lf 1540279456911376406) (lf 16175177963)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3342701) (lf 100617059360931) (lf 100617059360931)) (node (lf 1564735) (lf 126459138850916) (lf 1564735) (lf 1564735)) (lf 66526963769431)) (node (node (lf 1204243) (lf 1675405038791065652) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 16107044869) (lf 7315234853) (lf 7315234853)) (lf 4765294659) (lf 1008927827197264028)) (node (node (lf 119309428007063) (lf 3244303) (lf 119309428007063) (lf 119309428007063)) (node (lf 6863008549520194945170) (lf 15704662122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114912455614661) (lf 15369789603)) (node (node (lf 35736342732825) (lf 3375425) (lf 35736342732825) (lf 35736342732825)) (node (lf 101717107875993) (lf 139650191573046) (lf 101717107875993) (lf 101717107875993)) (lf 100949364644900102929465414) (lf 128108608659625))) (node (node (node (lf 581639) (lf 140203773485287) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 3506553) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405495) (lf 136903762043081)) (node (node (lf 46730922074131) (lf 1720445434923434078) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 12214919222) (lf 4228259887) (lf 4228259887)) (lf 55530236715075) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 3522841) (lf 50031738707987) (lf 50031738707987)) (node (lf 828761849185206420) (lf 123155503644696) (lf 828761849185206420) (lf 828761849185206420)) (lf 7969930299079227113608) (lf 130307766132901)) (node (node (lf 11208532131) (lf 3424585) (lf 11208532131) (lf 11208532131)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 62129856913457) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 139269) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9371810785588751548590) (lf 1558297154291458074)) (node (node (lf 30238650343447) (lf 70927023743041) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 15435874311) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3375401) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841239) (lf 125355600674856) (lf 105015642841239) (lf 105015642841239)) (lf 129207314800843) (lf 128108608643239)) (node (node (lf 88255274414894044026257412) (lf 3490133) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 14430134419) (lf 1071986469458690218))) (node (node (node (lf 1302663) (lf 132507057856689) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 13422362629) (lf 129204227498147) (lf 129204227498147)) (lf 96716463925156082222497824) (lf 999919527894007962)) (node (node (lf 7895918115861830975622) (lf 3449251) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 12483436602) (lf 132504104607917) (lf 132504104607917)) (lf 127008023044291) (lf 106389051217826615441096736)) (node (node (lf 6375596055) (lf 3424565) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 128654940913716) (lf 66524279136281) (lf 66524279136281)) (lf 15906480331) (lf 62129454243881)) (node (node (lf 25841275035683) (lf 3473761) (lf 25841275035683) (lf 25841275035683)) (node (lf 11658630518499183001628) (lf 131955757547606) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 119311441748119) (lf 15906726093)))) (node (node (node (node (lf 1089541) (lf 61030076833871) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 3441009) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956091) (lf 139653278580836) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882073)) (node (node (lf 10134659219) (lf 16712007896) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 17046683653) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 7969714099905612644488) (lf 3522835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11363464596172608667668) (lf 16644186232) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 119311039013063) (lf 15772442819)) (node (node (lf 87045020344130017658339344) (lf 3506497) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288703129) (lf 117660227125306) (lf 106115288703129) (lf 106115288703129)) (lf 16040730831) (lf 136904835915945))) (node (node (node (lf 1630343) (lf 140203773485231) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 3416479) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 136904298930329)) (node (node (lf 46732801155093) (lf 14093889002892771967038) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 12886007872) (lf 7449468967) (lf 7449468967)) (lf 97926681079912863791333380) (lf 140202833862875)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638441930775) (lf 131951596797976) (lf 34638441930775) (lf 34638441930775)) (lf 8560262142083443753096) (lf 1062977070778040484)) (node (node (lf 11476983971) (lf 3162443) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455803985946) (lf 128655746220096) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553901350691461298487312) (lf 1925227))) (node (node (node (lf 1286277) (lf 62129722499121) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 10200743941) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371806279240076607646) (lf 122610379350219)) (node (node (lf 47832447049751) (lf 70926620958785) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 16107233392) (lf 35737416622121) (lf 35737416622121)) (lf 56630151012419) (lf 9371954918370892693662)) (node (node (lf 14832345243) (lf 3506473) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 136350717116456) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053962173398221003) (lf 131407143297191)) (node (node (lf 125905692565667) (lf 3473751) (lf 125905692565667) (lf 125905692565667)) (node (lf 855787295844155546) (lf 15033172052) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995510293) (lf 1941613))) (node (node (node (lf 1695903) (lf 1085498367650955440) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 14362001413) (lf 129205167055019) (lf 129205167055019)) (lf 96718788228420168508112928) (lf 53332555816989)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 13422960712) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8486466157489772093574) (lf 123710025212121)) (node (node (lf 12819112095) (lf 3473719) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (lf 14832738501) (lf 66528037642341)) (node (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 125358956118106) (lf 103916399665309) (lf 103916399665309)) (lf 122609976533143) (lf 16175177933))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1957999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88858040197222780681601030) (lf 3424615) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557138589) (lf 139652607492186) (lf 106115557138589) (lf 106115557138589)) (lf 999917328870719638)) (node (node (lf 270353) (lf 15168323762) (lf 270353) (lf 270353)) (node (lf 1053944578930204834) (lf 15033475168) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 84628054252200188107210772) (lf 3195149) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12148170915) (lf 14630920282) (lf 12148170915) (lf 12148170915)) (lf 40136939708425) (lf 1013431976714764448)) (node (node (lf 12819095703) (lf 3440955) (lf 12819095703) (lf 12819095703)) (node (lf 66524279021593) (lf 119858981978166) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 66528037642313))) (node (node (node (lf 1122437) (lf 132507192090855) (lf 1122437) (lf 1122437)) (node (lf 26940786663433) (lf 3277173) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956063) (lf 131957099724906) (lf 69823350956063) (lf 69823350956063)) (lf 48933972287513)) (node (node (lf 12013723795) (lf 15906611389) (lf 12013723795) (lf 12013723795)) (node (lf 15906250925) (lf 10200743943) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 69825498701903)) (node (node (lf 32437673631771) (lf 3277079) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996995733) (lf 100065759117336) (lf 103915996995733) (lf 103915996995733)) (lf 119311039013061) (lf 13134568226422339960868)) (node (node (lf 7084274890716363292816) (lf 3260741) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115288604825) (lf 128655343566906) (lf 106115288604825) (lf 106115288604825)) (lf 16040714439) (lf 136904835899593))) (node (node (node (lf 110512261243017) (lf 8855513644349823500462) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160359) (lf 3473791) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309471) (lf 1117015867454455960)) (node (node (lf 702645114753925252) (lf 17114579134) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819243183) (lf 14362001415) (lf 12819243183) (lf 12819243183)) (lf 918844288368394372) (lf 140202833862863)) (node (node (lf 837756402579759250) (lf 3391779) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1396146674501730326) (lf 102265856147496) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 12175256455500821782594) (lf 61029942616103)) (node (node (lf 8338730055520019054755) (lf 3490127) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105016045559987) (lf 117661166649416) (lf 105016045559987) (lf 105016045559987)) (lf 8265082710607389065360) (lf 1630363545428901930))) (node (node (node (lf 1679533) (lf 111225898279995991998988336) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 12080685108) (lf 58827831894059) (lf 58827831894059)) (lf 70922862583841) (lf 122610245066907)) (node (node (lf 100615985504407) (lf 3219847) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446957) (lf 10201735192) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 70925010329633)) (node (node (lf 14832345237) (lf 3457325) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 109963242962996) (lf 31339772813337) (lf 31339772813337)) (lf 7315529805) (lf 1071983720075411622)) (node (node (lf 125906229502117) (lf 3440987) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738222026797) (lf 16643981396) (lf 35738222026797) (lf 35738222026797)) (lf 52232641372183) (lf 62129722662957)))) (node (node (node (node (lf 1204359) (lf 62129856929839) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 3359083) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685058221) (lf 131956428636256) (lf 12685058221) (lf 12685058221)) (lf 66526426882133)) (node (node (lf 1319057) (lf 827477) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 15436128358) (lf 3288703013) (lf 3288703013)) (lf 869299194036617376) (lf 14832853149)) (node (node (lf 119307280507029) (lf 3326221) (lf 119307280507029) (lf 119307280507029)) (node (lf 12282388627) (lf 15302008932) (lf 12282388627) (lf 12282388627)) (lf 99135754527523827993837576) (lf 15504023779)) (node (node (lf 35736342749209) (lf 3178813) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297269) (lf 128655075131446) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 132506789404901))) (node (node (node (lf 73735) (lf 132507192058031) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 3424633) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705583) (lf 139654083887216) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769369)) (node (node (lf 7748434236364146507923) (lf 15839494332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486564) (lf 12080021511) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 52232909938719)) (node (node (lf 50031738724379) (lf 3424537) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996881045) (lf 10201235480) (lf 103915996881045) (lf 103915996881045)) (lf 128106595131529) (lf 130307497681093)) (node (node (lf 1335331) (lf 3342663) (lf 1335331) (lf 1335331)) (node (lf 7084382990303170461848) (lf 109964048269376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 53331750412361) (lf 136905372803241))) (node (node (node (lf 237573) (lf 70926084202605) (lf 237573) (lf 237573)) (node (lf 128104447385737) (lf 1105925) (lf 128104447385737) (lf 128104447385737)) (lf 140200551833775) (lf 51133398212635)) (node (node (lf 17044108140563) (lf 70927023808609) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452267) (lf 15033491552) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3211559) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091751) (lf 117659019165736) (lf 105015777091751) (lf 105015777091751)) (lf 120410282221763) (lf 1612345848116068390)) (node (node (lf 29140078370853) (lf 3391829) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399583387) (lf 126457259802696) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609772716176) (lf 131407411962059))) (node (node (node (lf 1302673) (lf 132507192107217) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 12483338298) (lf 102816082665643) (lf 102816082665643)) (lf 70922862567457) (lf 999920078253867162)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 12080783412) (lf 106114751783081) (lf 106114751783081)) (lf 127007486189767) (lf 53332287299617)) (node (node (lf 4228128799) (lf 3211569) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023607) (lf 123157382692916) (lf 66524816023607) (lf 66524816023607)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 8412526040113556504708) (lf 3375457) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221977645) (lf 125358687682646) (lf 35738221977645) (lf 35738221977645)) (lf 12617996333166656798742) (lf 15906726117)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244535) (lf 128658162139236) (lf 35738356244535) (lf 35738356244535)) (lf 53332287348761)) (node (node (lf 1543675923) (lf 2039929) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 16107217008) (lf 7315365933) (lf 7315365933)) (lf 5033730115) (lf 1826911)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 16107044881) (lf 1482805) (lf 1482805)) (lf 119310502125765) (lf 15772475619)) (node (node (lf 53328528777241) (lf 3408193) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297257) (lf 105565599039546) (lf 136901614297257) (lf 136901614297257)) (lf 14027448523) (lf 136905372803303))) (node (node (node (lf 1122439) (lf 131407411994831) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 3539321) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691405487) (lf 119311441666201)) (node (node (lf 46731190509587) (lf 1720445434923434046) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449485359) (lf 12482723847) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 3162395) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846776247694688404) (lf 125354526933016) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560226109437932765320) (lf 128108474179749)) (node (node (lf 11476967587) (lf 3457353) (lf 11476967587) (lf 11476967587)) (node (lf 34638710399003) (lf 123158187999296) (lf 34638710399003) (lf 34638710399003)) (lf 62128917192781) (lf 8855486620552901755048))) (node (node (node (lf 1286289) (lf 62129856716849) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 1187845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9371810785588751548574) (lf 1558296054712582170)) (node (node (lf 47830836387863) (lf 70927023611969) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 15436144742) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 10805813403) (lf 3408169) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530086) (lf 126455112319016) (lf 855785096552530086) (lf 855785096552530086)) (lf 129207314768067) (lf 131407277777095)) (node (node (lf 99517145063587) (lf 3359063) (lf 99517145063587) (lf 99517145063587)) (node (lf 102816351084699) (lf 139651399532616) (lf 102816351084699) (lf 102816351084699)) (lf 14698569923) (lf 1071986469458493610))) (node (node (node (lf 1433735) (lf 1085498367919587536) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 13422862408) (lf 129205167038635) (lf 129205167038635)) (lf 96718788228421268288241712) (lf 1810525)) (node (node (lf 7896026205551489900678) (lf 3482023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132504104607913) (lf 12885426193) (lf 132504104607913) (lf 132504104607913)) (lf 127008023109831) (lf 106390194929471084095537184)) (node (node (lf 86441664369572614550798358) (lf 3359031) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953542185) (lf 131953475846196) (lf 35737953542185) (lf 35737953542185)) (lf 14027432133) (lf 66527500755017)) (node (node (lf 30239321546787) (lf 3490145) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187765) (lf 136353804124246) (lf 106115557187765) (lf 106115557187765)) (lf 122610110881991) (lf 15906726061)))) (node (node (node (node (lf 73733) (lf 61030076833839) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 3457393) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356211759) (lf 128658296356966) (lf 35738356211759) (lf 35738356211759)) (lf 53332287332425)) (node (node (lf 10403094675) (lf 16712007864) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 17046741118) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 7969822186296669536392) (lf 3178773) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447603) (lf 17046683665) (lf 103916265447603) (lf 103916265447603)) (lf 128107132035271) (lf 15772442787)) (node (node (lf 87046201075363972919820304) (lf 3522881) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 136902151184565) (lf 119859250413626) (lf 136902151184565) (lf 136902151184565)) (lf 13893198023) (lf 128108608430249))) (node (node (node (lf 40134926082057) (lf 140203773452495) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 3359103) (lf 92919941079177) (lf 92919941079177)) (lf 140200686117047) (lf 136903761928345)) (node (node (lf 83417800140907063963435012) (lf 1720444884026638398) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 13422362631) (lf 7449600047) (lf 7449600047)) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 120409073885339) (lf 3408159) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772698647) (lf 136349643374616) (lf 31339772698647) (lf 31339772698647)) (lf 1663051) (lf 1044961022799544484)) (node (node (lf 12013854883) (lf 3195211) (lf 12013854883) (lf 12013854883)) (node (lf 1414164371881812010) (lf 131954281152576) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085556937) (lf 61030211084363))) (node (node (node (lf 1417349) (lf 62129454063665) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 10201636888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1581121) (lf 122610379350171)) (node (node (lf 84023517438318590189256710) (lf 70926084087873) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695688745) (lf 16643981319) (lf 62125695688745) (lf 62125695688745)) (lf 56630687883331) (lf 9371950412022486253726)) (node (node (lf 10805813397) (lf 3522857) (lf 10805813397) (lf 10805813397)) (node (lf 855784546461073558) (lf 139649252048936) (lf 855784546461073558) (lf 855784546461073558)) (lf 1679437) (lf 1071984270166999238)) (node (node (lf 125906229436579) (lf 3490135) (lf 125906229436579) (lf 125906229436579)) (node (lf 846779546229620890) (lf 15301640276) (lf 846779546229620890) (lf 846779546229620890)) (lf 6241820693) (lf 62129722712165))) (node (node (node (lf 1695919) (lf 1085497268139327664) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 14362386518) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 51133398294557)) (node (node (lf 31338296188951) (lf 3178761) (lf 31338296188951) (lf 31338296188951)) (node (lf 8855301943827497287824) (lf 688145) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8486466157489704943750) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3506487) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 105565330604086) (lf 66524279119913) (lf 66524279119913)) (lf 15906480325) (lf 62129454227529)) (node (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685107381) (lf 126458467762266) (lf 12685107381) (lf 12685107381)) (lf 999917878962176198) (lf 16175177901))))))
set_option maxRecDepth 524288 in
private def p1095567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36466a48ed949e00742dec30f061a006a235ca2912a1082610481f302e2033453e846b153216f46648a688dcf0e4c44f45bd83e611ac54c8769020206340668a57149e014c52a8025003e29341a081ff03f62a344b18a750f0a1e2c5448a950e1e1d8c3b084cf09ee201c415882f153a02043738a3f11fa26c42868cdf00da244447189c90b7a066c538846f8f06227a235c77919ba2a32104c209044a07cc08080ff031a05c4066804f14aa008c010801f0002293447680d914d2330454c8cbf14ca11ac11c895512ae23f44798a3f12e6253453681370616254c49c835b06be16144738393082a11244898a71153a01b415e831d08de22da4a6ccbf14ca295c0118021063a0f8c1f2889114e22a241c98cb1113e01fc24887a11156200c17d446b83e629a44ae82b3009e29540008a4d08d601b448988e7127204dc4a689ad196927ae47e898288d716144a9846b14d9254e18589eb06bd11ae2c28cb114e211ac2328cb51482254a658ca57149e0e4c1ae843d087602024f5ca57149e111c2228080935b23f44c183be91db07cc06688ed19a925861c988a092bb1054232835d072629c24a6c2d9031a25324a9c2d9031a260c1df894d87c611ac53883930921249e287826b12b923b653e820903e6040407f8171019a0d040ff81fb151a335c6608a9912c629d416c8a7d151a06340278a55004a007c0028001149a249c0368913122a239c4758939135a04dc272850f136223f44c188ed077d249e16c818d0046008465889b1136623f4479898312e6249c1df831d14da299465e8a7107ee0e7c248492785b20634476c3e308d629c42488783873e331a342c79111390eee287826b91f226e2114c7ef115508260f980cd057208a410481ff14d209ac3bc8cca84d729a40b8826b077203fc06680230042007c11c895711e625cc18e8a65197e330a136c4e10bd2164c3a54209845205c415c826b07720eec0f9810101fe0334028804f14aa008c0108003000229345468ce714d208244a6894f12a2254c47188e711d623b44f5893912c22454493813904da01b407085430d561a143b48783153232fc532831d12e223f44eb8cce8f071da43c48783152a2a2438787610ec6201c41584cf153a17a4674c8bf0ddb276c5188a448d0b014c02780230042007c11c895512ae256c47e88f311ee278c4b98a330ca20c745328cbf15322264376888b0d09339e54681f3020203fc0c680cd14ae293c0298a55004a008c010801f149a036453e8cd70ed2337454c896314ea1e143c58a89152a1c3c3b08763100e20ac41784cf153a1b9c4168081147e23f44b889b1063a14345328cdf00da244447189c90b7a066c672ca7119c70e7c44f46e7916e22fc3738ce1913a18cc5424cdf8b5a16bc54286330d8a1c2a66ec7690f061e345448a750e1e336e278876299af29f45468a55004a008c00f8005149a08e44ae88f91372335c53a8cb10a1e01b4272891519b328a44d64cd792c6330a114c1f3019a08a466aca691982332a669ca7509b6143a668c6ab09c217a265ac2d9031a008c010897114560c745328cbf153222642398a71071232d2667c5e9099e1d8c3878ccd91222a22665ca99199332fc663ccb914c93316267874a9973224c53c422982e20ae411481f3020203fc06680d903fe32e4661ca991983222c53c4cb994fa2a3416c826b0772063452a80250046008400f8005149a258c53a8cc100da245447589ad09ca32e42874cc185b206340118021196232e64d988f312e60c7465c8a649963009400f8cb0997332f465c4cbf86060e3c1ad4cbd83360ba45428a950c6632ee3cb889c997329c465bc39f196b10242484cb3881222aa658c50f0b12144a4b1c4f10f3618d43b188810c0509ae028804f0006000409b826b127a285c4b14caf9482280a656c57d00d132ae31e88a0991f15cc64747fb8e7e1cf42bf87fb00d132a639f873d0afe131a64fc5a7193d329e42085a7010132963ef87c4994708343ce8762994329045074c9f85aa020264ec71b0035326e13c83e0993320246054c978e9a32561188c93940632465208954991f15d44544c8d910a0f343374c8b84de0f72644c44d08960202643c715110d321641888c29907037406d8c7a99030d0c3a68c7f92fa31f65108a0898f7080c1028c4d989a001a63cc1450cdd31de06c834498eb07fc1a14c738e821cec3d481e898e317642eb801a98df1a340344c6d88063152635c3110626006a634c7d50fb60ab42ba806898cf20f441d808098cb244c631c055120f239c4834c6190121d32470c8e1000d317e38e85570fb1317638e871f0035316e003805511c228e44824c599456315e520897698ab1fdc3fa806898a7220c6224c51885a22da627c4f10bfd139e2738553095d313603688e51476244a625c91300d93126251849f0fa5311e2e985d5003531161098762988331044458bb0988331045c8836f1132310e4458c3c988331041b7888b1705310644c877111162f8261dcb730ee22dda61cc369187230ec0f28b7f187f0e0c5a24c3d97c21dc45f24c3b98720dcc1b781e51691186630c8bed0c562f1a30cc6150c322f2a61cc36106620da61b48b7f06f62d821b4c36906de2d9261bcc3718722f6430a8bdc987318843078bec986f2f9c5fb860b182130d6444888b17bd30ce0a3800900d1) (ReplayFast.packedGroup 6 0x2a7453c86231a41340e6818d3f91f22a62681c60906da29e43138a751a06235454a8d3d8f5a2272681cd3b117222dc34b860509e2227454687ad1a0534ee52288f512f60d0a69cc4f10c0934de4bb8d3594822652699ca7d10aa29a40668d3191f234bc54c4a9195222272697c609113a2a44696ca750c4e29e2548c1f312c62a42695c8f5145d34a651c89369a4f28bc5188998941f1e5c3d78a0f15192a4654687b1141f07fc53049418f62333a47cc62914f12156534836d0006008400f810d125623f44bb8a0f082a0d0c20a88548b2722e42c988b690ab24cc47c8a35125e23d44cc892d11e6273c49588fd147e0494012802115222a7442a8a99128218cc5428a7911ae34962f18479199719dc1f188ac952324b447989cf004a00846608a99128218cc5428a790bc619dc33c8a810ba21b343374a0f925e23d44f98999125a23cc4b9892b11fa283c4bb8ccb15222a74691c42306852a460928a57149e008c0108a91118a231c20b86d70daa29b404082cf07ba0f8c1ff831d14c9332e0b88341199534865428d1f8d86231a68ec30507b5332e49988f9146a24bc47a89f3133224ac47e8a3f141e013c52a8001149a2a4454e8855153225043198a8511ae11ec45c88b70566164c633c69d122701b409c8913147624e24a0c93111ee256c450889d128229841d18cca92831da4011801f03fe08e454682e90f2e2a5242ac8d108f622dc44c82d9100e1da442a888912822a52548ca57149e231446388070d2e1b0c36b86d50d9a2a14633808115022a444198a9511be11ec37c86f710ba193c3e14d1b86160fe41ed4d198f5e2a5268bc393113e295c00e8409060632fc1988491036a090415182fb0f4207aa68ac5570ce5344e2048389091534461ff83da99db0c2c1ac40038006036453480fb019a33b46608a99198e343e527801d060632fc1c782d1113e29e44478a890f221ea410f8015036a343619883350822031a682c23514c134062878a6109b6084c5464cfb946631f43a64ced8006036453480cd19822a64675ccc719cb0c0c1c7835899c323dc4ad41018d96155433a4003831a000c20a8cc1153204045388cc7073e10242454cb1900601a20cfc79d19bd040653e818d019a295c527819b150a03fc54e8ce50a3d03fe0b8804f0002293420e8423026e038449c8a3b1245000e53e800301fe05c4066804f000229346608a9902022a340cf834314d2038449188e7127204dc6588a71198e295c527801d197e314c10d8219087a311c04084f70c0e16a453c888f151232f638787910ebd32c61da818d14ae117c0cd8a8519ca33b4663419f92ee23f44aa819e928321e43fc8a88833f067c5308cbd198d067e3ce8ce08203330454c8a7d0006040407f817101f603340278001149a1d144288a6901c22484491892511c6239c47589411272245409b8139033e32c4542819b14e2342c6634cb18c6620966838cc6833f0ed453e874504862a7452b8a4f009e29541cb8ceb14e2067c34e88250b0a32c41078081087a314c663482594aa29340368825117e291447a8a070e9a1da444f4ceb872e117c0cd8a850c6634044518ccb94ca1ea466648518046007c1a1897711fa25544288a6119fe08d2428c34312fa23dc504897711fa27f44d880250046007c67d874d199629c41d4889f0f621ea43d78a7515122a5428988510e4d332e0cd8ccb150a1ea46758a888487090c6824209872610fc1ac835d110a086c1044ced8c66293c00e8303197e0e3c1ac821b043233b2685c393149e00741818cbf18a60b44684c21f002a06d41988335080e031a683c38f114132466488a3e9a0b0634527851f150a066c5388393087e0d641ae848f061a0b1410f451f8c661b0c38586010c0a174c2cc889d0a3e13ea681c811152934063198397149e00741818cbf06b2083c1058ced88b2311c362860084870e5c0c68a4f19da2a140cd8a71087e0d742478243113d339631986c30e161814383859909e215e444e87970b9132f6011801f045e08d465e876919c933fe3b4877b14ea33f631a889c99db18cc361870b0c0218142cc85d3113a1ec427d4cd18d3a22e2629c30307120d624c1c23512aa254647e89770685253e17b84908413295c52782090daa1b5c040420994ae293c30384f70eba020422188c8800703340b880ff0202082467680d900061da45348a6119822a64476c397113d000e53485e514c207cc0c680fb0046008467e8a99072e32fc1ad835d14ca0c2c20a8a6d129e0c744b988f3136623b40018a8c91db23b4012801f0f3a314c26784eb0a1e29d24a7ca57003a0f8c1f28a711142227c45588ad09221ec42c082f300d21a4c3214003809e2954011802100060004526831d12e223f44c189d7077e0ae4103894f12a2239c4758939122a04e4668806c99fb29a453081f3111a33bc5324cfb8ed2338267cc6cd118d33de36b8833010133d63fc887e99e7102c0344cf191a622e2677c30307160d6a676ca7d041229846608a9919c233763d48cdc93ab23e44ea4ceb8c6622445328ce787462282670cccb14e2337e1d4889e99bb2a244478a7899af28f44e74cd5935a26c2667c3a31145332e0cd8ce0999318cc44e4cb583ca095a4e4c8cd1022226445b8a2b135b290451f495d945e28c450e49538d9a181a4a6ca33113108260f980cd0412)) (q (ReplayFast.packedGroup 6 0x26dc2f186790dd22a0428685d10d9a3352000c78314fa040c06680250042007c53c8851082a000454e8d03150a066c08683bb925a23cc4e785e30cf233e45404001819a040c53e885102e6105452a8001149a109420e842314da29a4070830b06b2341c1cb835f124a299453081f311d6217448a88fd00da28fc1dd8759151a3374233846310411d66185835f149e007410c8c470c061d6444e4d0394ae293c3618605113a231c4618c9f0eae05f428f4855911e2a22428ca7911422274449888f14ca2a241c783a30f2229a45308a8d03fe214442a4d01804a008400f819b021a24b449788f311ea273c4cc8d2499ff127427d4cdd904622d266ac4cf0c0d24e61c788a2820724e40814c93828a0f82081c1031a7d25c620488ac92b328dc11a892391f6257a081c60902061e0e3c18a708207040c4918a68924f28c44ac49238c12248c69643bb8d2e1ac41dd860090bb008c010801f12aa25c41178461063908ce0c582d108b1040e53e8103082a108c69041038c1203340818a9d1a5e340c5468a790c46189c5428a75113a1b0c3d687b10c0a2a5453084cf0465040e304889d0206235454a87ad1a59040e08180cd1a5e18246a08d2c8467008c00f8cff05d208cc649874e8777174454040038006330a027c409066100163fe8d328007000c002893901b229a4066804f082a339453283bb14e20e4c666835d14da0edc44f882106fa217453088fd140634121ddc415024a0de441083e3076e29b418583da809f001406c8a69000624e40668cdd06c2013c54e83bb14e210fc42e8ce506ba23f45328a0306fa227c6828a6087770d84012801f06f20e045328a61197e084c44f8a8d0ed21ec453a8d0509b60eec505404f819a000c00280d914d224e466e836101f63354538885d11fa280c51f804f14ca0df4530889f033e1da43d887af151a29d454a84db0bcf20443a5404f819a00741818cbf19ca341c0f9843b113e1da46828a611a022a343cd87910f2e086453a8a95009e234c5428d1708121c0c19888b1055607aa027c171004a008c00f88b9009e179c49382329a0b1da40f982130f622a3453a8cd389b61d3a42ec36101f626c442e8a6506fa2984669889e90bb27f44d88955004a008c00f8303197e33940f9843b113e1da46698a6104663404546879b0f221e5c53a8a89152a144c42e87269a03293c00e87451a11334e3b48025003e067c3d88cd3151933561b08025003e0de41c08a6514c232fc109889f151a1da43d887af14ea2a5426d88d51022143c66a88b699ef20443b5874c99db136c2f44cdd803e0084086893111ee256c4db8a91198d333621a8cec95230094011801f197e0e3c0f9889f0ed22a4411a8d0114e93306185844907b532e66878ce49227208453242b78d4622e2027c04f14aa000452688b9116e1ad435682b7122524e63088a789247341c44e8a650f4e3332473c6d5067b20fc461400599820012028c4f10ebd0016027817100022934028833b01c2248c4738939026e000c0668a99000a10541db8ce514ca0cf4410836106fa33745304983916a25ce4d689ee9043008c010801f021a0c744c1892c87e7231467b88c6800b2a64027817100022934028833b01c2248c4738939027224944758915137e29f400180cd004a008419e83f306c225cc53888a10c662a1453c86790bc627344e788fd11e6278c51f89f1000a2a7421f805399ca350a002c05314aa0014526869d0ca21bd42c3806d0a92208445f498f85a202024b9c361004a00841bc838114ca2984683889f0c6618d43d78a8514f229d454a86790bc616e446f893793a2209637d86e391ea27ca1f9c0250042007c086892d11e6273c65c8a651a0e18cc5428a790cf2178a19ec0510c12209454c40ff83e632fa028ca7d000605c453480ff14e21b8c19e8341198629c401280230042007c028810d126223dc4ad89b708de1da4548823514ea298428983a90f5e228454a86330b722a12028ca71004600843048a0f14ca34144ab88f312e60c741db8051009e000409b893711c6263c1f94d058c1234b444e8a918046007c3b487b11a09283e1cf88a0930728f44b946e3800605c40668021003e260c19f8d31021a24ac496893111fa23cc47b8a3f139e26dc3718a9d1986009400f8a9114ea11bc3b489330a1e2a1426786c30c661812499c025003e1da450785130b722a52371c6e319851d1e35c86008dc707cc0128021003e2a4453a89330f0618cc5428a7911a6178c54a86e90dc6283c289850d117e1d1c26788070eca2a323c1c7831141350e4498a649267009400f893311722a1434b8633199218143b484cf0a1d2a4631a8a909a07182468149838006260c42a836106e20dd45308a9919bb337444f49ff947a27fa4c1c6090206260c69f4d338ffe01a24c1c023003e228444e83a90ed2260c530495198ae2552499c04f14aa000452688b9116e1a9c34e82bd122523e64fc893290ab008400f810d12a224aa07fca7d019a215469988f9082a03fc6904d39995e27ba47cca6911f229f2681ca790c46189c5428a750d8634e247cc60914ae293c6818d43153a23e454c8a790c46189c44e8a8514ea1e6c361851f0c0a05f464f88c29a8718241b68a790c52189c54c8a75113a35043d688d51529350644e87ad0f3634ec54a8a8d102222da681cd031a43) (q (ReplayFast.packedGroup 6 0xfc6d08da78ed21e443d08b13163207fc6d2c2e9046d368e3d38da1911e2c3a6cfc8931601364e0388059068e0d140ff84150846105c5898b2115ea23141f08835050523ce02d80570cb61a5437e88f31b2622aa6cbc6f11455364e4428b0100ae296c4458893111e2c745778b0f113a229439a83370146031a479c65b00b6015c34a86fd00de01cc36f8d93160e22144408b01160a1a5c33b88a71b2e2b9c47988a11b3123ce0398d4d1b4236544ec88f313ca26141f18aa114ae020c038805908120ffc57c8af505021f6458a8d4b11160efc58e84171b3d3686308889315de17ac06c8af31a0e36626cfc38f15e536760378057015a05226cdc0d90bd5365e580808f011a01bc5528d9b15de365c08e8123015203e41cc888d1639366e4528d9991162c726cbc05714b6028c0644d9591262bba6c9c019002a196c02d80570d2a1b0c2ed4d9180e601c402c88c5118622ac4548d9107920a040e181c51a9a1f4a6c8c07300b61f5c3ea865d095a15626c7c8a108fe01c403783ff1a0e114a6c6c2e910c5362e40588b49b1317640a34d87872e0d6a6c2c3e3115d360e1d1889e9b0308643b14d7f80b6015c34a4d7d8d1222b2231c19b08c535ee2ad867499a31074668499f949611e447dc8fb133d35e626d8d7790361d2a6bac8df0b7221aa6b9c48d07f22bd26b8c81b0e9935be1c388989adb12d4269850e9ad70c0c5798d6981b2359e20b83449acb0c1c184801a9ac71e5c44f4d6192ee357e520892a9abb2a8452b8083016a02ec62d4d5b8c6a2bf425d8b008173065405c810691cb28ec4724d5983323196632806c9aaf03641a34d55911e2c02499c81b1265354e0c9842108f535461d1825e9a9f0f9423c4905920a0152471c6970d3a19b458348e191c62382080c5d10201353644384ab1a6619844544d4b84ca09a432a86511a9304bc09a85450a82316a6a3c8d5083a22ea4deca391379351624f857109950d4e0da83530669029e05380f299e710346794d438af615dc39d4d3f9a7e35063488801115134fe65888a911561a4c6794d33991e1562698c8c3118e110c64f4d2f8afa131a696cc090c662fba692c57d0995335666a8d2516961e045e64d258f161dfc5aa4d21905e21f268cc08f01262c1458586330e15345e5f7876b17e12a065408aad16b62d2c0408773107e2d5a540cd170f161dec56e8a811841345e5608bd301021dd441f8bce9a1f00e401e86071591335666a8c189a0333ac40088031a01342e58c88d3164134263b4802b005a29dc3bd8785151e2a2c682c70f0e7d340e67587ff0ffa3406637806919f310344564ceb915222ac2058c6e99ab2f4c3c28b5a998f331c5e7878516ad331e3b6876f169531be3478c6e998710fc4634cb988120cca548c4ef0ebd2a0641f808094d3058c2c08d3294ab130439f4a4d84160d6a4dbca21136d273e3ee873a937707cc3b34975899e1d9a4afc41703e60d0a4adc2a900d124ce21188b6867f0e9444f42439532090c1b0800114ba0334012801f113e22843b486090c7e18f431c8a7914ea2a1453e8893111e299454487a10f222a5454685b909b6144c4d888fd14061d3c0f9833f126524660f9835a922720a446142439532090c663485d8fba219a286c4231171090e0008a5d004a007c1d2891310ba229431f863d048629e453a8a8514e2223c544889f0f521e843c88a61152a2a3448c85b909b6257c28688fb1375255e35182b7129f1bb42f449379462276a452c3a5114121761d28609114a29e4306885c88df0e944514243800229741d2889f019a18fc31e8a7914ea2a1423782428de329044eb446f939e274c47988f70de211bc5344933997e29a248cc023003e1dd44754913800229741d28a7d11e318e445048eb85d208e242ec88f14ea1e9c544485783ca1e9439e48558ffe214620788aa8e8f104420787469043136c3a547838e22221a3acc39b129d1d1e3fe806887ef0c141fb83308003000466146e980da23c448c446f92b626dc5484467917a11ec42b86f888c716e437c43bb94060c7652089b08003000406c8a69019a03ec53c8cb91a8508264aa8234820717443a3400194fa040c066800114f2350c1b0889f0ed2082453880530c6a29d453c8633150a03ec0128021003e0c742f189cf11e626cc28985b9152a1ebc3cb8a611a160dc4534431d8cee25c2104ca7906c20e04530889f0f522152029c3611141000e49b85e2800329f40818003019a0094010801f000218cc31a8a8514f229d41048415063a29c40cd8053021a0eec54e431d8486273c479846f19d629a2121c0250042178c33b88ad0812350a029c4150846014c53442098c6a29d453c8633150a1ba454e846314e200940108467063a178c4e788f308de29a4104824288df11bc378c9b312ae0094011801f0ed224cc11a851314c216e468c46e98c662a1453c863514ea118c53880250042007c3748467063a1bc42f189cf11e626cc289876908dd1ba63198a8514f218d453a846314e20094010801f08ce0c742f189cd139e23f44798a3f136622e434b86e50d3a143454084cf0ba2181a18ec023004219dc45683e308120fe45328a6d063a25d41e088f5130d119e0128021003e043449688f3139e178c33b88ad07c610244894463804a008400f819b1a02043446b892d12622a7447988f7139e) (ReplayFast.packedGroup 6 0x16f44438c5d162a327458988a1113a341c40d836107261da4577874b15f202f4501819b1abe041a497ca31125d16f67178cf50b7926e64dc8b209b5f38ec5234cf5894a19d24dccaf309fa346458285d11ad62c7458086010bfe133c6b98af9084603343448b0b114222741b0876919ea1d4c6e2879116322bf458785b90c3e12ec28583451b5e26e267ac76906c22bcc26780cd00de2a945898e3d01e60eb457581ff068a25f45108a090ea233d47064e3d96261da426780cd154a01cc00b84fb0f5a2c641a28c7f0bcd35ce65b8d948f930d441d5847f01e6029c4558e350f92221a6a6ca31136926064bd8344904f26844c041c3910e1f4c3ea8557038635323a9cd190ba213f4038805914b62a94039805b09ea1d4c4438c6b1c6619d42ad87ed104e1f540e182808ea71d4c3ad8d729c7731f43a54e39819a181a71bca5b154a006c2de8c869c6b005c0528d7a9c6701bc02b8e318156051a2deca5b154a16f2717c06f00ae0c2c18781469c5b1c3c7144e2b906a230a714c303110d359652d8aa51aca221a713c0a507b538966aa8b0e9c4720ac4614e218bd21d2c70fcc7d13b9387627d8017003212a470dc315110d38661ff84529c2f35fc4cd4cf581260244403887b19ea1fb4589881b162938561b0847908ee066c1748ae7075a2baa709c76b0bce36d445c4c918c263242708c7910ec1383e31888989c1b204458c4d979b2e2262705cdd91b1538264348d7f9442287a68ccd1909fa024c047805700b635fa703c4db1b1f16e42854d4d98d60a021e4c05900ae01cc45588a1118e11fc6c7841307920f1c6a687d89c0b01c403987ef0d0a211a701c07100e61c4438788469c0337742f44dff8612221a6cec7f9012602443d0887e9aff1c2c34a4d1989fa35fc3708d9d1a32378a6fec70f03ca1e5439f4dfb883a22da6cecb011b4235ac58e8d7f0c762bf431e8ae71602182458384fd00e201bc039889315de32dc57c8dfb1642230c4638807082a37f4579845301b20db418283ff068a22ac4bc87dd0ff21fbc51e8b15108e28443e2870f110e09846ce83de9bfb1054403807100e60e3c1818449113e2bd43b487a10f222c4c42384db0fde1c443a588ab1a9a28141f187d9147a09844c283be9bf71ab46fa8af3071e227c3d0879116322c4c46a8df99022136c6fbc94f116937d606c836d1b36108c6f9cdb1068932de048808f196d37c600a80190bb537be1a28c830685245648a806c9bdb1e3c39d4deb8f1a22626f4c9730ded20960cd88248dc7066c46e86f70dc622626f3c9f913ed379600b81451af5378e6b58b1c9bc3198c0a28de1110d0f5e442855718be0f5c33a4de180e601c45528a5b193a31744234ddf8336366c37b8ddd8de227ba6edc1ff068d37664308dd7947e37565208a189ba7212c3e94dd1811e02340758dcf873204826e6c8090e95372e46c85b90c561bca6e4c3e30fba22aa6c8c86b10d21f7440388091b222c524bbc97714060d0c3a68dc7882a23f640388c491ef36ac44346fd941223dc4be834289fb016c02b84fd0dfa1b0c36686948dfb2c0437e88fd1631368e31c8ae69b3318e44524d738126024443e4cf5812602443cb887c91fb024c048888b163a223c58787a119e91bf602d80570dfa1a5432e84fd0ba22c2c5908b010d2e19dc6b98af311fa2bf46cc8b2116021a5c31a8dc51b462c4a47aca0711ea291445a4da39022234c45a8a4511ea281c6d18093011a14ec45184cf072e1d2c3ba8aea91fb234c6d489ef11fa28fc44788b5161e202c58a807100b21fbc38887d9110e0c2c18682809ae72c8458086971ae536f665789cc9ae736646de8b1311a602440478dc515fa36a44f788fd147e143445c8af9082a10b46b94dc5812602346e0c4f10f3618d429d4dbd91a6204445a8a3f148a23f447a89ef140e36a457e8dc111162c746de8dc38c6a228a6e0c8d3102222d451f88fd13de224c5778d99074a0e7c5738af90c4636fe0cd86f69b7b1da43d88aeb1b7707fc3a64da98c3e32462dc86f28dfb2c8458086970dfa35ac58e88a1113a36a45898c911b2936e646a84231a7614326dbca4512f728c44bd4c9186c2341c4528a0f07462bcc5738af915d6108c4478b0f0f4e1e8457e8b19007e20446d38c91117d36d65228db39462281a6d4c89d1b271e446d04d6b91162c02517c7170fa523ce02b8a5b01d603bc06344fd80de01cc51786d90cba2c046d488f30d2e364c6cc8b01161635ac27e83071b2913f644f8b050c1636843b48883160a19dc048808f00e62a9402c8a5b0f221e9c3d08b1309fa2bf458c84db0b7217a44eb88fd136227bc28586f30962237c2578af90036124418488a718e535ae580889b1ad60cfc6ca4dad80b2296c0dc81e89ad70d845808b051616182c573889315de0c0c182839f15e62bd457c8d9b1b6235aa6c9c06f00e628bc36c865f16022c14585860b1b5223cc34b8aa514b6221c4458893111e2c745778b0f0e261c5400d8dad06c20e7c1d283a3071e2be45738aeb15e603646cd8d931b63277c6d7c9f912fd36b644f87a70e5a190c06083349b57005400b8720993b2a9452d8719193928be58086fd145d36a65808a2f9b523662371c6e3145d36a64508b0516021a5c6ca83611a0e0e941d1839f15e62b9c5758af901b218442f589d711fa255444e8da315fa)))) (q (q (ReplayFast.packedGroup 6 0x71c4bb81c91482082271bc8810f5e227c1d18a6716e2311c3fc81d90e79331e2408cc70f5e227c1d18e33911e2da2663cda10f92020436b8e15030e26e467f85d309f6181431c88c3100e11442218415198e223c5d88be117062cbc5a68d91870207fc6404d19915621fc20782f899ff1b5c4618807030e114422187c91b42322420a8e151372346430086070c72133c67f84fb0952221c71988ab064a0c7c706889f0ed21ebc71b8bb9166e2d541c08d909c6f38bc6d68e37111e2ec45c183810df938de5938b2b06d61bf2719c8070ff221b444f8361074636446638dad1c3a1bf4717c88f17c138764478b829b5b223c5a64d91971630545e68b550ef61bf60ff86fd0e95343e6d087c90bca1b342e888c71186244c68788330102060c0c3866f0cea181c3468dac890338546d089b90f92179418b84810d9a174446388c31a1e3224419808108a2061c68c4481862e26e44488d910022004c5298ad30f421fe444f889d115222ac31981691a5e120420086951c1a15e40f4824b10fd36466d087c907e636843e48c891b2138566d087c91056388c65d8797118a1b5c2fb8765131f00ec4c74de19066112c4624da18daa32126c8c9b90902364445549b98c6a34f2240c481106620c441487c90bca26e46d086cd0ba21a344638d0f0102060c0c386750c0e36b6252855a9b4326e445381690f9212044188833105636b4033805f055237840098da115a634bc7064de181021b5c463817d030e147c34a4dad937205a4240883310620c5c3e484131b5a1b5c6f04e0d8f421d0a6d6c7c9106220cc463847f0886227c04087a11b5938064478ad293731f2445487f91371371622888c69b231fe46c9486f90de3642240c7c91186231436186d50dae12046e2889f113a18e431a8e01072e114c1638e0590f221f43fe85c69c030c5c1d7844f1bc302044498ac49b8b1e846c94dad95a636864478ac49b27224c4488bde90e721cc6c8c5c70af222a2240c44108161034240808114a6001403488a90af221ea6b9c4511acb1b5c4634d5f95c202026adc1870c0d346670e860698e319bc33884ab0ab5244651c891098d7127c2ad49b998d622444dc4c6b915a22a43a3888f13b51d1e545874716e127de34c8e2093b722a44568b6914f61d1a4dcca8b115222b40028411136b2dc44498bde87932c041e48da08b7b387c2f443c9936a1f240e18d1916021a24585860b0b7a2c4c2f28093011a2a94039867718d62bf426d83c9164226e43518e00879326d43e485bd09fa01c403988c3108e380c70283c8936b2c046ad8d651a3213f446384150b7a2c4c3e48b190cee070c3448b0b1602357c4da8a07146231c24dac7c9163234643448b0b11be359427e88c7082a16f4589867703862c046af860b18e228c44ed89b50bd2136c57e863f15ce066c37b89f713f226746b983e311561fbc6d04c719b4228744cc88df0fde22ac1f18e15113e1da43d387a915fa2bac2dc82e91b2126d668c86891616070c350845f09fa16f458987c91632359463886771602357c4da8afd111e224c5878aef0fde1c443d388ab0e7a0ca444f49b593b626d4463860b1542020c02c805714ae16e426d8773111e142c2f68751161e12cc06681f319061fbc57988ab089232fc2094d738336385423c889f07021ec45754d658b7a2c4c3e48b191642204468c86891616070c351807300e2212c685867709fa2c046af888f112622d45878aef14861fbc3888cb7147a22ac3ea8af9130a0f8c1ff826115ea10741df4d5f9632182c589807100e62c54423880911862c8468586a3116a28fc52089ef13721bdc57e863f15ce066c6adcd7315f11f263e48b0099eb0ba44354c9d9b5a221a638c8071022230c5904c6b8f4e14f429d84c109fd31763448d1893a328c44e849b996322c8468586a31b5116f64dc85bc94030c2c44345bd913a16f43878e249373364c5804825946228023e4cd9d1b4116f60e18d191602364c34485e500ae296c552889f111e2c3c4498aef074a190c2de873f0e7a13044538d65110a176406383368b7b0c840ef8c71110d070e68c8b01160a35ac58e87c90c7217442de8887154a13f40e1860700de029c1818d948b7b2c1427e8d6b163a34640e187c916021d4c2de87131b411d4e58087111b4116f62e886070c722c040378aa500e6016c71a80f31c6e36820e1cb051ad62c743e4863516022a9403981c3095213ec3878da08387346458285d109fa221c0e186751c660c1418ecd9f15dd070e27e8d19160a17446b58b1d110e16f457984cf0f9218d457e863915ce18243448b0b0122023c038806f00b2296c552807300b619dc252855b09f631ac263875315ea2c642dc831d0386229c3f78e2b161e342c22e8d5b0efe12342858af9104a26d218ec63515fa2c642dc8aa500e6129427d805b0ab6133c30488070eae20d43e58b211a161cec5878c511ab61dfc51f831d0a151f266b58b1d1a322c142e884fd00e201bc52d8aa500e6016c30085ff1372231c46188a10f920d442298c5d110e0f4c67a8c6a98bb01c46b58b1d1372346458284fd118e174430088a106a201bc02d8073154a230c3e484530bfe22743ab8883095213ec3d68de1108e1f3c33a49b99a322c142e884fd1ad62c742ff84cf0c02033458086891616296c5528b21137237440778ae70c46) (q (ReplayFast.packedGroup 6 0x243c02a490992120152477c90b00a9001e477800691d323a40034da786d6369a641c031190531ee0198c7a94d3023c53448f7815623da71ac5d91c6937962ec8de49a6300f46984e6d8e2239b23a3c7f90e8d02e61bc80b886a70c341a9493391a224ca724c3ad1c91343e1868d0e9c9f0eb47274d11860a3442653c03d194d037e01880de85db0224176419d810e06720eac02303a9038601880e0840f00cc10344e5806a1392271c03509c512f601284bc897f009425f4ca38e36328a021c01f0085010600f80408b77022c2dd4045803e011205fc021017d370e3d38dc29cb70a7472d43f7873e0fda14dc091053511ce04984729ba318e46e84d2f805a34ba692c02d1a49029e01c80a68b9b024c2e644ff807a13fa27cc03d09f113ee01e84fa899300b4264404d806e01322e7c0930b9d171e04985c68b97024c2e545c981261722063c029018d032601480c885f7024417d42f981220be217fc09105fd0c060488300834f023c0d34049806e01220d6c08f0359012e01b804a8353023c0d44c9f807a327a079c03901e503d601c80f481ef00e407b42218076088210ec03b043903e601c80f8898f00b426340cb8052032a17ec09105f907c601581f08357023c0d542238076088a10fc03b043d132e01684ca899b00b426641ef805607ba0f5c02b03d507b601581ec83d300ac0f44e37811e38da635c57118d535160168d449d031ea4451429b85360bf273fc30b1b4137660cd837908f125be5ef888917cd241e4838dd9033e25ba73ecdd7116d25be483896f05ee2c0453d83f914d2124273dc5550fa5398e0d18490947f21e42ce887e92df25bc21c8be9160229ec5f28a3f119a234c5f38bdd075239ea51fcbe117ca28fc5f38e6317c22f946ec8a3f875228fc72f8bc4947f0ea470a8bdf12de2c0453d8a3f17ba39ee1fc8e61114222b45048703054e124251fce7d0ed610e45f488110b72218450c8a41147e39ea73ec7dd1cc139ee21c8be91cf3105445b4e7786ce31da73ac49d0ec539ce4b986f8942728845094e71808e048a737c3a91c291f363e68672942328f45084e6d8fe21f4c2b8873a9cd706141ed4a69915629a44564e6984ee0f62488c91100d9399e15082829ccb14442898495097d0af615f82bd068527b621986a9117125be4b78be713da398e1cd8e1c93db25bc6ec490d80aa27b44864a1f943e28844fa496f875229ec58083f9115622b4244848b054e16040b18068920f0ea41cd8e1d17cd2396472800685d70bac02a890712dd39861fc88aa9c931ec47244e5f8f62227a72ec7df17c5396e0db81ee9cb306fc0de83d89caf220c38887151cab0a0c1ec4e53899e1d7a728cdd710c5393e023863f0241393606c8b2e9c971bb46cd4e498c7e228a723c2030e99391640d88b49c8709fc1ec4e4185b207cc12e4e278626389a71fc4e90bfd38f636688ca9c7717444434e3782f2055c0d44e1d911a2da26eccdd917cd38663d7889e9c2b1ea444f4e059b262da26eac861140737545014e018f62370a6f9c7b111453766444888d17be2da40f283f69b5f131439d4c6987c20f640ad8c689b5b01b448888fe91ef02b447b4da184260d5a6c8c7811b19360621683c09a6b314445b8d19883a2dfa687c21906bd33fe03280631009331e33682ad02b6323c034445781b237cc623445588ae01ec22a49d786da066c6cd84791a6a275a654cdd918a1322638d8d80988f036430d85ec946336bc45b4a07940e28c452288b694131a44349806893fb1a8437c85890bd1276e0328067082525de1cc88a090e7062c22c450399521206016873e88e715ec2e342098902082401c803b00ea01dc5588cbf0a0621bc23988aa90df102470c45039c2a082456b8039007612045588cbf156a0fcc55681ff13722b043bd88c5100e1d345048a2112fa140c43688ab08120ffc55e8ab90a3f0dac282c4170685140e462820909022ac44dc83f30f92368446386c310de01dc44f839f1a3211ce56287f91c010fce3d78d82841336843e483f31b4226e43e4820910660b1c46186c31c0a1ebc10482c710661f2446186c31b4226e47028697089e11041588c89082a343c2408e150a3e38bc3e489b91b4238542408d0f082a322410482b110660b1c220844f11861a5c3618e050a3e38743e489b91b4238542408d0f082a322410482b110660b1c220844f11861a5c3618e050a3e36b4104844108e60d841b58371114218e4595447383fe082416388330f92230c3618da113723814439887b0ed21a5c227844100f61054240834312ee25f45208a2113fa27bc4aa8a090e9e223c4ed8bb114f61f740028169099e1da44dc88ad0cee059c5b48bc517ba11cc39381c906720cdc44d83a5110a029c30144738a0a140c28386f50de611cc11b451f8ed21e844398a8b17fa2ee45c58a8915a22c3460a8ba316aa21ec002836b03fe1fb43a3814d0686305c456897912fa19dc51e8a21130a279450486551a9619443a68133077e16342a083e718c908263e48da1191210542408e151372020436b844308a205f40c388c30a3e201c4378cff0ba613ec3028639198e38dc10487690f422ee45c58c15166e36445aa42099c2a120471b8221110a22046d087c901021b5c48989b9113e0d841d78d190ff21ffc5458b8b182a2f3459b8b55050a311c0ff803f0ef6) (ReplayFast.packedGroup 6 0x1f844304659825e19522b1c6550ac619624bac1f312e925160c2867280db067403689448acb1be42b286f69ebb259c4cb4f5b8f2601427acc7ef115d3c0e7818c4a9eaf1fbc3a04f558ba23be2218c431085e312a7a9c19b08f12bbe577800f002600444ef4f5182e605bc0854f4f802226fa7a6c01113f13d2e4b383c09e93379c37b49438f421b9a010c943189606742d786f88003008400f800102113d1e04c85ea9e8b174431c8ef899bb1ad44a78cdc9e872ddc4088b729e832dd44058b769e7f02ec0864f3d915a22ac4018c6e9e771a8c2f54f39981e202c6064f378132038279ac7110e793cce3878cbd09ea140a69dcd3b116d3cc60de82809e5f33e462a8cea9e5b18fc78f49259786105c5ca42bd8c7225da06fc345057a249406f4f2b95e62b9c6e88b049e5318d47614f2790222eea792ca8b0fde1fe4549880b152d3c8e60c880b182d3c865de880b177d3c7e3d3889c99f31a3c67c48f1875623c278ec63f1d853c6e431886105be3a9a78cc3e5032611e278bc013001e00ea78ac7110fe61d02789c03f0a253c46387878f0e79331e45688a9198e19ba787cc5511553c3645582a903d13c2e0ff8db89e131e4c6824f07928e292a782c7910f42302c4088c0e9e071a0c3408c629de71a047794f0197721e445dd4eff8b7218b43794efd80aa285277dc5b91016218277cc0eb0c013bde0fe81f918993bd633d8ef38b661bca778c73f0e760aac0f44eef9a86171a776c2e908ed3bae07583589dd30ba45414ee783fe35c2772cc270b722f42768c7910f423b442dc8c2093cf379c3794987930e279c771cd4b077d260e40889831b513b860b486949dbf17a46ee8c909dbb3b745ee860d17953b76305861317893b6e37688b49db323ec5254ed789b6388276ac42d18e93b4e174837708ed3b463c887a7179d3b3e21683449d9b169c27c4ecb8ff21cea764c2df10d13b1e218842f18c91f960e883e705c609943f24ec5826a316a761c79b11393b0604580870df13afe6048bef0d322ff2583cb070026003c00889a29d7b0ba45274007800e26a275dc9651942245e6a587c48fcb1f9448b4eb98732227a206c8a9115a103462a4925924a245275bcc8f095e15fc2be88a89d6b23bc4a24eb3806a162c2718007135d0dfe5b6869916d50dee1bf838306f62d0a1bfcb4906fe2d92758ceb11d662fec3568bec9d671a743518bea9d63304c5fc8699180d3abe13887d69d5b166c2d2853a9d573a6c25486029d532d243c08bbe98d309fc6344ea78b6e16c46324ea582fe06a2751c2cf05a6071a750c2170ecd168603f85a11d3f1f6c55182809d3b16942d084ae9d3700f401c86029d33169427f4e9780fa169407986029d1f34647474e95883a10b45bf4d1991723a3468c4e939d1a2e446c58b8e9d2320243e14e8f972e14345be448180561202746c42d11713a2e2d4884b1d1301ec36e4e87805600a419a4e858e3e3a0e18388869cb701e403a86dc9a37062407a4c999932346c31586311669346e5e5862f165932666088b3f0c5a2f52572c18901f12b8638c875e95bb32646064ad986660ce418381ea809702340254ad795a62d141b68b2295a70e041b58b26959f0024005831495972ccc06c8b86959303bc1ac4ac5862a00e401d835c958300ac0148338957b00f401d876694a706dc5294ab9964a0e645b04ab5866a0ccc15481ea95631e6c4514aad882e0dac23b4aa98aae12ba552c7a711452a8e3e982a10fb52a0e0cd838108f9294e14e81e8949f105c1b581ff0686290669b8476947b0dac0ff8237005e185c6cd49c98ee227222f3c76b0bcd006e54b801a947329fc51c4a2994f628a2513ca73144d28865358a20942f2a1c50b49f9953627e24f4ca9f13d1279654989e493c729dc4f149df94ce277a4e3ca5f138d271654789c493872a2c4e149bf94c626fa4d3ca6f134d268e54189a2947710d468d408194b602024d0ca5b1341264e52c8992806f009c01b498d803a263214dc02b1cb50136161829a8097009c0264049804e0122022c027009500be042802e808302140204043810a0112017c02f008501060178040808b00bc022408194a60202009c013010100460088080801f003c040401b95ba006a51ccac9003528a6562801a944f2af400d4a21956a006a50bcacf003527e6570801a93d32b9400d49e595b2006a4f1cac10035277e558801a938f2aa400d49c595ae006a4e1cad3003526fe556801a934f2ae400d49a39596006a4d0caa50035264e551801a80ef01dc00d407580ea006a01ec03d003500ee01d801a806f00dc00d498d949e006a03cc079003500e601c801a80ab264c02a40079326001a494c993125101b650b806c91df285c4774985942e269a474ca2911d124965148924920728a4481496b947626fa4a5ca3b1295248651c89208adb28f42b6449b947a126a487ca3d121d06ce51e81b292d328f44f24967947a2612485ca411215259652089e285832684160429993420a6204dc9a10135251e4d0898c926b268449a491b93f2246a49fc9f913d124764fc89de8b2b28842ca49179442245a44aca27112916564e285949237271c2ca456d938615b224dc9a309350b064b582c0853325a414c491792ce0a62487c965053106ce4a381b282ef24fc0bb409b923a026a485c91b013501b648b806c80ab))) (q (ReplayFast.packedGroup 6 0x2ab202ec05d14fe0034005800900c229ec1a588a10c7a271c5498f25144130ce26d8dcc9527228430488ad07c62214006800b00120cec06c8fd114e60db452f8a67060a29bc7e68417153e3f4c1a286ad0d2e25e44d189670cde04946c0434b80c222b453d800d0016002418f8fd680c3017453d8a7f001200340058689134630cc7e3836114f6220c016800d00160184004802b1ef21cfc3d387910f521e843f7876914ee27144df801b1526183426d88091c421a5c3568a9f118e10541a586fd14d530ce53d8009001a002c44180610056223c5458f79114e2b047eb405d9d3e228453f805d153e2a1c53d86091fb2220c6198fc09f9333b46ee8da89d3f29fc02e8a9f14f6220c74f8481913612027e0c883090312047e34e9f950e29ec3058fd911062274619cfc7001a018401587231ef21e9c74f8a7680bb01740058009001a0c14567c9df14bf224c53d411191060d3444d876280bb29fc0888c3300ba018452f86d30d29297e53f800d0012002c0888c331fba23142d48a871fb21b6453d860b1e4a29bc02f800d001600245358acf1f8a3f247e08a5f138e0d8453984171fa53f7653f81110012002c0068c33150e3f6402f841503163f7404086d9089e29ac5678fc514f63f247e0860b138e0d847e94fdd80ba018436886949fb71e6c27c4c339106017c01680610056230c46382d51fb630cc41a883f105602042288fc5115620143c8873e98673f6c02e806118661a527edc8c71fba29cc46182d5082a201c441805f005a00340058061001200ac182830b089a0f1c4ef8a6b010222ac1b1883f106220ec4e288050e7e1e9c3d4876914ee26fc26d86fc9fb32214006800b00121a5c3518699153e268c46188c71fb20b54619844d07a63f7c0404c339186231c16a888514b6017c02e80611fb611440408c331fbf168c33a4fdb918e3f7446182d51fb622142298fc500fa060c45588470f9619d27eec439087e2b3c7e28a5e9fb3221400680610d2e1a8c54f88c3118e20d441f88411fb13f6e442800d00c2230c48988c7106620c47ecc55b01023a3e0c1867494bf0e7c56041119fb204447e888ac82233f640888a9f14f629fc006800b00123f5c5438a7b0c1629ac3518a731bea297c46b805d0052009c006800b00120c141d28e8f148a292449b8de70bd6033408d818d1fb61bdc33c89a29fb722140d581791f9619ba7ecca7b001a002c0048f2586063f5a74fc769001a002c0048a8b1e4a1e4476b89c4834320dc74f411180be017445488ad1fb20c0c185841319860e4c21f86e712c2231443685a91fb60684073811101020b2424741a18052009c1ae811b05a606840404fdb8726017c02e80091a363a94321835d091e1ec416982fa9fb322b453d800d001600247e283051faf224c4ef4fc59fa20174006800b00122b3c18f8fc51f9a271a7eac18308a53f46005800908120fe418a4fcd959e29bc535800d0016002456088a107c610243048a73082e0db47e686971fa628e43618fd1150d3f4e06c834512fe24746cd4fd183361a5c006800b00121b3431a8209134629ec53b801b0cf2237c77f8fcf9f0611e27e6ca6b159e2b042048a7306da29bc20b83e3113e2284442800d0016002446188c705aa3f342298a8700fa061c7cd8a390c6a181c3ab84fa9f37066c461880706da1da4006800b001203641a2897d12f631f44cc847911be2a5c71187ad1f3627127e6c6330c7629fc53d8a7701b20d144bf891d188e136c54787911f8d06b60d681a70dfe05f44634fc5914200a4013800919563f1431c8ae502363f2e0bf81aa9f930e947e084110d1a0f244538069005600347438a7b11063de47e3c88f15153f1646188c705aa114c0c3817d02353f0e46b86a31d1d3f0656088ad079231ba7dfc8df19211fce3f987f100d13ef62f68e1f0e9d0eee1dd851088cb07fc06c84db0ef600fc62389dd13c2338449a8827046e042c23283489f77129c2cc84fe9f73137c2708c4c9f6f103c2088068995b22ac454840f082232b24adc8ab11521cf40b4895a9f6b10541ed4fb38b8a14ea7d8c49d09fd3ebe1ed829f07c13eb668e83df059a399a7d5c1e50e793ea6174878910d13e9e46a8d471bae36427d2c17f034d285e5858011001e285a7d1c38f06ad3e860c080f29f3f1c6438d89e485770d1415d83469f3b134c2f64e9f91063a7a6fbc011002600e240bc81709ae37da7cdc82114ed3e6634988ac9f2f22d46c58811183d3c7e31d8f1e9f2310343498f909f2b16b43854f93811602244344f8f811e024c0e18708885f10bc40c88b69963200465844fd9f1e023c04984fd0e193e462068f0f081628227c7c08f01261c2a7c6ca7f160a34045f54f5b8e1e3d6a7c5c2e510d53e261c0819b08f53e1e0fc874c9ea710747a94f85920624227c1c8fb13f53dde7bb850a9f03049433a4f7f89a617a27bec2b5046d3dee31f8aa49ef31cf43a087a7098d3a9e0458ea69eef1bc44d84f73807e3dca7bac79b00a12ac631f8ab09b9f03ac31c8dce9ee73c4c28884b309c9313e31a8c4e9ee325944f74f6f883a3b4e1f28ed29edb107445c4f6b8b723c4a7b4c04b024525164a2866c9ecf1d047b2ca530fb13ad62ec830f110d196633e8658833b1bdc379816d033a16dc75a4f63883a3d861f28dd89ebf184c0a9c5b91922054c37c45b58b6a) (q (ReplayFast.packedGroup 6 0x246627d86068e8f03c41af45dd887a03d22c9c0cd123111d635685ea88cb066c08344338d5a22e2015c6990bd500a633685a90fa5009e41d86d11195007616382fc801b387c2f6400b85a2087a004c00d0012002c5608a9b159e0074013802900560e3c19a422d887e231205ac38b06ad02063888f5680bf36c42f6401d801a002c0048fc514be299c7f18a7314d600340058009003a105c54789a6805b3d244ce401d801a002c004802d0036297c5338027005200ac19a83a5138e0e8c4df833707c625443048e871fc629cc00e8a390c6618d453d8a8714ee34240cd88df007e16e423c8999133a24bc6a68de7021a1774289401d9fc629cc006800b0012297c5338027005200ac19a83a3137e00b400d82e9074a271c19b83e312a218247438a6b14b2294400e80d9068a25f44bf897b19c223e448e899908ea066c0c78a870c763fcc7e98a771a1200fc7ce8c47046e04242c781f703f602d4626402d801a00240058a5f14ce009c014802b066a0e944e38951066e18247438fe314e629ac52d802d153e108c1ff805f14fe3fd47e98a870d5a3fcc4d186891152223c3a3405f94be299c013802900560cdc004800b001a0ffc5378a6b1fc629cc2118335074a271c1d189bf07c625443048e8714b22944319863514f62a1c53b88d7033600fc7a98999132e2654497897b12ce26b4085810d068610cc1e085931172034405d81fb18cd00b60138fe314e629ac02f800d001600240168415082e269c4628de1118e02044148283030a0f82016c00d0012002c0168209147100b60068009001600b44e28a5f14ce009c014802b066a0e944e383a3137e25443048e871fc629cc535822d150e18ec2328a76845b0034004800b005a27145358a5f14ce009c014802b066a0e8c4df81ff1d0e0e944e380d9069225ec4cc897f11f20cdc1f189510c123f8c539819b08ea042c1168fef0d2e230c4038c80805b297c5338027005200ac19a8951113600b46828fe4951f009c014802b1515254652f8a671fc629cc53580270052003400580090056254420b89a715170ffc19b4951801a00240058027005200ac52f8a671d0e2a3c19a8ac115360e944e3833707c63f8c5398a6b12a22a1c46b88df153e2a5c104889d14fe3e6c34b8fee92a3297c5338027005200ac7438a8f001a0024005833515822a6c1d289c71fc629cc5358ff31f8e006c46a8a9f12a2230c34b86c314fe18447e949519d0e2b0454d8fe314e600340058009003622743b48a5f14ce009c014802b066a0e8c4df82e9074a271c535901914ee00fc4478a8b0d0a27140ff834312a208da80cc807113a1da4006800b00123b0c64089c49f8f2b0454d8ff3202e3f1a7e8c6111b353a1e52f8a67004e0d847434a8f94be299c7f18a73004e00a4006800b001200ac547897b13322b0454d8335066e0e8c1f189bf08ee0ba47e88a96a02f1e8444e4fd194ce009c014802b066e296c0168a7b111e2a2c3a38e0c951f003400580091f8a29ac1a18a5f14ce009c014800d001600240158335074626fc0ff8a8f1fa229ea2eec5dd0df5405617490138b7221a2808c44b07b13e16147847680833e14020500f85aa116a806c27d08960f82805c363084203741a246b58d6a135c2f45009831a04726a7c363082e353a803c80b116d401640390038d2e230a800c8a1113a1ea41d74fff821235841a34ffd98ae27ba7fdc21d0ecd10ce219834502ea22e27fcc4331fef03541a24ff594de10b43518fee9fe70034005800914513fc641383469fdf185c7e94fed875632aa7f5c60f14513f8e006800900163f8c7f4c9df1fcf224c5144fe595160034004800b1fc3223c5144c8183fe3f846404fe3804e00a40158409066d3f86013836106ca3a1c5334fdf85920bea78cc41b1e313f76278864699231a64648415188f6054423b4d858fba361240bc6b5102d3f6635e88c69faf1a647df4fc593f22b064458a7a9527291445c43c7878e104a531c18b030a0f724f6c6c71909009e006800b0012009c240c9f90697222c5144081906620c40404027804e120453d834b113d009e52f8a6709022b04006800b0012009c2048a2680bb18cc5074027890201740138a87085f18cc45040278902117c006800b0012006c53d842f14c6009c3d48fc6885f297c533830314d6120456083051f8a2a7c53788d5082e0f8c02e8a7b0bca2964528836b05d211dc5278999132e2654547897b1a9a259c4d68343068a0f04628859313da10bc0f980cd0132037c48a89630c46336453b8d090b723dca240ca9314f6220c2404fcd8ebe3f063b1882f04392a4e53d8fc115260d2c54b4a93801a00240058a5f14ce0e944e38a7b15262a1c311839f14e6066c7e08769060629ac1828a6f082e0e8c4df836111be0ba47e6847b151e2664342879b1a9a2a2c53b85b909763c4a549cfc114be299c006800b00120e9453d8a9300363f345478fd18d0a3f1a7e6ca5f14ce0e7c539800d001600241d189bf05d23f043b4830314d60c145378417074a271c1b08a7b03fe0d0c4be8ce1046e00fc4f187a71f8d2a4e52f8a6706060174442800d13721e5c5494fc19f8229ea013c05f004e00ac792c25b04be0b1417e4e9f8c723a5e1d688a095272a4c30085ff014e01f427d4a93910a00340048e970d8a13ec053860286971e847e3406185d2) (ReplayFast.packedGroup 6 0x2366aa8b0f0f522bac3c88b1303fe023c04683a50c72048406683469aa31e2c77d40919aaa2c3c3d48091011a354284cc3a1066935460f28d50a12f108c7f95095837e08727f8cff11419424e3c888a2a12306dc0f5508f87fe22ba2b5c0930ad62c2a4a9c5d112a542361058356a1170e0c44c49a18baa174c4d0508992fe0d1a3c2cdb511791c963c2803f0702066c17485b90df227cc4fa89271a9a35fc11c8f130e4a35d22b5c62116010a5e148829708f9159e2b585670df5421e480802ea10b1a7445a508386063e8a840c5d114013cee3058f3aa0ff0dac3b781ff0e9a41f650688271a4539f64058e7d1b2141ee46b869d0a1941e625284faa0ef1fb445444678846235c4f0893711f627cc5228466a0eb1ab46764cad85c232b2839c0cd19c941c622d81bd07c141b665f845a9c4b175c44346b781ae1adc2f54e038722368263cc5d918f123ae01f838111d5273e25889ce98bb108c63b4c458aae19b227ec7951889024e6f18e030126023c62e87090d2e13f430486330c762c1457e88ad20da2c4c67689dd18fa389426d8d9d0fde2c6458a87731b9941b602d831d1aaa2c3c3c8831f113d400e4498aee863f0ca418f873f0a063e3e25088869c0731744544da3866a027468648e38cf22c1a429c4a909f51f263ee8853115e0f8c23b424786be091c1ac405b80b6378a397c14507bd016e6aa8b0f0e1e016c57e87a70126023438980731f1e18d427f85370e5e1d4e1e488a880b7355458787c91c06016c590900300b62c843e48b1920da2c2c2dc8d55161e1c3c5898711162a20243b98e031f1e18241e487531152231445687dd0e52218444f8a1d144611fc6d98de715f230cc37c8b050336368a02dc7c9163241b458585b91aaa2c3c3878b130e222c54404877300b601cc389855b07921d4c47188b5148e35fc43087dd115141b66aa8b0f0e1e2c4c3888b150f922c64404877320da3e3a837c33f0c8541b630483c90126023c3198709160a1a5c76b506b833637a2834c4a30995238e44088e2a0cb05143394f8f87922274712872911511d4e3a98d6b163a0f244548093011e016402d8b1520ca2c64402870f0e522c4c44e88091f1e342c58586330c7618f43848b0515fa2b9c34b90669f1f2c548328b1900b2016c6b58b1d079222a4402870f16262024394889d113e380c45688c3118a1a5c23f8af911be2c2c31d863d1f1e2bf457390678ee640d2832cd6b0f922c72831c6ad160d41864488aee9f1f2c143618f8ea0bf396410e505d911a2bba82dc1230242027407c50598cda2c1a82bc53b1f6214f282ac7f109861f4c2d384aea0a71ebc476505187fe0c141ec504f8fbe1f0a826cb7d175a3b9c5d3400b86b6002c1ac4aad882e2ab47aecf5d077d412e13f87d8a08b0cd4198816520894126182833107fb0fec1fe8068a08f0c1c38a833506621cf439f81650afe41161568068a08732bc3a550418c86012429b503f873e40f64498b60a07724fc524503985aa117403e8848a06f257443150358c363b5a819c7150e8140c62c0816900d140be0ab8148a05b40a43498a09000a40ae20088aaa05322b445484030009409e62a8411115940963f085410f85408e1088760a043110c463501f90821104462501d95e6004400780131441406e17b887ea0331d843af84eb043200f24ddc42d18a20d0c40389ba9feb02a468d49c795ce0044009800f138d3fce1b1834294df16dc3408a6e9fdf066434186f69fcb22141ab835b030e03d27ddc53d1f7614e27f1cb6716ee2dac3b984db1c423f4e4048b749f8f2d0c5b98b6116ee2d945b18b6f05d2237c5274fc598ea2fc27dbc52b1a5d3e7619a80a31a193e6e12c889b04a932b61738c64801300246564f9180123eda6fbc0091bed32c60048cb08fe700243f94f0f80123c3a4adc00912b5331e0048cc69e7b002479e4f2f80123cba675c00919d53c5e0048f16881b00242064c69801231a203bc00900ed396e0048e5a80eb002403a4039801200e2562c009158901e600480788077002401d4e9b80123a6a01ec00900792af60048abc9d5700247554a0980122822686c0091a19001600480049a0300246804d3f801234fa679c00919e5340e0048d0298df002463747fb80121fea639c00918e501a6004806898ab002462a4c6d801231b27abc16902ba0f727a4c8091dad3b8e35688b49d0f15c42ac4d09854a0bf2640c15b028d2b064b389691dc52a5e14482ae94ef0a741404a6980122a5a240c167018d045e0048a69081201dc08b848107360bec15388aa8903002408b8a69081201dc4d08971115629fc153858105f601a4402816703ca0ce208bc409115a00242048a77092226845608f0f14d222ac6588581100a0aac19c80c7022e283c2404a77801210244d08ac1073e27e453b88aa958310246338ac10921319e20481631159316e44789c2959f058c0d44a6994d22b061cf8480953f05740a44a699342102453482f705ea22ac00480050ff22b640b388ac94d300242048a69092129de6588a7695371c5c3b34a97900e204455e89c4951f0ccc19b83a303d52a1e351860b1be929fe3f78a7b9fc2270a53bc889138529ce0048f9094df1a8c3794a6b8bda163c2f541cd83a2073462d4a67898a14da52fc0d9020d296e31d8ec294b320d44624a518d5a362a4a8c6990bd1))))) (q (q (q (ReplayFast.packedGroup 6 0xff601083fca16b0ab41558338a16703141ce8ad8a16300843cd85370a6618fc02450af804231543ea50ad8bfe181c31b80f2a15700842018401079601a463785510ce13d3e01080131e9d42a60108f910ff236ba580c02106b61d8c5808760a14f168c2e8867512a619b4852c15d0301428e4458b929cd7062c73550a189b216bc2884ae191061d8c570909f85a608727bbcf770bd942761878015197e0e3c04e8ab499ef22f46da874c8f0b20443c28cf6a137235483cc423117941be010800f002629fa833c7d90fa60b3c1405059804200440078013134d41563e990550fad37be20b836f1bdd415638f82cd0501412e010868d0d1e3e4478750278042409c4544f2f80423cba7e9c0210ff236bc4ad4fc3875222827dcce3316e1387e505891d0c261a8c67645ef83fe1dec3a7455989b6186c4c7812b9c3e17ba05bc59f094a156204dcc6311ca02dc095809a99b71e7c66d4fa981de0d7a7d0c1d91d45277e189831113bd367642088ca830306046ce4f6383163d8a7cfc78f0ec13dce3c987609ec7060c3374f53827e0f7a79bc81b16e93cce228844f15dd3cc602386449e57110c2208aee8b87008443c887705ea170c5048cf3116139c61d68e709e2f064c7534efb903641fa77bc55709f13bce2b9855a9d67182c34c86f29d570d8c6b34ea186c60ddc5a24de3830e114a6e8c6750cda05740a34d9d814a051a6c7c77f0976187c6c7476d8eda1dac5e94d6b8042003c6fb4d5d97c235564498b729a172ddc7e98b72996f1d2c3b7876b16b515be2cb856f0b9532760c68e4e98bb083c1ab4465817a0de42324b219c9e011c0d5815f023d2c762278b1296331b5458ac83b11852c4e41e88c4961f182c3b584db097616e47bb8cec96170b544234b05858e0972580c187193d2bf6023825c95f30b4c038c02100e12bd622f8fc28a971c742a54ac986da317254dc79115351b8e31786e2909f234c77d4845861e2b22421c84300fe21120cecec103391f2642787c893af189c7b941cd8c2e275a011c02303992bce01a8fb895d700cc77b4ae79012419a2a5c54b20a92a8646b8f5280db021c0364a9b9eb63cca371c3850dc52a4646d8fa894ef235c7b14a578c3e3bca513c4991d6516862d485a093432204755498f8ee630ca4aec81b116d23ce38d8ea08ea71c7c82545f3906a2a6a2c9c1711e6d15ae1658f308ad3167c83c4471836e29da233c0a51f410f2638b8f9e863f0084008800f0026271218ec0210022003c0098a2685bf2a44049c021001e004c0088abc81232d741098c2280e700844c7407180223c5a037c3991ef50086039807100de00846ae408f87f222b2010cde3011e0244575802105be0dac57940219bc6023c6f1831d1aaa2c3c0108afd08e22c1418f8f7b01250c7e58283a501272b9c6aa8b0f16020f24579831f01262c2c038806f1b3a2c6446f8467164222b41f183ff10de2bd446384170d2e275a233c0d903361a8c2338f3a88e33554587802115fa0f1e3d38cfc863f008457e8d55161e024c585856b163a2c043058623160a2b9c1d28dc2863b378c16fcd55161e008457e87a7044f0e3c44f41c3802a077c686416f925e249c08585930469020e23886f880b70c44443402180421d4c6f140219bc60f246aa8b0f00421ccc44f88ad004201cc6aa8b0f0e66140402d807100de2c0418f900280b3218402bc95d113100866f180931616016c6aa8b0f00421cec4798b190b72374458a87dd0e7e020c0e18b0500e201cc0b78b13108e1dcc02b8059044e26840ef831c80b3016c461889d115a227c2f983291939015e58281c31aaa2c3c02d805900ae02440ec89a1044e221c4568e6f078e2312113cb191012024c585807100de01cc5908d0b10c2286c50c8a11135a1f0c6c5853f0d2e1a7482c416f960201c403780732006016c6aa8b0f00421cec4798b190fba1cfc0e48083160a024c5858dfd196e2bac57c878b05d235d450e8927011a2b9c0a9c63908dd023601f83810471020e0108501012617946f1831d20de2272010cd6b163a1da40468b051aaa2c3c3d08b190f522bac3c88b1300422c8426d80931616184c02d807100e6020c3a08dd1162a211c40488c30d2e3882041cd55161e1cd43a9402189b6024c58585b90c262a840418a5711a61a8c408904313de28644d881530df221a443085110a160b7c17482e50ad200fc1138c630ea2008463e816f148e22f277dc6a31b1537466aa87ef161d367e3098cec811b023458c8d55161e1e846f14d95860603ac1c6835a91e735543fc8b0e811b1da46aa8b0f1ad62c743d48791160202344cc89f3143a23cc6ca4d5d9b3e2bba479cb1315d635545878093161601c477d8af31aba0c0c1c78dd11b4e077c10f800b06ae23cc20a833307c632dc57c88df1dd93bee0498b0b1602187c2dc8d9915ce023c1b8809316162a840418a5711be0ba40cd8cf510d2354c37d829710262054781408d9ad62c746aa8b0f0f522bac18e808d1aba0dac0474d5d95d617947958381011d02363b48d6b163a355458787a90f22179418e8d4d12f6249c497809316162c0430f8b1315d616e40468af31e560c0c1c78dd1007e3c4c25b84b31b4e07240ef8239046a002c17281f9019a35740844da7860634346d18015001502366aa8b0f0f522bac0468ae7007e369c047ccb715f1) (q (ReplayFast.packedGroup 6 0x1fc22951d198d6127c03c51cf86060cd279bcf3716e547363658013001e3a6a8e5c49d09f1472605280f48a5314a42bb85c69cb73a6c72d51c78f3a3fea8e2c00f0035470e30f8beca38300e400551bf83fe31828dec8cf181d32e61818cb8a37730bc60988d9186146e633691b78bae176403c51b592de46ce447888b1835464604f9190a363175c2ec8076a35f146424e84c88ab303642ac51ad8bee13e28d5c2e9177146a613c81c6a34f112c2268010a34b2d5460a8c17171625746da8ee6a3472f8c5c18bb117be2f945f08b4d101641fa8d0c8b9116e45c44089172a33f3e441f18fc7111a46764498be6a337224c5cd519985aa0b343ea5197968a439c59351958316060c338519388a2113c008519182b2051a8c7cb7316d62dbc5bd8b7716ce387c8c646198c322f545fb86131821334e5fc8c2519a62f5a8c6cb7316d62dd44c78b66a3172d5c5d28bbb1da62dca08fc11f0242057c064518991262de28c3cc0b174a2eec5b98f61167146164498b76a17742ec5a951838ba217fa8c0cbe311ea2f828bfc40507120cc28bec88b17c545ee36886709af3305c5f78c151af22f321bdc37b113145e6618917791162fa2872c3a321c945d61d18330a2b345645f7517398161a8c5f85171985e2fd43518c0ea2df1c6c443516d984a2eec6058bf116ae307c59c884f22d73b64873516997ea459e6178c21184e45848b2c81b1c41458e6178c2111ea309a8b0cc2109b62f4a8afcc1d11222dea8aecc1317d2182c5fc515b97ca222c61651598d4630228abd15722b22cbc30b8bdca2b3182c3088b34a2af2fb45ec86231661455660c9153911e2f928a8c88b16d1453e201806894d3149c4e2c577098d0f26534881110160f244e2514d98f60d0a8a5cfe715dd3d4e1fe8f52988b175c6225149885210ac6254f9983ca0e6c19c4d3f9f3234fa8a3c8810e1e180c30085a510a51b160fe881f0e991b0636286c1052700441494a8b860a2a2a8a2c069080a43da30ac6990c2a17a28a1c835119545064438307061200f289fc8830669447e387820d223d44f6387875f0ece1e5410e513b8e1e1e540ec850280af1e1c1c182e900ad273e6bf89b710c2273c285513983c20ce2020c1990336010202bc8db0c56015c6ba51378e1e1e543b04ec5825e3b12776c8db07063bb289acd450a6d436638790d89cd7061418583e11cd60a7c14151339122270a898c30d00e944be41988c4a25b113c2288012a19f1e7c867512b8d8e230a894c30d04161d1a893c45101da0d7a867c83f219d449627a803ca24718a43128b2c8e8f11443a35121872a012c08e44fd8e1e13f288fc7950ec510f6078843d06bd444e27b843d0876444a701ccd912112c066f386f893d33a742ae439184260e443cc8b011c050b8e163887a8527003c00989e884730a4c17182389e7f065479f511d81de1754303511b887a01cc1818389087635ac1ad51138022444a88cc18d0215445e5e188db185d44562ab90669b430c0c1c58da0a22713d427b800f007944460b081a69473004c0078011147143d6181838b21e9443e46e831ca21b18bc3c48e3721cd442e12e825b05460bf2884c30307163172883c71b0e3200e2882cd0d2207031c03181ea92b30e1c01f89591131440615182fa8b33166427c50ff83be0cd287ec21b089e0d5a71bcd2711310b0e22488ca82931604161848d0912058c1d5806905420f741ec8e3702f20c4c344814885871604153806902ba3d5c1ed82c306220bec3f68282a1f70ea4244848b05e6058c03450f98fae1f4c0e28280a1ef031419950f584260d6a202c407080a01a2879c66f0cda04fc2a88068a1e30cfc452863f0f6d43be1cc8397009139a62008e689f4b0e2c181904486eb0dd4595836f164d0dd61c2837516fd07365fb8b3f180a30b45e08bab1726304420b869911be0732386c70d1f4a1c12876cfe5041600ea875c29f050943a63cd889ea1cf237c87348f5903623d46b850e785d23e22872c1d706611ff645688a90ffa3e42766c7611d9a1d8a871c0490a6909ee13d8010a1c322140ed840f066d437e3b387610f2613e286ec8411189436e10c820b0f7543663c982dea1af22bc86ac403080201a27c2c8ad1152100c658429385263e12869c36b03ee348a818cc110cf23012010c021206141160109044a0930084824504180424102816c021205940a60109028a08f00848234a73804229ca004c02100113e460108f909bef00846fb4cb1804232c23f9c0210fe53c3e0108f0e92b700844ad4cc78042331a79ec0211e7933ae0108cea881b00842064c69804231a2008c0210021003e010800e802700840094a0980422822002c02100092a060108a809a0300846804d3f804234fa698c0211a6133ce0108cf29a0700846814c6f804231ba653c021194d1fee01087fa8093008402440458042011264fc021193d01a6010806898ab008462a4c6d804231b2868c3df07b2060c54f50cf89de1d92866c02100e2003c0098011007a1d92865c7ed0fad432634c8cec824f24240938914a18f1c4c38a89f8a18b00847c888ab21870aac19b4f4d8042004c7a64d5f80421b443698d5ea1831a5c46350bf804207947d5873f0afe411285ecc2f08462efa85dcb8903fe302a85cc423068928c6408877314611726383870b0af2172285bc5d501e5) (ReplayFast.packedGroup 6 0x3a4e749925b174d16865d592230b4124964928baca4c32eac8ec841d1781497e5d2841d177549762118b96a4b31afc92c8670a4b7362c5d4525982f21c2292bc1571c6100a62aa8028a4ab1a8c5ce4f279e4e2efa929c30307160cc2928c15b1c61493e60588211795381e5b38b6f1c0e2dca926cbf11b362ce2774cbf31b362cea148c8690522218230ecb2f169a3ba45d8460f8c1e2fdc5f38611167d183e3078bd90c3a2cba925c00f027a09c403443b18762046a924cb9d170a2ecc20b8fc4a48f2e046768b8ca48b2f845ec8bdd1b3e2f12921cc0d18c2302a920c8851d4646c26edcbe11706376c5a651e38186478a91fcec1161148f68cd8b62a4772efc20b8b90a46b48d45c151aba3562d5291cd1b317cd2af604988f3157948de04e8038a46b105c5d852338fa60b3c3ec5231974631445c551c9a26220445c88e8d175144c65d28e8d171909c641e82710fa905060a080749bef0c3c89843959bee083c1ab835f072a4722917cb9708462df2783cf07077d48b638f827b0fa909d638f82750fb1489e33692270ce548ae8c883369feb22141af8357071a3fd2914c42d1705489e0c291909bef003c6fb807106bd48966088b3f0c462f9a911c42d1725486e5d1841d177147fe40d8dfaa3f32e9c20e8bbc87ab003c0a341ed882e2ee2091c8a9024647e42eb849f09460f548d781ed0e6e280490d8c6f23fe398422d521fa43a22dc6da921ea43b4874408880b183d487e45b8a471afe21a46108bd310422fd290ecc211036309a8ffc40123fd07b609191f907aa175c8d784a3093e487c454857d099a1ec42eb921b18de2804730840108b647fc0f68886a437175c90e921aa443349445441ed860a07b290fc123115214a48da51ff859a0b1c15743d58946127c2eb87d9233231241ea8675031647fa90ec44b0da2004a90dc67507a6221a90cc2770fb146be0c591ae83db0c440f651cd860a47328fcc8a923f2048a903d19904ee1f543ec8555109547e62948d24a3e3061c6b545a1986230a45ae8c23185a47c45c9452998de100479e445d860a221a091c8a90afa11743958737024646642d08f790a5147765bd8b7716e62d9c8ee8b6a8b43006417185a10316004a294c8a90a52048a7b5c65d0fa616a44254529a096454222acd3721cd0d5619883390612031a171c5d705c50d2e008834b1e990c564438e85061201d2171c0170aae47e2091c45d0e5622a42588123240e1274260831505c60d54344818b0a510d563d487a10316196c34b8677082a1b2c35c801306aa115430486391c5210ec7b59215a42a485c60788d5176d485e46988d7177d48566098c2f11be2f0a7b5c769242622e45228a491a9a379c7b58bc517ba2f948c2ceff165d3dae8c2889316862d9c5b78f6b1649484e5f4920f91262dea171c31508ba048c0c588a905c61a24294c6dd00fe340422c42e3862a117490384c10246062c45486970e6e15f433b84150d961ae40098529059a0b1c6378455055e10ec7c882e3241e46ec9088c2d11a63042908c8d1119a2efa907cdbd17ce30c45ea8c2d182222e4906c9731b51482e6809204a413062c365807300260b543b3431588ba481c00c8017024622a432d872b0da2221c89680090629481e454845d0e6e1cac2be8f79240300248a844559a0211528fdc30706123a6a091c8a90246005c2eb849f23f146365f1918d17d1467e19b8331071a031a8c6c95d17c145fe0b38169066d3ede1c591ce8a5f46345bb437b880a3e62091c45d0e6e1cac454857d082a1da46978fb71ef214bc28c87930f561e8c0918689230634041bd51519b7a43868c48be69b7b22348a8437b986e48140049179234229145258d2b11f60dec5d58b5d185a2f047698b7898830c0c8bf460f8c52183c59841238afa3de433b84b1230631bc3448c370246340490290e1016231045f38c2916ba308c5c98c2d0bc636f48df50e1a40a30dc8cf85d921c23106620888b14662f8c5f28be1169a2e0c63e91bea33f46bc22982cd058e467c15741238d121a3c637857d08a210fc22781ab23f622142ec9205024603240638f91071a0cc2091c41502464802902d2031116304461688df1781480e5f28bdd11be2ec2900d20121c32f9c4fc90e1231148064458be517ba2d345978bb1221b0e1488651fd871a473a8fdd1fb23fa221a8ffc5a900250b8e16a82e2a3fb0c341878078a3f746bc635800f23f347cc33a51af80fa060c635867488bb22a42be8d45235e349483484cd002e175c29591f30d1219d40c591f9236a0d5436e807f08b2258422e43558c06221c1aa80a711e211528fcc5d70032005c368912d23ef22ac8facf911c3547ce0ae8183028d47361fe8336a0ab17448e64d279a4e3bb2757c2d51d5e41528f8d1bf23df36d44ae51ed98f2474433650658bb241928f5c6070bfe18e4233504d974a41345a34feb9fd628e28f4c849012547868f08be89e833d045bd51e78ae2127c2634fc5970a3f145a751e5981e302c6068b89237e2d4a8f1c405066d47865eb860d17f1477e5f48bc517ca2f645f091dd89b628c27a4cc2b17ae30bc5fc8f491849476e1818da306b547666188c2917aa2fdc611895d09b636d46bb4a5d800229722accbe317b22e0c5e28be1165e15645f251d797662ebc5dd898f177d47561f283c0824704741a88122a3a7))) (q (ReplayFast.packedGroup 6 0x77c4fc451985520f7217fc7130e2a00e2157cc231aee30a2144d2cb0afa048c25192008257175c00981430ce9048e0958123118e0abc675812b259615f414484cd0996175c3d892db1a8a19d4344868f002e41a409187690a320bfc0c0814700fa4a747dc8ce5152e223c77d8be8952f4a6460e42ffa59615f414484cd0996175c15792db0d12146467587b11a8a31bc834876924322804443830522bd0abe8da82898256048c46392cb0d124b7c94484c10256175c24e8a970d1e127c33a81810c0e15f496d8ceb0f52005c0a3807b05fe006403e8c6f0e6e1cac33b84b10a324a7414482af1f22463c909921d1c0e224c5ee86a317b12a5e0958123118e4b2c34492df25121304971857d0e561cdc00c849f18de005c34785d7025619d40a3807d00f62a5c9318c5f053e22aa931d2bd0e561da49728e291b7a498a972c0091c35467e7c8919ea5c74b2c96f9289093e1a3c2eb812b0cea060424e8606952f340c67987bb253a0bcc54b52dd9d2a2492499cba7175a2e945cb893316f90ec602583b0a5372d3c5f88dbb170949f644286631f5d47d603b8846a2c72f742dc8bc4869701d41a55121969a07fc5c143fda39a0c1414e83fc9fb32f443158c0c9f9700f401c86048a5719d49668faf06264742095d2cb0afa4804251852b0d9a04aa251c7910f361332095d2cb0afa480496d84a3024614ac7ec812b19d60024901922122aa237c32dc89316c904ae29586d10da6048c96584a32402231457c88071fb215f496d865f0cb61a5c3b4872b0e6e1e9c7bc8edd002e0064009883d18de1a3c67580091156322c7e59203019247d48b191812242033493e88df17662ebc0958bbaa4fb2fb45e5812b181544861ae889b2242488446f8bb3175e2cac5738bbaa443224c5b75181981a237c5de5163a4422fd2295d20109464b2c2be92db0d121466675921489474804965865f0cba196c34b857d02461da496e84a30d9a1b2c36791810a5614643d387b10f36180c8348d6b253a49f46758e3b1f720c0c8b1929b248949f66458c6ea303128c36786cb0d9a1ae490092dd2596197c32e865b0d2e15f433b81230ed21334263872b0f221ea4009929d009631bc3478ceb19163f2c8c08e291b9e484c9598a491bce3d248c2889316de2d9c77f8b24a30b2f748c28bc4a303458c8c09245984a2d7c6158bc3172a2eb48df8c7f0a3d46068b191e1148a29244bd8db31bce4b648f28da9169a2f845c181ff2301458e5ad8c21172207fc8b144a3a5ba480496586970cee048c25884a31fb231bc67580091156231414f880724fa317c96a8e071f7138264478c189c0f1da43d487a71dba3824703924511264b867f18b729c0f3b7491089dd126e26dc63e89f31c0e475c92788931f7e2f12704cbf517b22fb45e38b4f176636a42dc82e91c1227d2095c82109b604aa910cc2122c23882251c4a300123ee66c98fb889474b2c3448c6f2442128c00c8e8925ba480434b857d0ed21cdc3c887a90f4e3dac70f921d25be0a2445a8a45126e340417f82af1f22463c4499244a5bf14a496552dda4024b2c2be92db8f421eb426652d997322d2c5e78b810a3e2eba96bc2cf05961d9a96ac6d10da6437400951bd919a46f2969c8d9177d4b460c98c4a9917100464552cf8606467a966c31104e60f82965d221002e175c24f84a3259322bc3398945110e0f346404fdf891a3f7c46252c78d961b3c00952c58b5221228ebd1d717794b0e5e68bdf0c4e2cda915cc8124554b065e2862b17b94afe5c18d57165d07b60f68ba2a3f347e445a5211985a23545e05117a422445a95ed2bd18622f0446b8c10a57b4af446888cf176d4af660988dd17854aee26d860d1c410ff61fe83d8a3c322e48f08d8b217918963128bcaa5730dbc1b98b48a3c32ef42868b8e9e932ddc4498be49c3f47847a44d7997de2f3460e8d791c3e302295bcc1f18562f445f98c0d243a4ad670f88209c870c4472143cf879e1f62951c31125454ace90e88b4a5632e3c2118bbca55f050c1f052ad8626221a728cd8b10163942955c5a50b521d9a954c311254d457e8af91a3111e46928b6cc2518424a948b652a780ee01e403a91e8a17b42f45c852a59776108c5c65247a48e2e1286bc4c521ad4a8e13f83e0a34b2e2c5dc8423234946a6182871b03ae08348d44efb97c22d345d88be31df62e0a950c1430d7e19c27bbc4db1eed46a68d48010a53f1d4c03c929d8fa648cc4255221a512488294dd1a3111e4a6690d91a4a52f2d4c5db8ebd17114a5660e9293911e2fa2744c07f1d114a46408907ea51f086c1ab528da46e002a945cb8b085a4692944d2010f4e4a1e69788a8a50b2eb46128c2f16be2f0c75e8b94a5072d0c6dd8b60a5032d0c5b2851f16c1374e5de8b8f183e3af45ac4029a46600a46e9527f8c7a283a93ed201115222ac2be8d2518de0aa43958f78a4f70c0c1c791cf110e06ec55a527997a246fc5a552779776105c5c651c3911e2e6a76ecedd178e470c5ec5275866e0cc41d280c6a4db103c936527391fe2054488526ba11649aa938c8fb1da549be44291fa8a3f07fc28f526d860638a42ec919ea4d7222c5a652698ba21ae43365267883a3bb2932cf6d1e4e22d28ffcc0b174247fc5db5263a4c230c2911cb99083a2eba8fcc8b9244647e292dc0711ad60d72911c81b24bd) (q (ReplayFast.packedGroup 6 0x5b403652718a3e2e4a934c451089e4b9c7a640859622021457d52118022004c4e151f18d9a47c49085267a4c22f32436c68910d947c62e891791eaa4b9c463883323e1498660a8ced17dd49565d28b9d19da2e62913cbe117b220845e24d7b87aa004c6bd486d918621b445452118ba21b348bc92e7118e20cc48c91ff8d9a061c0c186751eaa457a8fdc44b18d201da8ecc5c710f545e636688c299830cdc06283b29427175c5094c6d889a469c009800f1451267e66083b292bb267c4ae462f98aa1a3c63688ac8c5318bc3148bdc9e9f09dc3974425884a3a9a12ac39b08121a3463781e105e609546208331060e088c16884888f9b04fc3e68f4ea29f0e6c2048c6f0d1e0d560f08354a24749548ff511d882a414277cc5d106063be46ca8eeb0d961b3c039504ba096409a876c5d70bb243b288bc27f038d38fe0af816106651a1e71f91fa8b7f1a1c2df8704a22b0b341ed4d898cda362433850f384de0f6250bc013142d09561cd81e104a9428e6d592ac8117022c04386faa11b0c34846509196c63db45b240858116021458184db0a21413610780709fb301e42ad4f5380321c7488a47538aa21d4a7a7c3051ea601a2083c0bb020d31a638f831118d1208e41184e10e95396e043808908f536060078f4e990f16243a549c1938239a48a74c599f2222ba554c2a505f127061ed83d9027e2702509c71d1551270613b80688a4303bc290911c92db31bc8794565853a4242027c04f2369151e066810a88d7448c597863117890cd66108d71184d013e0279178824f049c19a404f809e340495e8c99222e4842027c1230aca242402787110fde1d042a38c23185a204496f8b5d12da11ac870496d975630b45e08f3d1bf610740938a4b24e22de22d0c1e51b79151e091804f0fde1c443a08909055d11ae204833583ce31bc7ac42af9e7a36f4093c2a90fde1c440ef8f910aa2419a027c335009e049c2d090e0824f0cd46148909175615946168c23009e0cec90e8769178210746fd8a451486291c5258db312ce35fc47d82af1ae207cc0938b79060611ac3d581e523b23edc2e892f1190e33bc389923688d72f04616876916ba0ba443187dd1e7a3e44103c68d1151049e58d8adf15321da48ea83e51da60efc5ae82b9036209943d5820717aa11ac2da84d9024d0cd60278909024636f418185a10a8e0e2c0f2833524a610447c88cb10d1a1d0444087130e2a489c91b854d048e33bc7b180728b430c0c1c4840906621cd40f38c6f115d151e2a38a4b11f615944848f3d07c6222c5a68be51736499c5d845479212159490e888b173637ec5d8404f8aca487448481230ed2013c6118c2d175616846148b93085a1eac6288bd523b229145218a4712f636cc4b38a111afe0abc3a68e470b6a135426c820512da151c3ee8cb119521f0c34785b90a7e49a4608454783ca30b458d8adf153219243a090c7012a23a44e085470f861f8c09383c107c63cf24b6cbab16362a645bc896d1a022f024b6d1d51d5605c404c8c7a809f159448481230ed236f44b687ab009e32c42088f3c9267458c430404f83ca1d0444189330736013a499c1e50e821c54389921d12662914521897b1b66259c79e83e311162f843a5874d11162e6c5e28b8317622bfc53c8a291b02135426c836f217202540b88c7a92db159490e89090ed2222c5cd8b83169a2f844b68db51b7525b690e8c5121462e0a499cd35126524262948cb108063cf2345c07d0d7e31c230cca13148d159609187f90a5245442b287110e82079c0ef8c6f20ce3d642a88f908acb454464c87f90a52340c3d187a50ed215944458be10d161864484881b17c524263b487a50f46340c4848c990ff2048c826889906c233140f392da92132d1c5cb92eb21151a2e72d868b10362d645c78bbd1fb24ae428f8c5911311a2e69a8a451b6644843a64565a2a232643fc85291a061e8c3d281230ed22a6456f8b1b18462eac5ae8bd5178230a46089261083a206c4ae8a451492292c493897b1b66379c47d851f055e35c47c38b9309aa07cc181861925da25b46ca8e0706c21a5c59f8095007e2a840cd88e904720fa42b289088c331a2c30c504d946628ac63e89ad1bf647e45db86970d4625b45d94e5ba09a36d44994c998ff24b2a345c6090ba24bc43458c99228e1c4c38a80ef1cb533161818741066a1c4c38a928c92db17449788cc512d94bce06283389eab181c290c5210c01326635c868b8c1217448c18f550c0215a464c866d0cea1a2c0c052f18ba238a2977c0b315d53df60fe8f7ca5db0c0c2e88e290e261c54396928d227d4bae51589ad146631f45cc8ba5174e206c6bb8821116a133c5ce86970ba225b471441238e66048a85ec8b9116a42f440892a4a5d3487445b52e78da23212972c3d30aa619d2971c40118dd14a629488a8a5bf078c96dcc6f11514b2e34488a8888f111c2228010a0fb07fc83e8ee6a5830c441f082d702860042397c3130e5d4a6684781e718dd4a262eb8557095e1f4c2d3929c8e0f175c337866d027e153c03444e789ce01e2298c7090a621c1a28cca530a3207a28a2c39d22893d360078f4ca4c722141f0515f8ad2181a48cc0131ad624624b6d11d22bd0bb6488896d05d948062a980128c4b4b043108624a2bf0bfc3034efb9a3a0f7c16682829c0f431c44387410bae) (ReplayFast.packedGroup 6 0x33e4204897118de43c4050c2ab216a02841984335a096051c99987b72522482c751921522d60cd2751c303028e0e3c99987b70ba238ec7518f55055e06ec2569228a2d74ccc99292910ed245ac99990f0a6772f8c5f98f3b181945ae8b58b9d175a2e8c5a38ba1174e2e5c35182e90fbe39428b5d33926764cf460e921b18122cdc8b58dfaa67b4a4c20e933d181a39f63ef8e7ca67b10746fd8a47149635fc47d8d8d21ce1f7c59d533997723e8e4478bb0866b051c948830320964ccc3db8769175230bc5df8c27243a37ec5228db3066a35dc0f984cf197e42747d181872672174431a85fea67343c407a529186060e3c67589710b0241141558c6e99ef33dc5d68ba3168e2df49488b9699ef4cdc3b48cf726724cee5a6888f16a94ce699a888f17d24a445c153379812304c5a98b8925222eda99acc1d22b22e2c0ff8e9586d636e267bcbc317662dfc5a48f271d2a1a8c0ff8cf6a667215463787fca6631ea41c7930d1c51028605080c6a0e710548394fc5a53631fc7e24a4194823fca997cd6b001e047a8ffc5d123fd4cb62e8866f0cda15a48f5532b9832204460e43d59b660f5494d4e838e2a3a0a6bdc07500f201dc6bd5329918e230c8e98b0aa64f48c460e5325a43a2024615530d8e5a1ca466251c58022471297dcb8322c632a21ddc3bb0e954bd665f8ce503e610548f78c60a2cf3b745fa917122cd4b4e18381c2a5131c443a0928903ce077c833855525a646c46ff8076a5a7212c965522b9b6620845ec4ea3871e3a8a8ffc8c71c0e230c8ff8b1905aa2462914d2371569484625d8bd6a41718ec68351d988a22be46b58cbea1c7003c90850a58c7a25da30dc60d0c362cba79bc1b50075255e26d895690db174443686009e070e3c742830324f6221c005871d246d3a8e7a28da69c6348a45cd486d8bfe15a415747b99e6e2dea3d9cbe310362fa21eac97b1b66208496c415797622f145c192f51699051e027814707aa244c2d0868902ae1ecc3dac7ef1151168648985a1185a304446f8f2f178116864898ea31e5e38c21eac147009e16841ea930b24161ed21eac3d50f4646d21eac04f10da16843dc81231e7a1fe410388a9190a1a3c1ea8c6e8b4316843d591b49d47236c46e8c0e9c634b4c5db45a1828e013c2d0930b24161eca703ce071185081e40082068b431e948da4529990a3d32157c66d214a19d20a3c2af0b4230a48da8529185a013c3b4930b1a0230445e08147044a1eac5ea930d17ce1984703ce351616231a330c61f0b72308c4048b1b15be2a645fb882109b6282c6d98e2104d6379c50e86a50d42144443485b5052201041708f030df5051e15791b5009e14a42d081230ed21eec5ae8661261a47648538be716ba34045e0930b175630a46168ea3028e2c2c57c889316f238a418190c7014a0d7a0a3cbe70b4e168c2ce866d0cea438c3478181028e38c400a800b071a4622330c529055e30b48da804f1a022f042d08bab1852048c3b48881110a17642eb89f917ce4c7c33088cb1d464c1c142889316f2077c70381c710020d3c8224ea398462e4c9388c7f237d19868da81231102175c15785d913f24c7c6378be7110a340429485a1214e198491591888cc3429c091931f18de211c751873503be22bc4ed8c8118e116868da8123055e2eac2948c2d1846013c38887ef1a0239ec3a08bc1024e2de41f285a116ba294c75e87d5172620f46e28f4c8b431c443f7874125f607646378f5313f2419c2ec85510b4109d663786610fee09d2991ccaf13294c866508a18a63b11042218f4c855f14a415791b502464c74440930d214e47d498f8c6f1b7a48ac0ef9241108d4c7e40181dd0e814c766638529055e46d4091930d214e31bc34688031b7a079c207874111061c4c19b9319232219d298dc65b17614c662d1855aa62f308498acbbf1722147c5ad5313983e2ef45c7851f16b14c46606819b16753ede0f28fb6a61f00643898e1aa61b230c027530b8d12230c853930d0bb235f44638c8126162c2a986c689198d4c2e2d18670a3eb17642eb91b723e94c265f8880917e9474e03e91d2a60f113c465453180fa005c2a981470ce90abe29485310f6a1fbc3888123055e1d022d0cf590cde0aa40ad80688a6346d409187ef0e2216843a041578d1214c4461883b107a055c982c6710f971f2c4545303a07a2e0a551c88118de19845515301863a105c80e52ff871a03d2915c5d9110a168c8db867103be48aa97ec5a70b4612bc03c50a780fa01ec42341418cea09d40a04e7b907639ea71ac5a7214d02960528e350cea15cc33750e38c8a438a97dc1e31e294be6441872d06614b2e38892caa49748b49258076a3b3476446352f789be320a8ecc2d50ba247fc7aa8c9f214e35aa123d25b01ce0c0c1234e8f8736075c19c45c780ca16046c44529a36a14a474791b50f46013c2e386d10d7a357c41987f9115222ac637868d054a4762938d27118454bd626d92f18a3e31fc2f745298ff214a2747d1b50ff222a44558c6f081e36f22e3d1b50f46048c02787f91932244c45488ab190a31bc346868f07ab0a9415485c70e8221ec44087131066231c6bd855b1d1d055e0bc815707a94bb60be8452a5d715cc33a52dfa2420d0c5c152db8e224664965c7d508e21d0295cd02918de1ffc81550cb859a432c32e9076a51b)))) (q (q (ReplayFast.packedGroup 6 0x2014647857f0af6362403e84ff1e96276c1d283a320813d2e1d583a920812a5e0a0855b028e1a343478c6f152e340479e8cc5196248541f182a912b61d0c389889f113a34bc1b086350c7e14c496e8ed9112648845b98b2516ca2dec9ac8b74952f051c54b833f1f7139de4478c1c952f156c0a081471f72360c7519215123239dc44e863519aa223c54b4e77923245b4534c88f17722d5499a8c189233468c5f4455b828e22742ad87cf9e7a1fe48fb88a90e2631bc15482a51c1a29a443f455ba6663ee2298cb9b17422e745cb8bad16522a1c5be447f96de2d9446b8b7a8283051c44f855b0282412c1cf838f265105060a08fe7118e230c0a08451193e051c44f90ef072e3ae4661889d0ab624649858b0b0c8616742d185370a623cf4103903307c6229c4ad8f49110219d4092923d08fe480c2dfc8931a0511fe463841508fe224c5b78b2516ca2d0c8738f4b132d14c646185a30b7e1a3c298447f9186231c58585a3082a2f745d88e0516d22cbc7b08f3d040e40cc4cb88a712ce256c8ea88811f0105060a388c3118e0b5423f8f2f08a6060c944868d0d1e31bc1718f0f18aa0a7c0a087cf12b63ee2681d19316ed171e5c18bdd17b22ec45b48b2f1ec234dc73b447f828e22742ad8919113e231c461930b26522c2c8538d0119d60ea41d58d3108fe16742d185c70092190c456853720fa47cc69285d70ce9156e46188c705aa4ccc973855b1e6644b42288fc68ab7340c99981471186231c16a84530306156c4408fb923ef081c3fc895a9c9b223c60b4d7b9c9a2f622add2e71226331c33a8d7b0d1a1a3c83e855b000a006425691f69233230c70388c7163220f448c535b883a4d660cd895ca6af230c46392e7106624629aad3550ef61dcc5ad535597a61dd45a553539712147c5a9535189f6254a9a7c5750e75411e0ef9046a45720443b9922a9ce318fc7384fc597e22fd45a787751f894d365f0815717b10bc60f283a3208e097c12d82f104454d2e8f38f649e2b3c541b68b24a6931f744305347882a3b4a9a2ccf505ce01029a1c1df0a054d068f3933fa46611c43ec5319875a227a237c63f08dd3b665ee8bd917622fa45b48b2f083a29dc76c82b6a61f0e947bd53058e2238a27f3cfe711854ade75386faa3ff474c46551f59656105c593515f9ad22cd27f2c3ad1ef535ee33786750ae6156c6bd930e9ad30db46b44f1586c60d9c59549198ba218d448c8183030e457c33a4d0d860617642eb8fe51e6e3432569c09f02b2031a19ac88f1715051e0a3833515a61e8481986891e2940ce1038f3d118e230c66388a90bae1fbc65893191616056c8bd4f15828e2b4c3d387a1066a47fc76e8f3d198a1ea46808123118e230c403876918de229c1548f1520661d04585932923ea220c2d1833b055e002c1cc8f49256e4c1499ec89317c14c1644992939dba2f145a68bd922c62cbc26d9292a56f2dcc5a18b6b16ce2dbc55c84db0b724a4e01f83ba95a72b4c7dc5289a60a230a0a0c14111021f62942cc0b11be2eea8c9cb6511be2dba83ec8f71af53f9e463845105aa20ec799912d1f8f464c0078fe68a6334942eb85309af7005c2ec93190ce92b4e19a8147118e230c999904b1616168c2df868d10da3e44569825524a64ca2569c147066a4ccc82588c3118e2c2c2d185bf10da43c47519329071e369a2dfc8c7115233fc2df486d8d1a31bc7c882ab11550cd619a886d0d1235f410388a90fde32c42cbc15b02c231c433885970e1121b60a383351a021ea43d387a102461da490a83d50ba221b444d86391e7a081c6628cc707c61a3c63788a705523c54819874111061c4c6bd8d5d1f8e4a145698f49243a4a245d24ad3a42a4a147e38f49264a4a245a38b7d172e2e9c569907ca51334d44498a4b17ba23ec30e4d5d81de002a1eacd010f4248543d487a70ed20f547a48d5d242620448b38b9d168e2e645d08b9709b616e4174921fa086286443451679dba448c8b391c196d6224c5ec51679bf2136c3518a31083a2eda891d0ed17890f563d38d010f4248543d481230ed2070c8e09167248a0f549528b5718162eec76882e9243d0f5690e9215256e0f5452291e11a6a448a8e0c7ef2511331679e82071f21070e3d48123071e0c0c99885d90bae470418181df038643fc66280c5196149666be868919f233cc647857b24b23622876c89316cd38ce31f8976866b0cd47dc4cf797d22f7446b8bb086ab22447194335828e1da48cf90ed19ee0cd43d88355252235e6999904b04aa35e219ac335252143b6876929197c248a64478c14a33f1a246be88a91f2215d42bd92590b8d35e66bc9215233d09561d18ceb12e2453c12a8c6f114a046485a519fa52620448a98b9d17324ad45d05153902248a469a4355828e0e8c3d8932d10da1a343478c6f0c723e441aa50ed828e0cd41d187b126661da4948915319ee412c8cf8689214a43b4663519fa64a35e490a9293233e4cf45ce8b9b17322e843518b0ea67b37ec914ca451b66489e4479226a33f20445d78bb3256a2eda67bd33319ee30628a9c3030ba238ec8258cc71b561a343478c6f03c2467a67bd33322a516fe8ca8d88866b051c99987b720960cd48aa8ea30b7e485467b85d11eaa18d415785ff094a167c0c0c55b00ca1a340c0866e8b7f18ec6be85bf1f213a8e9998ceb073e) (q (ReplayFast.packedGroup 6 0x1a5c3c2919b03e6420a8cdcbb117d210745f2869719ee1e143918f6d148a48ac5e28ec102fe4482448cbdd02821b443698c9d2666480c5f2904b198a2f8c5ef88090fbe22448cd844f21060b4c462519b97622e0c8cd919d0f622d32448cbd9178a458c26d8890a33b1dac6c88a031b75466e91a8bb1067e227c59790ef074625ec5a6899921cd432e0ab919ca0ab432c8974e718d121ed26c9c3a91be521f660e87ef1855055e99e919b20aa055c35e86971b261a2445488ad055a0c5c209816102ca478c4498bb117b22fa45f2841d102222fc5228a4b12f636cc47d8f6f169a21f45e28773104121f6738887991da43ba238c7ef1e6a11c43ea447390fa11cc43c4157a67a364c0ab5043801e004c00885c7161e270a589c441162523de33988f71901364e6808d929c9f0e4c21f925a993b003c009904282af466c8f190551126055a0bfc63f008e1ec475686dd031205fc72749e38fde4b6a00fd24d126e27cc4ee89b71afe136c58785b91df62c3433b86811152144437c87dd003e35d22e3c00f002600444f141578d2e0c5c5d88be52406055c5f4841d24ca3b645228a4b245623ec5e28c9d1da618fc1cc8df31699055e5ec8bb10d2e171c6c98f2d22c62f1426d877324ae2d340ab82e91d72048c90f8807101223145f1844f0fde4b2a92bc3ad1c29410e0088a2891231dac40487df10c2410c50c45c797620f945ee831722ae2cbc2e3819b24122d3430e88910eea266c4ce8bdf1afe379c37b867711521f743f78d8d24a320245f15209872e23b432188a091db1ec447651e39b261f3e3d087cf113946863d793188b8f48d42e3510d8af6172a859cea70df141560a0919c803f237c00f4d5d91664682123d109048d1c9631687249a1b1744686472b802a3572176c72b05d939ae1898e6a810f1b3c82a4041810e01023c6c8d9221918c63c68630914f062c4534149829239827e9c7a31fa542a63d190a8880f101c8594a6f91a629ba7b7c8d51edd46fe18491e2a2f313d490451278eea46fa622c84d18893ea618791269a830c3c7d440b7906a45e438b8a5911ce230c36b80b690ab215450487fc9a7f34fc6a08cf2a29b20d446186bd0e2e1b1c462818b016f01cc3b38093059a1f6c8cc8575016d3c6e1a280dd01b6453200fc01f2689367e7c98f1a947b367c51e51e180c649b23e6c7cd00d13f2645991e0948338b4998495786c62902309c61312ad091e1d082468e4b237c3924efb8c3e3f2266ec4e119b935761878d5c85db1c3c986408981120bb2735c883255125661828efa8083007c02046318c622562453c07b1cd5052645381489aa3234c6a850c580ce4312859c063216529be3058a6ea07f0e4c81f4fad860a3eb28ecc2d523b1139e8db84e687fb019c1fe51e380ca478a904c719241144ee00c913a88cb188c2324ae180322b82837c01120dd3ace33c8eb295eb0ed457a4687910a1a1a77cc38d1df149363068ceca3f720f48fd4c458e8a4c92171c2e31889439618390e49ee71c3c7b94fa18e2a3e82864c613219149061da92dc9e2b117c78a523d8e2a4c7a8fbc6bd118532e6440924087130e2465c51ad8b4a46b2360c6c30d8143fe18390fe879b0f34928417982f2495a4efc30513bd40be0bc902e9d0f127c7434021855a008240acc63120a312c40a88e09e6b1fbc79a51f38d4a064c37b4815902a08043a6481f903e08143a65173a4d2231a750c415118d29de5e58baf16ce29dc596414182823a840a38f4b22a7412c7dc512d979a1db48a94f4b8e221fbc39d93410e793a8675091f29d83455c90a92dd1a6a46848b98b8d148a24dc9264ea1a096050269ac81122ae34d4522897b21de3e044088d351492379c522893712f63a84595912d16fd3a864bd8f4b126e36cc4bd88110d463cec76085e9048613847508d69066947ce0a081471f721fbc388873b098a256a8e0c7110fde049c39e51938e86220c4009044a31f22042eb8502a3170e949158f7b1789461e61292450eea2d7a755c89316d532764bd8bb116d22e0c0d7922b1d56353c5e280cd193945b68738b42a2bf224c592512d9ad2036479d8bb6a1df2f645d88b2f1ad22e0a875c575100941f6087800aa083223c5d15033911e2ee27f3c88f18113f1e4478b369f03223c5f74f4ba2be2e22750cb39164e2cdc3b592f70e9936267a48a97a43a156e91e92dd1a6a2914525897b11f6462c0d78893250106be5d88b691d424b7a0adc639114505060a0855b028e14c40d786e7044e3ae444f889d242a0d841cb8d891152331c45688850bb217441f182ad13b6104c0ad92131e9231c403e807f08b203d41af8a9703e62e945d08b9d168e2e9c351877511e9362690a868d0d1e31bc7dc8f3d19620f8c154895b0e861c4c6978635242648f454bced9112648845b98b2516ca4d6c5ba4597883a2572298c689233e35f445482ad24b2276c2cb8412835f05042ad8147152e22a466388ad110222142e883e3113e22743048d891a02081c6628cb102b631c403f91b721d606bc79683ad231e224c9a68b9a835f06bc90a8361075e14c40ec92dd1db2071c8e081f32442483c90e8d350d4629145218a49149624bc4bd893712ce379c47d8a5d06863cec2f483c1077e3b048c38b27171e034c0b8826715e536260a38cc7113a227c45488ad055a175c2e8855b19fe) (ReplayFast.packedGroup 6 0xd6a865c03900760d6a836c6390ba23d1407590810d96214c301402980521c443f790d5225a22ba78dd0cb24313b061d586428fe32bbc3a9c893193900a63a987110fe2154401491b725391d4e3f8875290db3c6c999906d1d82225c00f8f1b060a0ffc45588ad19fe31bc43682a10e5e49d20edc0150d1e31bc0ed9274a3872ec45ef8be517d22f8c73e8b4c923324648d2c88f233546766059337181d466e60a8c19183a2d543ba91a4a32f487445e40ed81da3392836d04b1e353d3e1d187b1221539a62b281eb05521cba3e6c30507fe1f347a78e69007601dc03a803920d91f36637908f0fea1f323fdc06303ce1fea7b5c4db0bdd152e40d877b1dad00a638887f10aa248cc94e80291ed6152c33a8145253d45ae3d483a3217d459e38887ef25321d04144873ca25b31bc13b9219240e432e33283dca0271dcc809485d9dba01bc8ab46eb8cee11dc23d83e30dd6217445750bd9f061bea83ccfaf05050b8620f82e108f53e9e2dc8fa6a0ef0c2c1ab500d8d4641e27d3ccad10d13e5e26f874a90bf07f462544258da61134463437991be0de40cd86f910be11f423d83ef07e2109c2124f1b9f723b0644b8909003d3a8e4318e1708f93a2e10390d49ce31a0c712c1970ded1f9e17387e71ae9375663192d10df1361e1858d869b6f224c5b84d79901216e44c787731ba934d645492e3115509f613e8313028a403268dc557025509f641e827d23f61c7468bc5570fb531b62258c6c98d322e445a8415100e31a2669c71d1c492b1631d8aa491ef18f482d470d9f72340411fc70d047d1ee61b58d228e1b1ee4662870c90f31ea47d5470da5221ee40a086bd0d2e21e49998689115222b48138cff1f2215ec94a921d11ee1c347c048f78d1222b47c88c8f204e050435f838f214a343447b470da48222fc5228937249a223c5e6863b114a1c3243cc1410d7a1a5c5d88bd917d22f7c20e93330d1222a45f2904b0fba23544088f971c263e9c52284db169a25ec5e28e4910f11ee65b281410d7a2dec20e86971f721a2464c8e710f7222fc5228db31e3e14ba3dccb7b0f7241dc7a14a699a0246d2439c1e5208e21ca1eac7ef024e47040918740803f007c8658b79198a0f52448cc6f0cdd21ce12f825b058a088a1eac01f23690d4e0cd836d1ad2358452f401f803e091e12382559a02095475142479a023ee200fd0cb003e2f845b98cc52451007e865801f047f2d8c8e18cc5174505fe3ef919c803f050434b90cb1122466c00f8e89242a21cc123817f16d62fe45d98bf521063db440881f3148a36cc3a687730eea2f1c1368b4e82ff050400f8e8910e6466c74592150d2e0f540bf823f071e420c672821f002a07040de83531a36031408788a3038642bc8b5423f96f62dbc5b28b43083a42448b38fb9149601bc47d90e7164905fe8cd801f02823a2443983d5242a1a5c1cb817f210633940f980cd047e304c5db841d1eda1e145228c09126e3a0430485ea847f033490a86970c1617ac4ee893718fa2914932826d17ae1dcc669417f9d1221cc1cb908d0d2e2dec5b78b65083a4244309860b148a29245b389371bce05fc3d88f3b0bd22c9406684cf03360d741ac86f903e6220c18785ad0f0a2b144da84c10a6e08fc39f43d5a42a2ddc5df8c0f185e339420e82b7019a095e52289371e75091e86588912336007c90a81410d2e091c5b58bf917662fd45c290bd148a25ec28f8b4f04ae345c760817f1af1091e8658891003e466c0a086971a6a091c6098bb71712303c5a990bb1d29091e69a90cb028222448cd801f048e490490a86970c1629a41ea91c11b6e461c85e861319ba29145248a4b12f624dc6d98de711f64b649898f3b0bd248fc12184df20864c3c78d50439692449c5bf4f1b95ae3c6c8cb4db7985e4c546db90bc94d334d486588912336007c5344d35a1960504448919b003e091c69a82578746050474483d503ca411c11182571a120bf419882a711063eaa69ad0cb028222448cd801f048e48547048d351af21dcc8968bd69a6b05fc69a8e76848f490490a869716f62dbc5b28f4316ee2d84309860b1bea2d9c592817f0ab5007e8cd81410d2e1b44369801f208648241238d02a0872dac51c9043243f113c88452098d2e1b44369801f243e091e6629043048e3f9a821ccc520960c0c1c790f11b4e3434436888724f622b46d58165018d091e11388ed24123824123844f2085487e34b86d10da6007c5328aed16de2d945bb8aef0c162c746858b751fc623b47198b43164a1dd41748e2109c2137c7dc8f3d07c62a0c4cc89371b6617ac63080d723c7034c575401f803e340c6628e5f9fce382446f9032803f007c5b58cc51f01007e00f8b6f198a3f9a136c3a31cbd007e1368cc5003e43c4819860b1b5b223c587cb37147a2e2a00fc3a3113e1da43d8801f177e2ebc5878bb8803f182c4478bcd003e3062136c60b15da2abc5b28b7715de2d84158826d168628f45928e4924ae2d9c5878b70947b366c6d88d6884db1dd4174851f06d625f44bf897b19c231f448e899904da28f46a98daca3374ccc3e78fb8a317113c897489182821a5c8658bb116d222447448cf717d23db4522933317ca48ac5e2887323362f7c1ea918b071e0c0c037908319ca411c10f81e51b45462e4bd918b21dd466e744887317ca2ec45f4841d19ee))) (q (ReplayFast.packedGroup 6 0x20e0148141010e1a5c90a886d0ba218e41d6815b1d021da40919295232e0a9490e8a45252236cc29a84cf0c06033410780831fcd083e5ef8be517c62e6c3ef92fa810748548198e09243a465c5228a491bce291c6bf897b20823b3c4478bcd0c3e16e4041901283872ec49448b688247089490a85d11f723a1494a812303773f9c5ee4123a6721da40918be1182a44c46108bcf148a291c524861f097616e46a68d7f1bce1be42898a570fce0102091c7690ba2048c7188bdf17ca2e0c8b18b9b102232a43ee8e130512133c3018a1301ca28a2091ce090f7a1da440890411a32291c5248d7f1bce223c7c98a8917162f3430f85b914ae3fbc65482911dfa1fa2043c02902821a5c43685d10246083c1fe8635010e0ac4187829706060e3c6d381c31c761cac93d81bb22050a5e9098447052e0d845528fb8852f485498d8f49052e2f845f18b2f16d22e6c0cd83e50b2d0a5e90e92151aaa4acc5238a49149635fc6f388fb052e1074449916d16490a5e5368ab7168e2ca43ba82e91b1a439c0cd86231ce221a414b8427884e3a9a187c6350ba203ac1cc815b061e149430143fd841e048c436802902821b3c3658697095218e42fc83fd088b111465f44a9841e012c091802902821a5c436830f07fa0e3c0e187b71145070e1c781c311450ff6105921507fa30945f48bc3182630bc5af8b4117ae2dec622803f0336188c05e9015144a24d41bb810c87fb4c6c1fe8447a4422f721fed2151e920ff45f08be3165e458c5e2819b0c5a49b21fed21d041648549598a47149635fc47d83fd14ee224c80a8b4287fb2e6480a8b46861f3be407583990e56047a107c86d041e18d4187420f872e21b401481410d9e1b2c1fe86390bf2011410787a91f7233bc222c07319c9083e222820f160a0d72222c07122150ff61cb88a0824721b42e881230c6a0c3c01481410d960ff42e887110fde38ec75a929d061a155c74d430f872e37ca091c02910da1744091830f07fb3c0c7dc43db8732056a187c86d0052050436786cb072e0f6c2fc904d06b60d74441830d061e116416682d51a2e01da1edc39710da00a409181410ba2021c1078fb91d0a0c0c6778cd301de432a091c1410d96174498287110fde3d2c71d929d02460c3432e874118e60cd61548f5884174d546108b570f162f3a0e2c4231a7505fe1cb8e14809b19d4779866e805300a490a886d0ba22424851817f252a071448c886d0c6a4a4431c8609009a1a5c8cb8a491bce0cd20e2d2150052242443685d1214605fc31a9295252218e43048843061628040e28cd507b60ff481986970d9617e4105906d11ea07cc1af8447088a4b1c39043fd90da174490e9291111e0ff21edc30b2386381420a83ff24f62b4c1ed43fd99aa2ee46048c1916aa2cdc5e6803f03360e042dc901507762874267892f0a8e181a19ac20b1f460a6c4478bdd17ca2cbc8b1819b24d90a6e60693111dca1be2105cbb91812306460b8b37179a066c2dc926c809b21b431a86390c121744851932d0cee1a343478c6f0416435406384cf0099082e152921d04163e8c717876d0e9634e414d842316410a9619a8b82853730349888ee50df5082e90e8c15177230645c58bcd08461dcc503404d8c7218d402291eb0c0e03cc03d818707ba4b341fe829b009a088c7cd41c58ba228041cb8c5d0416071436586cf0bf201c46c3420b8c6a17ec42984a91b0e082c03c41c5872e31742e88a01061618d430380f11ad607042a684ad21aa01e40e283df0cca331a0e0c66d0b561a342e7417f8052242490a886d0ba224cc0e082a50d2e1b3c0798603099e0de48cd817f243a465c5228a471b6635fc65b8bbb2532307a1bcd215252a48748cb8a451492292c6d98de711f614d4667837917c22f7c2f38be486f348744478c1515122b445dc8c0918322dc459b874b0c460de229ac7690e964a42152c5d10c02486423380f30cea19bc03e8ef2838324cc4848029108621b42e8830b140230ac1528087088a07042fe886d0d9601242e88a011e8a34d488685350afe41a20e0c9a103820d7a836cc0d184e2f4459d872516b113b666a8c091832305c5e68b551b16375c80a42a58ba22804185918309523a6c0e081c51e8a13b422392c107b20a941804f458f6e2272615c86d0ba228044848029242a0e5c451876918ba021c8c184cf09523a6c846841518562f845f48b2117c530ae90a8c2b1ced021e36586cf0022021a62ec30b088a3172615d21d0ba2460c26784a91d36423420a888f140d2c868f78d76940f305460b8a071aed24ce4848029242a21b46158be117622f7c5f28be917c61ecc3ef876b16422e0c8d18423075a46340ad8a470f6235fc4994b21a40e3d14075906d07321b3c5904c2b805224244368e97240e46920bfcc25178630bc5ca8b5f185631140bf529998422d5c3ef8d90a34b48548d24583915e160c86a528986c60d12940cb8b171e1f7c5c8526d8df225cc72240cb82ca032a934cb6116fe2e242328b26a32f465c95291971c8a4ac2932cda924f22f3a92cd2c9115e153c86a52338e7622bc26190d4a4571a3c6378cb103c61cf290cc5d10bfe180425287cd88ce19d2014c86d0ba200a41828e8519a61f32014c0291f71482615581f0949b03ac526520786163d1407583991dd61b2c223800a8c5f18bc69a512d80e6) (q (ReplayFast.packedGroup 6 0x253c80647cd9b1e2f423dacbef183a45642f443d798aa0f5a273c79d18f2139c2eb866d0cde155e25281430aab1d8c57c875e89cf1e7427c8ca30f69056e000870f0f22139c2e8908100b6221c1898039224a1d8c3af815b15c208442d185571091139e00087910e1e1f3403e807f0aea22f42aa84ef21b21674421886d216231e426284e721aa3962421c70f245608348dc455580fe1c3c2aa886d108522f62d1859f0ebd21b63468c6f21aa49f4500905e908731e433685d71e6e463a2bac7610b4e1d8a2aac70f227648ac8db8c790cde19b409f855523a215d23e6c0010f9a18bc3c8870f108631bc2cb927d098239ac44348438fd204fc65890d70e751f3600087910e1e1f34436884322ce1f9a436c0010f221c3c3468c6f24fa28044438597098e472c57048438e1e31e43f4813f19621cf439d923323963cdc3b147e98ce231c42b8934e8fcf1fbc79a934b0e751f3600087910e1e44ec9158c790f6a1c1c40192328f6b13e401d87628edb223c8714223874a32aa0abc675028a0f4c37f888682831ec41d68afc823f0eb408f40018002055c35c81010281055e000889702ae0004111868907fe22b2390c7751b19088e7dc82230001032e06583fc8e1b2ecc5bf8fd116551bfe389871500f1139e27384c100f116ae1898c9284471a242d541d9a216088c0ec8e591a12097a05ec9c71472171c18f8aef203a360406c8611017a0d9c01f81ff1ffd19761828d1d07b204fc0a2856524e917ee83090e28a970954931866e84df0064778425598f209e4137870700ed08fe009800f002228e42e3831f1b02152c4f2415782ae08fc12a870c834b0eac0d288f682bf057c248448f92c210d41c986ff091e41dc162925a8bcf18f474b8f448b9f2f4c46a8bae8b573a2c45645758b2e1cec2ba80688b2f1cfc155873a8ad301ec03e8d1a8ab70eb474041018d1235f469a808f080643542bd8c8f0e121c14950863d034d000643680010d9a04048f893571139151e21c88c6820321b400086cd02821b34461862f118e10942248b0b193e168c0ad40278ba21e0c01383d3020114d69458ba2848f2a245688b0d18c900e601e80390c0d0006123800089770ea470c44a98292023a014c0eb073244b4775400180024ccc014444797424d4c5db402980523ee202dc71500b50ff688a83de86f315e4152c87f10ee0b2417c420fa0d622e20d7c7130e2a28a2078c0f11ad5056e2e891eb0ce9048e0908bc50c462cb2090c61f0c5a2cba043c5d10bfe18042b487cc80531f3c000c029010e00040908123233a056c5d68925184a2f0c6178b9516be2d0422a851e82b700040438123024200a40a08697242a056c5228a4b12f623ec1bc82a5035d048e00080870052048c9098c2f041e461a14bc53b0a7215dc2e541af98162eec92f8b5721ce2ce2091c029010e000490a81410d2e056c522897b198a48547a481231aaa20442ad4121835e04849098be9261e39da090c1af10da18e400080870052050434b921502b629144bd82971f720e94451812106f34c5c5d4412182b6292c47d8a4512f6174409082a590220a941bc888f06690de67188bdf22421e12090cbbb24be2d5c5c68ba506d60ba4767847b019a0634301852502410cd65dc8b8b0a3e2d52152cb97168e2e8c83f8b7c852f48540148141010e06bc000886d0f4e4c3c7a48a970d961c443f78f351c764a740dc81e90cba0cd20d7c86d0c7200040438029035e484c6179187074a228c3db820f8e220f520d7c00110da06bc3db81531f7106be66280870052000490a81410d2e056c522897b25b229246f38f49088e048c0d78da90cee1ed20d7d2151b11048e5f08e31035d0006043802902821a5c90a886d0ba2000431a87b11282048c7a4921302b62914525892f12f636cc47d8447041e26d414b83611145083e014808710da000431a89410246484c0a086cf0d961a5c6e18361041d0a5e14b8d550bce133c30180cd24d20a6e1a28ecf24b9083e223921502b6292c47d8a491bce29147a4820f052f38c45d88b2f16d23d845cd420f841e188c8af420f92f624bc52e8893155e2d8c5b28b2515de2d841078fef03360ac47fc83e72165056e8e4815a841f2d8c5508b2482b7346491788bc82471ec4041c3ad02b50006043802902821a5c04182970c1200040dd802902821a5c0438083052e18240009295242a048c4478be11c622ec45f28b2f22c6204445e819b1ce5048e60a932b1832083c59b4001808a1ea409182b3088e0894000830f241e0894000830f242a3a4c1528a491bce0a6a187cbb1165e0db45c142b38f520e8c43942a5a42a3a4c5238d7f243a01141128f490002355487683610ee6404c72088f4852f020c043886d0052050436786970ba20a5c1528379099e180c07980a71b5638ea152c2251d020d841d1844700033d2490a92131d26292c47d800117622cbc5c18b691736066c6a740019d2629246f38a471afe2914497921d1aaa457c31180011ce248fc14d90ed0ee616e42da901311ea49b414882b303360baa14dc29b17790a5e0148123037600a409180830282021c34b9215252a0a5c5d88be5165e2e0c8b18bc51736066c746862d1ce50a5e14b8bbb226230845e78b390336292430f85b916010a5e70488111f8e188c447820f97722f34918819b0b7239ca091c7a91e95) (ReplayFast.packedGroup 6 0x220408086b90d76123c0cf83dd0f36012c0d280f709960514734800f015e0fdc065432b86560d3c09580010e1e1864499434f800204ac3878933028a1c5c38d888307c20ff4000812b0e1e24cc86a840118de0d3a21bc97b25110f8622d8662869f323c832432b800204ac387871b0e32220c440810107ba0d3c3ad85a5007a433436e81450bfa17dc1fe80af11460cac7dc434f800204ac38b871b0e32220c08083d300fe16a403c8765028a198c22d834f113d0f76000812b0e2e1c6c38c81010d721aec18984f907a70f4c03985510ec90f4e1e990cd0eca01dc16585aa87a74b1416785ab00ed0c4e31d889c82574ae4095427380f601d4189866283833b0444f412b820209cc000818b038204aa1e6c56507bd09ce0958f2f0256040400081c1011e10d421b865f23d24b1413985a5238e0502095d2b9025505062d285a90ebd04ae0808001025619ac1e68019062245bc71d866707c201ec0c592a31092139c7ed8140879b000433583d3000219ac09581010d2e117450083cd00f61afc3678143031601d490a852b1092128c8e387910f36133c25289450d1a4354531826107ba4a52295c5571a29128e500810102560f3436786bf242a0004335807500f6117434b88490b9a1d8426784eb094a087476e8945245619dc34690d514c609841ee8bf9182630bc76f8bd687bb3b747e489b5148a290c6a6893714220f74251880b1949128e2958be287bb17a45fa43cd8c5e0004080866b110e1a3c95391e9079a1b74892917925ae128c64583dd18de153c86a44a3800219ac32f866924b212bc2bf84a2879b1a246be90d5079a153e2a786728d1f199434785550d1212946be83cd0ce50f86008827907c20f4416a879b09f223ca347c6dd224a1552331d07907c10b1616482c50ec104ae080800100fe4aac2d285a90ebe1e74095888714024252095c07f00fa22148db8667043241c2080c1010255152e2a58be48b074afc5ec44ed8e02227213acf23183904ae95c812a83e305142c18c78825707c413a888100021c6c38c8079028a19d42cf85a30e1e31e42b98717110601fc03e812b18de43543978e67053a398422d84ed0c331e743aa909d1f7113b63b2834f06623ee213ac6190622221c13a808f0cc609ca13ac12b0c320004188888704ea38ec0f8807f00fa105490a845b043215d43ce87910f3613b48e18e77111e3c8a276d295242a470c819888f09d909ce188868d18de435413983de8c3304ac0f891b70cd6221c97280788b074bac6f243d78bae176433243d18aaa01cc64f876083e300041e8870f03e10f4609580010cd60f4400c831122de38ec13a855107ae1e6c27c8abd0ece050c0de83df21aa1a34647867087af04ac00083d1062245bc13a85510ec201cc0a183d68aa30b5442443d7800204ac1e8831122de09d40de83df07fe435434687e91f7109fe3e18619116d09d618890ab04ea09fc45783df027e31521e8c66b07a20f4e2eb862f254d0f463358583110e28041e9866f0cea1a3c1e892a7094a154416a82d10ecd0f461e88f2f07ae42bc03a900e8cd7176495645838cca175c443858307a61a3c33a83d7094a1732095d2b90255199601d803d0ec5160e336866f02861554252803c825700040e0812a8a57303461387cd182d133627790b089971c3c49941c1833e12a20adc013002200e2095c001025619942e8815b0d1a435426584f70bfe181c31a8e27099a0702265c68d0ba2132c38b8de50999132e637868d0ba2155c5008e3b1bca0c4473584cb224a14ac2c185cc8ccb174463c866f0996133638c871b0071132e4438a01062244948f5412b800204ac26588830e321c6c03c814518f23ebc63744cb8996056c48c41c59e2a0712265c12b000201fc03e84cd0f360b7c2ce84ef02b631e43328079194642c4265857f211e3ee232ec2e912ad1336095815b0cba0706000855700fe01f43468c6f099a49f44438311062639ac97e84f32402070232ec12b0cba199603f807d0bae4804336465d825631e40ad80791f720ffc872865c89db456427645cd8ec61d7c16988488257056c000812b03e31c5c0f8868d1bca24ca0f8c00118f224ca095c1f10d1a056c09590d50cba3ee22c1cc6f24fa155c25786651916154642491c68a97202c5f144c99e72304a0f8c12b02b6000463c83cf09921e6c2a888850bae4a9c273884904aa32e41ec840120a207c2273c761042e06f495790cc899300041e78c790256056c2e688f7110a175c27c84c9254e0504424854b04aa32e4335858320a248220a0c767157a06f4957412b82b600043ce84e70256220438c871b0e2e05043468d250b96379401e80370a6d050663c866d23da00f401b856f0a6d04ae27380010f3a0504637927d110e155c73584eb10da1d8c108812a8aaf1a3486a8c6f0d1e315413b8f1a828300044a784e70f3a485463c83cf0aa2175c9538ca3041a133c3b08807109201ec16491a90282455c98d8843244240f490985571d55210e5ec8bdd17d22e0c2abc6a31085148e451852304b91546443866d0cde155c73543cf940e22144e087f50aa222bc1e78670940f221c4b68c8d0fee22ba4a7c3971cfd139e0ad800109ce1c5c4998de50d1a31e2499c71b0e3229ea273c00102b6139c48ccc6f24fa23de44383051f7121b663784a50cca1d7c64588489087)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46d46de8323060a0ffc68e889924d60e5461c434f9066232210bc5e500f601fc1088d9d069e2104168866b042d1db672d8cad18c60f9c23b466b802e1c643b385d7094a374210bd1b50e1e437a108c6d10da6084464e866b001e004401e821700021db4552c7910e1e155210bc211042d2a864458c9c842f1b4c3688c9d1116357a108c211042e000454b8a588a9f1c5c3ce854e952f000438b883d0da61b4436682d1059a0f442f987db0f363bda10bc2111e5e085a52bcbd9187a25145cd421784221afc10b49758fde3cd41448740928b2ec457f8a79170648d41b788991456315c3788343068a080c06d80dd15e617a235fc83d20a911ce1f38ea68423084436684730d7e197c00f46bf89ae084232fc44107f2197c45644d79a0230d2239d01f04231b44108883309ae0004897879705a20b1c65d876508e61474690465da66636f226bc21126661b3426b8a770422112c32f902889af084436986d1236a1e3c38783d1225d084610b878722aa1b34368821700021e1c10884d702021a5c7dc86bf0946455c4a2904112ea197452b8bef0f022d3a52bc9810f022c3a4c0cb23147a2d124bac2170f0e08447dc87691b0525163b48bdf0f02199e6c18b4c8cbb3aa45dc44d78cce3352108c2170f0e45541088e4d042e00043668fb909ae251476e44d7842e000436686d1020208447dc86bf0d2e135c25190411f0236b481944d78d7e0ac433390411f0240cc4478a89161a2b446048bcd16aa46ac5c5841709ae35d480a87dd0f8222ac1f18aac89af0dac50e8a2512f624dc47d834506863dfc2f48d5301b607dc26b8c4c8423085c08080010da21b3434b8be3173608443c3865c928b128c8ab478780021b4c36887910e1e0f4486e465d8d7e2f7c3ef865c8d7f0e3c18190fc8cbb2ec45ee8b83246a19745e284a3165e35ec18789811332439c1368b4c8cbb2f6428085b90cce2d3467a8a23144a379c47d8fbf19960182108cbb110822da41f28e050f221c3c3b081f3043608445c192350cba2d32333c79d0d7d085e10b86cd0efa007c225866722a246d418288870f0e431a499c88b17b1210e7f785b914ae404c26c88428f0f0514688477d986a0f4e662915086472bfc53c8c37146628ac63e86f118c207cc2f580cd19062e0c1818944842f4544499877d175630b45e08be723661b345fb8c11108230dc36986d10d2e1c3c10b864107a62f548d885b91c5a221c5c98417147a2cfc3c38b5d00960ba41b58323031a1be47c1847a8f0f1e5435f4323861203e408e832320b51df68a889751116210436986d117ca1e1c3be8bc5042e2f7a4bad15112661b3461b88410da61b443668697111646d45ec8bb117361c3c10b83d3236238b45c1923506de22645158c570de20d0c4ba85e89087210c37c42178e1e3dcc3c982170aaa46c427591409267112c18286671a2205144994a779b7a007a536d16317c9197e637865f1915199e4428667193646c2531cbd917ca2f146198be094bf302c5ee8bcb249a2fb24e0c9c10ce908562278215061a0d7a509cc1918122cdc5aa91ab15062ee2503c0212185165e3c9870f0b2d27062cf84a5009926d685381831195253e22590f284ab0954808494b83360db452f488d8e1e221a1b4c3691132223461d42598a3609624a2c44f06bd24ce44387190e3601da48cc7dd1f5523de388859691e7038c460c38d06b121b64a58c4a83bb1c540ee873c9087064c6564839874242fa3e6c2ad21d51d56990886085131ccc144470d80fa060c228804d0cea006438c84a51ff51afe42082110ec21afc3b247018da21b4c04940f78e3203da367cd371f110abe8fa8b288303060415746b98bee230c46286d308a60b4435c83d087f70c148e683fb053a0f7a365c83f23fd1afe38c84f88d7730245e68eff166d1ae63b2871923591a3e22790dc8ce73ec414b466b8da21b4c0094669a602416230cca03202912b622988c1030619d40268017003212b470d45fd9186231436984528bef1b4419e456589b607fc1b880d91fe217ba1ebc79707ad154636990208a9f20e4811452b8a063bc40f48067098d148e45e84a50aa9139e8828ab489972e745cd8b7d1fa22ca222dc70d176100ee01e803b00ee19943b2871710910ff61a18b908203032c212810087af20ac86643d38032004427c884111e50406065810100020f4c3c886d107f90f4e06581010da2000422d83d707a6003a251c3a51561123e1d1852288b71c6c1888011234e210427343d781960404368800108b61c3c33283d70aaa11740098ca7093a1d841088ef088b7032c08086d100020ff61ee83d388964372195c8df003504060658001069e0f4c195810087c338fc0d5432b80021e4400080cb069e0cac1eec76d19390f4e00080cb069e0cf4007434f88963672080c10100220cae000833d019504ae5ee861d17c90406065800102021c643878a2900ee01e43b641018cca03dc1e88d9d002503de41f84f30ebd032e000810102561c6438d87170196050c0c5827281974ae4000812b0e2e1c6c38c88830656032c21a8393251e432c0a2866281970cac000812b0e1e1c6c065879d099639a41fb8fb88197000409587170e361c6408080cb0d960f4c2fb889c8197032c195800102561c6c08086dd1d1216942d4876519be0872065c32b000204ac387871b1106) (q (ReplayFast.packedGroup 6 0xda45158a3518ae23e40e1834524d1021e00f82110ba200e48da84d712a6013402d8315010e039437f845d1b7913de5dd8bcf202a2d5a26bc5d10b4e167c0ab8e3c862b13dc41f913c810f191c04341c383862e0a171c4b10bc504f63148b2f0c422cd201cc3cf0422013400f85d1012600e418a8147027a0b8c0c38f6312a6180463784fb0a2e23dc8da44b58d96312a238d2350695111e2238c0a862b0844026801f079e00e42e8809322861c5c17183151b790f3e108801f009a1744049813d04ef17440c381831382254a0adc3071c75024e007815a807317444b687f704ee10043978c5f0126390c01c4093889a469c009803880d7165c323401f80d60f3c1088093003e01341eac717228620d45f3888f08e2306a049c06b012646d438887ef1cf50d2e5ee8bb116d23d845974093926601ac10883cf009a0d2c1ea9143106a1c5c2288092869701ac1e7834b106a0f568da871107aa36f21a5c88b042201ac25a8f2f009a0f3c2298fd50a5214fc0b582e3082a244c61b8a7915fe2f745d88b9b17060dbc26b814709fe2f8461e8899145a28ac62b8505068a4b7c102820301b6295c57986a11906126c25889e3069514a68ca8aa30ce9135e38b91b508e31fbc96d828908e112d610888ca86972f7c26b84b5178904fe58a8f4d0ad2113409f834a879f18bc035413f82864a8c09f80750fa216aa09fc557079d04ee19e8529118d01ae534877d009a01ac09d801f04220b0c8b990a7089204fc870465d97ca231c642852988a2327214ec0c1227d06f644388c10ce904fe1ff90511a2204fc0a2894f259e06f414e8282884b1094294406b827601ac32e48c1828a1bfa448c8091122207c7538c4b10c21f84631465d803e2f9c48491b282f3211c1a58f4c80d701ac445865d17c901ae8be813b186e05e4499888b109a29e457f8ac317ba2f845cd8bb1170630f440488c900d61a844a2417982f224ca448c2e70fc6218a0bcc84d0276310c6de83ff060a04ec61b91b5187222645198a3518fa23e444583ff060a2f745f08bb11706318489081e502f10d2e22688ca82770134108813b118e0cf42218aa1263904ee1a591b50276438238dc3e50832099c7ae8ed28e1b1f7c40782671b1a4c8465246cb82a21db201ac303006914ce4078ec8869746d46de813b82761c3c75a8255009a38b42eb8533236e0d2a299c3030e1e08640ef81c723c20a12073c213226d00d607388c0806300d401885ed158d11ce23d8151101e3c5a09dc2111c46456c09d8be7236a33148c4413b911604ea172c7e305ca218a0eec91111c2036c535413ba36a1c3c12a82110d9630dc0268c9d17362ec491a8b8306de36f40ee88990ed21e245a68dfd24563eac6358671027632c20eecbb106de2e6c387804d146628ac51b8d7f18ae23ec1a181f308e622142eb85d91452077c0e3828510060774144923c88e707cc5d8836f02d62f745618a790e1e221c7418309145214cc403866b169a0ba477681fb15220544239466b8e1e1e5473a8dfc8a67013410888cb226e1c32252c1ed17150d3e22488c684ab24248da4215995a11ea0c0c71b041a15d20bcca8b066202c41d0894b165d04f610888c6814b2a847a6404d842201341a78000809b08440268441118d01360bc8255042209f40528bf70ba22f9c03d807f009a4c1c227883d10822be40a38d411ba208542b78c6b094a254c2ff80eb0c8e14dc024910923110136052817917ee013441e8e3d236a1c443f79198809b05e412a8bab17822e4c20b821104fa30b40528bf70ba22f9c608807b00fe30a491c834f028e308c40485330646060402689530c02133c28b8637167e0db44498b792282431c09e8cb10e8607945ae87750df914ce61181471852174403f8bd50ee616e4299818126a114ce404807b00fe005c3898dd10a7e31ac39d87dd0eaa3a421a7c84111850c8e00b834e84ab05e4108825517cd09c63878f9e842b01fc0c0821500ed05e6191821104fa05e4335814704e246d226bcd450ade135c79885328cd7084413e8179107a367438b82cd0faa1fbc8da417984220c8c44881791c0d0ec65d08b89082e2eda0bcc8910ba20c8c03d807f04223674420901f089e0b443358181009a254c300919109e2191c8da870f226e221c8a081790761224605289328e0f31bc383434f89d242b210bc36f187d029605285e5042e0d3c445801e84e301ec03f883d0e221fbc736922d04e23d4c92591b11121253e181835725fe0d7a1a7c0a504220d3c12ac255231119ce63f9126872b16d47d3434f911602965f3834f0422029413ec833118502961ca8b9b042e08440a38bdd04fa1a845f08ac315fe29e45f385e5186e30f45f2896f0ce62f8c0528809089e23245c14673a3823872052cbe517ce30f45cd8211028e2f845618aff14f2179461b807b00fe2f8c6de880911922e0c983830322122be41af8357071a191407a8049252619cc7dd80a491930dbc44c8a33145631f462b8f971bdd135e2b79134872b2f9c191c2111b7a095618283ff04aa253c637427d97ce0d3c13e821717c22f9c2f28c370562084422f865d187a2f9452b9307089e201c41e8be31b7a388488484e109be0c8c935427d97ce09f41a7c4d7176109f610b8be10bca30dc5f3821108960d3c61e8be504fa2f8c4048e2109be138403d807f08be) (ReplayFast.packedGroup 6 0x1c3c16287971b06089c25684a7113e127468283218642221a232d24106850b1638787970cca0c248b58465044e227425682c50a2e3b2a162c59909f20b1410e8574858b0b1469044ad8e1e3f0401c4467807220b455244658f2e1c3c33285d51bfd11764d289a9122201542c88290886f14342118437148911565c4869d170d10960c485fe8833036430b802a880b1fdc50443fb8426336a1eec4d509b231321eac67d1c490f4e8188be6879f2f7c5fe867918110f2e0918bcb0c4e2cd21bac52500950da645588a9080228221a9c79d113d0bce13a932684bb15f434a425b952624dc44487b483df097412d82f303dd0cae22183d0864713ac2608536862b01a46588dae85bb110c24542c98db2007c36e42c783ca46d2161c5810d29013e00f804e8507101489c806884fb0b7420c8f8884ef1c3c3c9873a84e316742d4870a8423095439d807f0592084443b42558e7628fc43f82118a4e3bba103c36b03fe32546dd404193a6335c4db89f10a26010437d41f1915622a40edc6911f2105565ca8bc316820db40cd80d90dc22c7c5718a9d266630bc90a81db01962eb46b48353147a25e44bf897b01621a8435289ff11f224746f38999021617b417090e708f224546258b5f07c6055448183a30eda010c19c85670a12141c0e481e50e4e30720edc0cb1249076638887f30e82079c0ef90670ae601a20e1d1250c0d055e8de91ba822b0f4c8da406b97d2484460e401f80d6007c35e800102024534298406b803e01ac08a883b23ed045608a801f0d7a01ac46188c7107a055c7a6411580d6007c35e8b15022a01aa0dec1e70e79045600f86bd20960454463905d02af007c34491f70f9646520a2c0132389050e3ca8faa80d701ac0a1814525ce30b20a2c06b109a17dc00f86bd02ae4c2a035c14300d605147a641838026003c00889e48287007c35e814304aa4c2c64c91b482af007c35e88c70d1247dc2d1917b079635f20a1c145003e1a2403586bd0bee050c0078d7d190219c46478c70828b007c35e88c70d12060c8ca8c8f0d15050e00f86bd0bee231c4458c6c822b007c35e91f705aa231a089c44f118d024e68f82d5118501ae035801f0d7a47dc13e8841261501ae00f86bd0896231a00fc06b003e000452c88350e2e230c54b8700803f024c035801f0b421b443698f2f0225024e035801f0b423cbc35f920480d7007c03585d10d9a230c46382d504ee024c71a92e7020210e4902406b803e01ac08a8143000217dc34783d7001e004c0088a170036237c727831c828701ac534801f022a4814973918b022504563698dc480d7050c00085f700d61544680901f21c6003c0098011022e4182035c143000217dc08a806b0f2e32ec711882b0d721b4c2fe88c500e60b1c690851d0ec901ae00f8143000217dc08a9203028a231c46188411faa01ac72f4145803e050c00081150da60514229878702ad05e63048ec31db9055e72f9202828b1b4c00f85f721ba4b5418e800f00220cac50b414394d2007c08a92052666050c7118a768287007c9029333022a29dc00f92050da21b4c089883321ba0b4413891b4822b040448481150a8e1b44369865f21c622247a641158202007c95c920482273d348878a1681cb1e746c1404da2fe49d200fc01f0002084446188c7067a20d408a818300d609dc026406b8f221c3c79e82070fd200844ad404d822a007c0008211118620d44638e23009a22142eb85d900ea044c7dc8c6f081e076a026c211003e231c08a818308a2154403584150002230c41a8807067a388c080804d198e46bc256867518de14fc2b7840f11561f74072826d2161039609f90331fce050c321889d11421e741b0888f18322fbc59b80e51715050e19f87690f3a223c60c8c17179a2d543e19321202904fe5f18be517be29b45e2877f0eaa413a08ac06b003e0004108833d009a03a655283dc80d7007c0008211118620d419e88c70eb6329c3ab8277030622744e085d709f2145c035859718de1fa2035c01f0202133c1088d31118e00044618835194e09dc2288757113a18240c189c1067a175c27c8f1d00be10544038e231fce03a40354113915222b43e6919480d72dfc5c88b8b25022c9c4498b6104da01ac5a240e9913e0d847dc888f04da30645f78b37177203965aa845518ed01ae6c88e1721cd017e5ec8b9b170635ec02f90ee804f24742f6401f803e01ac013804d04220f540a38be7236a47048c4401f80d6007c10881c3079d021e4b391d480d708441a7802717262f9c608801f0ba20134108813f0a8e30a45e08425185a48e402d806b09ae0c544a98c23019a2024043854d0aa6168c86a8fd9246e38f4397814501ca10541418b3f07f62de49448d6108c9021e2e8805b062a308c26b85ff12a601f46168bc1172619d40ab81bd028a119c71e8883215a044c08a92fd17aa0a243b981d916ba18646dd406b803e174402d8211009a009c212813f1e9a07c40bc8143224a27e433a89530bfe1c1c63580e900d500e6387878f0ebd009e01c801f042246d40138087038738d446140878ba20b0c18585a30379009e8da8d010072007c10881c3004e021a0e1ce3523a638f2043d1b51a0200e400f8211190a01f42e8804d00b60c5426b89530bfe03343048087064618dc856923706ea119c0538c790cc631bc346841507f6))) (q (ReplayFast.packedGroup 6 0x19e434b8885005200dc6c082e907922bbc1d780c9023a06340168160819303240b38165115905860c681ab205e353c23d81611f6a269a1e4c349063a0044007801300a6006c174803d1ad618140a286c3142e237c74d85d1160e28a433c8697005236644e3819b0dee27ec47d90e708fa105433483e31a222a7c45643498026003c008856d14510516009800f00223a6c2e8803d1ad6181451486db028a0c7402e9002828b004c00780111ad628a4038814505e314ec5104145913a0a4c00780110026014c00d83c9007a35ac3028697213629146d98769028a438c3c887a9063e36ec6c041458026003c0088fe080a7014c2a3901d14720044009800f007a00dc17885c7028a0b242d1831d08ce36041b58a17145215dc31f89c701b22a1c149801f07ae2c1c18f841903fe27844138ea1069115de1788d3d0b8d014e178805288cf0044009800f14520fcc80142f1802600440078a2918b60044009800f0a0200f423385a30ea62bbc3d080370a8e0bc43d087f90b56131c2bb8067054916ae3a1889f065222aa2d1c0130022003c3a9811715dd151e6b58071197e1fc20a2c63b028914ee65f90028a2725ec4cc847a8053029430480110026003c01b8a29005228e43058611142e271c2898223265d144e008800f002602945148029147218442a343a78d5a36e20a2c7ad1f6500a605286090026004400780291142051450b83a70c46006c4e388df07560c720a2c0a5002618240078011005222747e586c1028a171c3d6801b11aa168a0a2c00f002218240098fcb0d82029401488a1113a189c4e383ab063a235428981448053004c0078011014a00a40a283a71992144e3d08c5a874f029450b861f00a726e42e3402980a6004c304800f0022029474d85d1110a3f2c1d3803d006e35ac038884d0a76144c50b86db0c3e188c2e389c7052e258c72487a7075600a41d2831f1b02270c18e901d15de07fc17481d30462081c4aa880718ae231420a8ff28a27182405285130b470c742b6ca0f2005144e052853b0a26171c3138547938e0e948014513802618240078011014a3a6c2e88fcb0d820f24361884d0d2e35ac4d0807112c60c7c42588b5148e35fc44e87a70f62270c6c08d330e421f743ef85128a77182445080a480a7182402980a48a271f4c0c143a78c120044009800f007a00dc3b48513063e14ec7a687770ee20e9a29dc6090ed22272289c7690c120044009800f0a2622744fc4513801e01c40088d6b002600f430487691fd626843b143a7828a171c29d85c51452188450b4253874e122c248843f0886094c07c811a825b222c3fc8c3c820b109405b884d0c92041446f8bb9025325c46598cff058504167948bcd0b72109405b8c1701ca2d546cc8b370cf2048c4268cd5020a26cc4f88a1b1e261aec37d84e50a6612dc34f869b032e091a082cf29179a16e421280b7182e03945aa8d99166e2b445868a890cf2048c4268cd50e8a17944b48a1101c21a5c34f869b020a04a437d819b1772151c5d1812d1a9a28742728533048e150425b87e10ad904b678989d7096e26ac4d78c630dd21f8c132880f0f8904a64f989f51a9a35fc78989d709ca12dc70141058d2e366459b8f29179a03945aa803f0cf2048c0cb80bb0df627cc49788c3021a239c860837123b22e2a070c03f0b7219e477f86510caa27cc4fa85410a8624bc6a68d7f13ae26ac4d7892909ca318c0cb812d017604a4086810506e20382272c7e31f15109633c8d991e52048c072884d19aa1d142f2888f179a307459b8b550b72234c34e803f1dfe27cc4f889ef1a9a25a44d68f130a22194425b84b30b1613944d5896b1b1615221f0c303073e420c62982190a2506ee6b184fb071e06ea053c303060e029c892842482fb0e941818dcf1dd605f41f045a18e1e32f42cfd09f0ec514f60f28739009214f2078c4fd09ea084c3ca870f0aea039c6a08665061a343c7d080f08b3310243fc88aa8adf15f48bf86948ad316642b785690c222d345f08f0b17c915a659c8569164516665a78bf11e162fd22b7cdf513022ce42b4cf0b1679159e5ca8bf917d22d045e18bad0c2228f20d3d05700fa3ab4382870b02c6069a2b1c543103a1f0a14fc63b1b25066601081690e3a1d042be849f00d20a7c3ec414f8332053c23e4217842e18ac44c45578e961d3426c84d515d6312c09a856318c5154e4f38a488aa32e045938b890c5a2d1456b85290cf22e0a2a6ccf3115514a617487730b7200fc0cd86fb13e627d44938d4d1afe369428887492025149e9888bbc8a4b2edc5c48b351ad22e82289cab5013a139a27fc719093a3f3227dc6770ff90b164478bdc837713ec65d8609058a4ccc3cb815310aa338c99c81bb09fe066c2928cf717062fa42898bda8a4b149446b8e768a4b14944478bfc8a4b066c4478b8b183a144e34e8de920f513ee16284fb079b0c1481483ff115600148bf815d079913ee42a82c50f2e338c27d84a322ae4ccc75884ff0a262fb45db8b89147a2e82289c4ff1d62455c289851d0a124ce228ecbef111e2f62289cb9d17362df45d68b97173e235c33c8dde8a1328f45c1819b147a2e545c388d715ea19e46f444ff9f8e2cba27dc4fb074a358a27dc8550c8632ea27cc925248248ba26bcbfd111e2f6a162c2c503be1fe478844a796622fb46df8bb2858b) (q (ReplayFast.packedGroup 6 0x45e1cf8cb30812283c4b8811701d234fc31d87b6822f1024659839f21e203ae658873525e503a6074848b118e058c75240e9888611045678491054e0bea06ec33f19c62ce48738bba81af012c5ab8bcf144a23ec5118de719662eec17480d7184a007c5ff88ab11520f8c33b8a831fae2ce46cc8bf081af28644d68bcf183e213c5f880d700022ffa06bca231bce16e46598bbb143226b4370907b0d3a2e346a3817d174a2ce48478677014902f65898b19007a110c6b240a5833618b437d407182a618e40be8d9501d609241ba860480a71b0c049403b9cba2f7a01bc3731da900b6404872080531fbc3888f6680371de477688091b923632009c7950e1e1d8a008ccb110061fbc2018e54801f029401480130022003c029801b005a28e401d80e9063e01c414988d311aa204450b831d006e0a7c2e387731042282c48e90750002268a01bc0110026003c029801b007601c414988d3142e235418e8a7301d200b451c80291b0200dc5108961000218ec831823e806f0044007801300a6006c074831f0eea00ec038829311a6285c46a831d14e6060c08b8aef005a28e401b833b1dce07fc1b281a5141a271c4138d5680e30044009800f229600f600f80e900760044007801300a6006c6b58317088a00f418e88df142e07c48378e67108e2314229886f13be4344456403d8022003c009811680770044007801300a6006c6b581ab142e00ec18e803d05261d4c5778445203a108c06b89c300e203946c08e7d030629fc0f840718026004400780d7138635ac3a98aef088a407401e829300760c74029801b006e01c418f881120fe26fc7a780bc81af06ac50b803d052600ec18e8d6b0ea62bbc222901d084600b451c8cc5160e10cc522897b1592271c31e83a51ef61a1405ec0bd0b8d00f60098011001e28a444981ab142e035c31d85c70c7a271c0088013001e28a40168a39007a35ac5778445203a03746c08565028a0c7a06ecd6b088a00440078013006e03941598c5a81af00ec0098011001e035c4df80dd19ce2bba06ec0130022003c01b8d6b062e037408f89c681bb0c740168a390052228444e83970ed21ec43ce901d0b8e0c7c06c84db0bda27744f08c7d104e20846e3928881af004400780131ad601c406e8a21197e452a043c133031e106c35780d7010e05da06ec011001e004c029801b01d20c7c3ba802d147200ec18e82e90356285c0148993131a0dac0ff82f101b2036c06e89c7114a2bbc0e98ff3082a107c46288c7100e1a5c1a48af30396081a1a4c5bd0ea1074e0168a3903fe0044007801300a6006c3ba897d19c231f411881d321c63c7c7b585c685e303a418f81ff00760c741b58011001e004c029801b0eea00b451c82e90356285c01482f1123a17ac34b834712fa25ec6bf8999118e230c20a880708f621a40c68f9485e307fc1b5908883df25f44bf8d7f123a364480285ea82cb03646b48a3d12fe1a5c47c91190b9100ee0d58a170076283c5778165113a00b451c831f03de1e9c3d489611fda171c6c0901d0aca271a0f7ca0f0bf5032623a86ad1db502f618f802d14720044007801300a6006c01481ee80770044009800f007a28a401d8293028a0bc201dc03b113600b451c80110026003c0d58a170c76171c31e89c700a6006c6b5807101924074074831f09b6311c4ee8c7d131e29cc0c1403b8022004c00781ab142e28a431d863d1ad601c401d811d017900ee02980130022003c149803b05e300b451c80110026003c0d58a170c76171c029801b00520c7c0f7c001160e05863568df8817b00b40098011001e00dc0388ce302c202f473783a903dd06ae0d585c70dc2014c0088013001e00f401b8349052e0bc4514831d19c6400a1a4c1ab0b8e004c008800f0f4e29ea178c349003e2c1c0088013001e06ac2e38a290cf218fc4e3802d14721a640148d6b00e2377c17843498356171c008800f0026014c00d829307920c7c408802d0dc20a4c00780110026014c0d585c707920c7c51c86a3005200f401b8349116a1da45228297126e18fc2a389c71b3640721e4c79b00750d260168a3905261a8c45a8a451b6600b451c8f970d46004400780130052264c4c688b519ba291449b85eb0e9a320c2a38a20835700b451c8011001e004c029801b01d20c7c3b981ab0526204495a41ab8022003c0098053003603a418f87730b7200b437082c9147200a400f8b070d3243244ee89371afe27cc3798677118622a4403934882cb004c008800f007a2a9489941618022003c009803d028900b6008800f002600f4514802d028b2a9462d402d835600440078013145200b40a289be805b00b43198a170022004c0078a2900022c1c33c8547203a0c7c0b28639138e18d42e38053003600a41b8852902c106ae44f802d0022003c0098a29113603a40d589bf1b06400a074c00f0022004c01e80e8835706ac18e836102ca00b43198a170c72271c31a85c70022004c0078a2900a6006c014831f0002238c29441ab801e0044009839f1fd105960088013001e014c00d802d0c66285c51488df02c30c7408b9002828b1ea462d411d8726032621f835c805b0044009800f145235ac03888a105e20044009800f145200b41d19002805b0d8419d80110026003c01e8d6b0c0a05143618a1700a6006c1a4831d11be3a6c2e88b071452) (ReplayFast.packedGroup 6 0x2bfc53c8bb117ba2f6c34d869d0d3e1a645f48bd91186231c63682ef1d3e08244738b19100e10545e28b2f17ca480c5f08be30ee60ea44fa89fb1afe23ec1ca83f11bb102ee34b82db0202013433b839111860d3c463880705aa11340078585107e321441d80bb2442224c1bf40bb85de0bdc74f80bb19ae27c41fcc89307ed0ea646f83a887ef2ddc5928b6f1a062d941d48b6681774c0c4498aaf14ca2bb45b98b77164a2dbc5b68d0316ca2d9c5ba87730b721a7c78a80a513e627d44978db31afe37341ca8f3f0176141c2f14391809a0e4490743a98b7202921c8c101009a0b7434e922085ef0bbc3048e9707950bbe3d88cfc85b70404026890705b60b764498b6c85b701344839221009a241c730858107f243ec21c82db0d3a483a16dc90705b6040433b804d033e39842c083f921f6105421c843507521a540b1849105ee355416e8a45241e0d541fb42dd8c4624dc44993031b362dec5bb8f431f862dac46988bb0c6a29245b38de71dfd0b6e483804d22be241c080804d033e39842c083f921f6105421c83a90d2a058c24882f71aaa39244788edd1d620b6c52282dd05de277463e8391111e0fdc43e898f185d0fde45f932b045248721c8cbd719e22f4a177c5e9219245846788bd685bb2fe46788bf485b7013449b8893058f2d9c9268b6a85070e3c82381e504b60c0c005893901ea17d4714425b86060e3c005807b030e087c841410fa08e0c0c8e782210016043c6d142218e1e341439e857f2089012e3c58225124e1e44025889b0c722cd401f8221176e0e044758da50392369c85d42218c722cd43c882251b6625ec49381a9171242ec1b89243046a07241fb8ba1068610b405e8c12835318e444d92d30f220c0c6d3800b0e6e17d4520417d9c7e06a2025ca0f0442304c782879118161e2c6d98927176e0ba40258dbb1711012e5db87910a020894025817c84431e44280822500961e2c493884d141e2edc1748221171205f60be838f166a02340e48da684432edc60582251b6625ec493833b03fe0dac22391e504620c1438887830392174c2ea91fb00ea088488b417b890644420abc60f02f6055c09e825b0baa174c03a8885236a1e4c969911f19120a0c1d942ab94121c1481388a90af62012141c40912e222ac2408a071411096e0ab860f02f6182430185ff0312096c8da413d827a489212dc70f0f26096a0f5c2ab03d5096e0a08554847722147ce41a18e2e20d416d85f282f7183c278815788d62cfc5f3862717a903ce60e8c090d3a2ff203bc079081201dc7cc91b480ef01dc03c80c5196246d2073d1250ebe4bf42e640a7a24a1d9c222807280ef10241cd80f300f201dc30784090736029c85a83391f320ccc747838911060c144b880750b02453c504828302c61d64248848b19fe0bbc126823b082a06843b182dd099e3ac40738c31185a3044469840281cf183c0ab825b22ed029e240897080ef0e6c0538303042643d46d08389222601dc07780e7220e031c3b38837072233fa053c07908120e6c0bd82c70f321e7c3ca80a70c8e0a84221858112e10b1e204839b12e21604240833906663a3c1418883224a058c3b1823b092105ee204839b01e70c241988079058d029e204839b014e03cc19881d700ea44942e9860281e7221418391250c05029e204839b01e6061c0bd8487049a0cc444280a688cf02742ee44638c0e3f7430044458316356a0d0c717001e148c0d0444399fe0284402444191060c1c18492a680f31e746714077a236368203ac07500f201dc007441f910a220c00f855d1d3a230a201cc31167e30145c98bab17ee1ab47258e8c87bf18f465d43d7905e20b400743c984922cdc3088bee86eb2e945dd8b8d1ad22ce215fc38f073e09220ceca511492379c3568a4312d219645088967101610b41e2819d0c9e1f1a0cec19d0fc61f12145c38d1dd508763fc8856828b06d410e40f1a42e2ecc5d886a301e227cc4f78937135a224c23a845b117241cc5b240f1976219e490b8bbf17662cac28086a3157629c47598e710dee06440788a49116a0afc0a288071e4e3c84753879b05161d843af84cf0bd227644b488930ca22d9429f804d05b715ac3ed40f196562ecc3519217176219e437b8191177e3acc2d88e7114de2bdc55d8a7113aa247449f889308ea17a422d865116ca033407e849919ca32fc2f1841503e6223c25e82b7009a26944d48a4b172e26f448880550a92206413382db0581039e07380f1042613f464f818706b613d46fb43658dae0d2636a800e857f22d415f88b8863f10e4254431d822e338a18bc6ad2575024e1788d1f0d86024c69f91d305f74bb42e442f186d232c4349840311590ace3569164854f1c443f788a90e7615f44ad42a1915a1a4c787429f90e213b2149d25117c909265f78bb9161e2e8a11fd1d3118a16a446341d3a30e30ba0dbc30507fe0f7c4ac806300ce0a8434a908e83573fbc33c8eb323e6195432886f70b1204dc24c819b12762cf466c8fd709c5069659c8c211816118c5e7404d834a040402641a587fe22ac4568581023e0c1400a81831e1e01a47d6809f2189060e0318167151d01361ff88ab115a160408f830521a20a84034804d02ce06dc54741779d5a0a5a0a2cbbf1b1622d45de87171e4d047e18283ff115622b41148cb1100605748bf81df12b1)))) (q (q (ReplayFast.packedGroup 6 0x1a6437085e504520bdc5eb8e6f16be070461290c909b61dec4ee8e1f18fa250c2f78b9483831e440e0868485ef1e9c671921285bb005464490190b4e2122162c7931a0a165c3878e6f1a02221c6718f291be207a2127c1e1111909063b58813190e21820f0c5d50ba601d20c3c1f31b49060e2f485ed0d322b2a0aacbf9009a1b842b381551d6100766b184a30f620c0c87a8da10426368c0c381e108b2007416a848f0ec9046e9148c1d1832260c5e640f98bca1e743d787a9009a0e8c304904b204e06ac8728f0f02ce060c0b183390612190c126824f0236124406680f915ca061c46384f9242a3ac494a85eb0dda35720d5c6770f3a1ebc3d485e50812090475f8c0917be06ac5e642418f3a0b1471787af0bca223c5ed8be517621a6421c406b8f3a1ebc3d483a300d602740edd02703b60a8204ec63d0c1206b404e8a090d26103c0508850835b30645e68c15166e305c5c584db131e0364006409d8bca000431e809d115225c44568cff1f2206b42bd87090d2e223c2ac409d911e17945f483110ab101ae3ce80010c7a1b843d483a30c120cec181803d013a368c120806b05ba2f3204ec79d0bca1ea401e830300021ebc3b483a30c1233941ad8415048245d47c88691204e4a5490e8311117e291449b8db3244e499a035c5e505b60c0c3ce80010f5e1ea43b4804d0746476c8418cbf03c2105406681871412116407a902700fe027436f833302f61c242d682f700d60c4635684d680d730940358f7685ef179470f85eb243a33a216ec79d0f5e1794026860917962f4c5e78bc917022f5c31e86ad10220b6c2e792230f0a03240f980cd197d0b6e18183a308120e24198824d048212242338cbe807b1ebc1d182cf0d8e1b2490f803c859f07c431e8cc31186231c8ec883b0b3a33fc0d68709004209ce3488442826f3ee40218f8481771ef47588bed17f22f1c959897304e5010e0268137244204dc0808677009a0b6c05d82cf05ba1ebc829822505ee40f4026865b1d5604040268f1522ae213433b8893164a2db454380d90832066c5bd89d913c224dc44e8969126a27cc321810b0dea1404188804316ea240c4e586510ac2150c2dd43118fda20a445588770b82435217bd1a1059d04de0808677009a0b6c05d82cf05ba1ebc8298225076a2da45d88bdb1706468409b42bb948a41ea09bcbd906c62f7457f8ac322ae2cbc6bd8d9b033627644f08937113a25a449a882713e6190c4a5810b0172402c15d86f50a0202cc02188ff1a52244409b85870ca50b763d790531d3e082444e860905ba2ec45ee8bdb17062cbc67b8be920d641ea16ec7af113a18241048e9f20a6488432d903d05ba224c23f42dda42614345248de70dee066c8af42cf809a0b3c07882dd072e40f216ec04d1c2a3ee20c2cbd311be2eba078c2cf01760b6c026867701e206147248e9f2442224c5b98b771a062d9c77d8b6a84e72fd45d988df1b5106ae5f78bb91832305446f8efa830b03c416782db009a19dc0c282ef05ee4884083d15f11262abc5328aed16e62ddc6818b6516ce0fdc78a819b0b721dcc44789f313ea27ec6db892f1b6635fc47d87a9054e342c5ba88610e9a37343ee84d911560f8c23c84210682041c1ca4185859e02ec16d804d0cee455c9108185009a457a0c2ceab01ef16fc0d540f186760b3c05d82db0202013433b87450f3a0d4c44e83ad0c120fe432180f105ba03dc46288c721ba20fc164818504e60c4416fcdf122dd09ce13986630e3213ac44287631d6e091434a90d50b960c8c0c0ccff115503de226844b001e20fc0c090cf067a16942cd80f7227a0914692853685bb1e7441a8e2b0a9e1c5c52c818b05bd06ae4498ddf16c903c608083b5242a484c16e922101e214345228a43149224dc4b48de70caa129c7a381ab0bd10fe61a983ad059e02ec16d804d0cee0bbc1c8921524260fe4211865a87f322e45248de707f10e464738359089a112c007435991ce0d62167c0bb05b6040433b8bb117ba2f6c5f29203086a0b3c3ce8353113a0e5c1d68b830c8646144f789ad20f62fa44738c6d06b3231c86e86d7001d0b3e08080bb05b62ec4901843514da2f145f28bdd0cee2f84167835917060e4421ccbc517b62f745ec8edd1fae37746764391820202ec16d8bb1086a2f6c5ee86771d3e46144f789ad20f62fa458c8c6d118e231441e836486b304045ed83971142182437989f313de24dc4d690c917b20d6420a844911722fa21acc30b211a0d6442285f500ea1c7450042cf97c20b6c90180bb0cee0b3c21c8b82859f040402680bb05b62ec49018be1072210541498be5086a2f143b98bdd14f22bfc5b48ac30cee108c2108be9118e23142d490a7108e0b241678e9f1eae2cbc09191850d2a27cc4fa855f125e36cc6bf874d0e96404c1a084d9017232b221acbdd0cee392447682ef165e455c5c18ddf17b10e461498be317ca2f6c5ee867708722e0c1c885430b6211ac5e28e4905de10d4597446b8ee6136448d8a0b0e9510e61498be517ba23b41cb817f178a29b4450803b0c121dcc4308a1f0de50e465b48391165e495c7dc439197ba19dc07d839105de10d65ec8403a2ae377a1c8c0fb17ba29e457f8ac3178a46143b989f313ea27ec4bd8d7f11f64a2480985b51bb203541f88cac81770b6c080804d0cee1a5c05d8ac316d2) (q (ReplayFast.packedGroup 6 0x2f7453681291762480c09f8d7910c2069e5ec8a230c72379c59783a90336192c37c4119808e3ee4829826d1a0e089c5f08bdf17ca1dac033803b01f223544698bb117ba179c31982da81f32f140338be105262f940008bdb17c60d8c5ec863317ba29b434e8e0a808f05fc07c84bb008e03e472489b90ff22e0c3d4800117b62ec408c863b0b8a2b1443f8251034d04665978bd917ba455c34c8a3d1736010c45440f9808e3924023811901f20bbc8ab41198f520c4a07cc0471fca011c737920317ba2e0c5d8800117b62cbc07882ef17b103c634c8ddf147a19dc7c28b9a808f011c3d48be100ce495c07c8bd902320a4c6648bdd024639bc5e28be117ca1dcc0008bdb14da2cbc5d88bdd0336480c5f28b8316d20d9c53c8aff158603c41d486f90cee19f433d869f0d3622a44568cad0fba0f8c75140f1a4062f945c189f513f635fc47d886108e21f745cd80f1115104665f08047178a495c5c18b69165e0d9c07c8bd90f5200045ed806717c629e457f8ac3199212ec104900117ba33dc5d88be90f66182434e819b038a108c21b926d040a257406a85af0b660fbc1f88c6481f32cbc5e28b8300ce2f8c2f284db0c36311c4ee8c7d131e2f943fc84bb2002017c1b48642808f1ea41d1887303ca3a040238045053a046419c404787463a040f287a910e6011c296919301f10a760f283a3008a3e444008879053a06ba1a9c4231a760e9c4038f7517b10c468908b8306e209365c18b2f17b2160c6d8841884830c141849067093e01d20ccc3a521ed03e63d488731d021cfc296804480cf019c0348bdf1f7201347c89027173622ac78782a10fba1fb407c917f1106066207cc06700d23ee48138f911e1e058c0b388ab0fee072407c839f15b212441268d8281f3019c0348fb91f2222ac3f68be517be412c813804d17363c3c15087f706222f143bf8a6d02ce1f745d8920301f22d3456c8cf5074a2874597892711d503e603380691f723e4445587ed0542480c5d88be517be412c813804d17363c3c3fb8311178a1dfc5ee8167029a1f7433b8a7915fe2b0c1d1835306662f846c188a1060603e45c1923517b23664597830f075227cc4fa882512f636cc6bf8727068a35d412084b901aa32b2188cbe502ce3ee41fc920306210fe60b3839f04da2b62188cfb917b609ec5f08bdd17620c441778d990c6a2d3456c8b2f1a0e0ba41b0819b246a144c221431197ba19dc5ed8fb917b21a6421a8ad9071e0e945c18403165d09ee5ee879b1e5205e478e822719c62f645978b8317621a6451e419997ca2f740b3917f06720c0c1cf83a3074a2e0c91a8bb124062d34597878105d2439c4cc899b12f635fc877851f1b2235d45f088071eea2f12034c7110fde08a4454816900d20aa40cc8f78803b2fa45d88b9b083a128c59790e7169a0e8c00e8e0121dd075e5b48bb1083a37ec52588fb1ede0d2c7f28b4c835740546eb8dfa82df1c5c3c88f4b1e6a1fbc02690d50e7622bc8f380431ec903b60a987e71f71020e3ce808280cf019c7dc80ed00531fd44548c8f0afa00a2076c7a9054d019e1fc87f506220004659806701da2d341d1804d173648d40f88bdd17622f141f988a91b0622ac70a88a117ca480c33b83e30356147431c8b2f061e066c07fcfcf075103b60338b830fea07c45ee8cb3176201345cd83f9178a0c440008bdb17c2147c3bd92f112fa25ec26d8c7d148a2f646dd907b100e2fa44618365191e3abc46240678fea07c4659804d07f20c440008bdb17c2019c032830301da221c07f8b4d02de002458e88a9191e089c87c81d910521eda0b7cbc50ef60c0c1c78bdd17622e6c5f48cf7083a33443098a4517b201c45978123047600fc0cd8381039205ba07fc0670fea03b40268303110e10e41c781f117ba32cc5d88b9b07f20c44000916b20a62f7c901827b01fe01d42ed81d7149a08ea13dc7f500ce2c7464790f90fb2419c41d8df1225209ea076c7f503e22f746598bb1009a2e6c1fc831100ce2204388871d0e3e3c0c5ef807520a6480c07f88a90ae62c7487c883b23b203b400740ff97ca00045ed8be117d21a7420e91df0f0a03bc07f43f986220fe444087111f72112c1368f0288971fd41fc87111f7232cc0268b9b17be0c445f08b83246a110c4bc897d12ce31f4454857304da22ac5a683e30ede36ec1df880704c21f5a221cb831762147c5a683a31c02392487743f980ca019c1da8fb90fea0134221806500ce0ed47dc826d0622019403383b51f720fe43fa8cb3176201345cd8bdf17c22d343b7844b1706448428f897d18fa1d344038c8f0fa5112e1c789390c7e369a1fcc7f503e22f740268b9b196614045f0855f0ed21ec43d68be5240610841fc804d0fea110e647933e88730064255906688432ec45a682e914f22bfc5c19121246a147c1b58ebd12fa25ec1f383e919c22664631823721ce421a1fcc7b1071e38cc6d343b58f4e0c521d6c6c9001d0e6648e90c917b90e5e34e8651207622d21b1c8211b6a3b8a1a0c41506c21bf2188c3110f220a9a188cfb9191e1fd46598bb1009a2e6c0f8871700ce0194833933f0fb21f4c00a830724ea0984403883507c62fa467b841d1e0e22da137c93f131508ce2ba87631d9a472c137407186060e647758d95046601c217bc2f71a7e304a17bc2f70812483a17bcd01180e) (ReplayFast.packedGroup 6 0x19c149808d012e2f748b18007113e1edc39188a10c122f145a6877517c629e457f8ac3140a282c5068967142223e4135891d1246209c81290c917b223c4597803f1e260eec8508e65092a26944d48985124222541be811302fa072c084810b01660c6c0c88aeb0469072e19d8a7915fe03342c98ccd17360f041f683eb00a905f67be8f510dd1044e5a68be115fe2b0c5c18ddb18ea03547be8910800f2f145a6877500ce2f8c53c8ac306c20eac1cf8393165e048c1aa8b691706448401f83bb224e13545028a0b141a28441358923104e409411a83471cca072c0688006812f2f840238b4d01122f943ba806700022f6c5f1809717d2044c7dc82f11e3e2f140be88a112c20d845c18e31224e31fc96f417d97c218240be863314162f6448e907482270e7c089863b1141044e04b8be900022f6c02e8bd90d5a02245f28be100ce2f8c5e28ae724fe2cba04bc04701120c7469f8fb8811b2f9c0448be5008e2d345f0806717c62ec40468b832242449c1b58a0d1b66209c50e80970686147c5f484151736044c68f85830446069e1788fb882272ec45f0920303f205ca046cbe701122ec4046811324062f745f08047169a2f943ba806717c6069c15e8b2f009207e450e8a23144a36cc6f388fb1b9a318430e90e7099e07cc1f18415210622b486088c71f7219dc8c286d50c6a1e9c14b41f997ca0ba43ba829317c600b4434803b078e29b20d3c11317ba011c5a6808917ca0ba45f0877500ce0a4c0008bdb17b21a640d38b9b02e610540fc8d07044e182471084db178a38cc3d38b2f17be00ec7c48e171b2107e60008bdb17ba2f6434c8be1008e2d340448be50eea019c1498be314f22bfc7dc8b6910ba0f9438d8ed31c4226644cb89371b66259c2f58f87078205c404c8af282e705cc46341a788920d3c0b9c8c5214e16a416441138112011c852811302f606d47dc81a702e506d6852838f044e07c49058da70e6a1eda0d3cbd9008e2d34597838117c202245f2877500ce0a4c0008bdb17c629e457f8fb916d23c7c5e2803f14c6136c573861b010e1aac5028a0b141a0eec508826b123a248c28785ed1b4a034c42d8e91092e2baa0bdcd1f0c661b0c22888a111860d4464f860482272f840238b4d01122f943ba806717c6044c0168a1d144a36cc47d817d1a0e22747dc8b690f4e0bc45318b9b268e347a089d0a5165e2f840238b4d01122f943ba806705261f7401d82f103e222ac5cd8b691e3e2f1408986970d8640d45ec411397c22f943ba8be31186231c08990a7108e10540bd82711da64c8c0be408d808e2d340448be517622f84033829300022f6c5f18be911aa023450e8a45005a362c6fd87dd0d3a069a046c08917ca2ec45f488d5008e2d341748be10eea019c149800117b62f8c53c8ac3124e36cc362808d0c1205f45ee869d1b1639445238a4914961f8c6bf8de711f606d480a8b2f1c662f120dac69d11aa066c93683d5084e439a0bec63b0c66298a046c08917ca2ec446a8047169a0ba45f0877500ce0a4c5f18d07113a25dc7dc8b690f4e2cbc5e2808d063205f44cd89951afe26b401690151bf61f740d3cbdd06d22e6a0becbe5176223545a6812b1ede05ce1788b9a812f2d345c191210f7102260448097027f341c09f40978112025c09fd0171f71025e0238be1012e02240008bdb114a215404e8bdc82331ab445f40978112011c5a68be100ce2f8c450889d06c21da43d08fb904120e3c026839f17d22e0c8908b9b1dce31fc2324089808e00045ed8be100ce2f8c09f86390c662f74044820917d21a7404b8c7d148e39140b98cf712860e4c7dc872b0606369c0da84e6812f04fc3198bdd00022f6c044820917d21a740238b4d02322f1431c8b2f007e2f843bd860900ce2f8c53c8aff1aee35c426c84d503e605cc5228a49149624bc6f388fb02fa2ec467b83810336042c08686f7019a025c33b8cbf15d640a45b48f19173505f64a186e707263ee439583030712102421e8481116205f443a849082e7019c3d98be917c622fc722841519ee420c4a18fb8811304fc0238b4d17c204645e2877b00ce2f8c5c180891dce08245f44089808e2d3409f8639165e2e0c1b88be1224204645e2803f0c662f743bd8609109a2b0c5058a0d04d6248c41390a1046e08d463a8347056a0a3c20a81730112105c6918b9b17d237841b288c6827f04645e28047169a00045ed8be117b2136c09f8b830aca17bc5978a0b0c7a0e6209fc06717c600045ed860917b2011c5a68be102322f143bd84db05662fa453c8aff158604fc5ee86430d32432475c8e2113b227743d0880712d231f45ef8fb9079a08b43a784fb17362ec40fc86510caa1f946a4413f909a27b48c5800f0d92197208cc609109a011c0008bdb17c2019c5f1863b0c7e18d43d68bdd00922f6434c809d044e1b9c7dc87f902322fa4454918b0cba22ac7e981690e261a5474c85c114cd04665ee8b2f1762066c7dc87f91166235c9368ed90b5a2e6c81582a4813b2cbc1888b4c808f011c7dc83f30232011c7dc806707462f84000826d114202740949203027d027604e863317b104fe3048bc517be2f943b5803b05262f6c5f18bdd14da04a409f8d7910c2069c5d84119808e3ee45ef800117b62f840338be320a62f94149803b0ed6089c683826d0c122f1408c8be9007a))) (q (ReplayFast.packedGroup 6 0x25c0268b9a815b1c3c0f085d3268618d47ad84f1107e0a5a04bc023003a2fa400f8bdb008e001c5f38097015a09ec5e240ad97622f74597819b0b720484056899b133a35fc6f386f90d2e230c4038d8301662d32056cb2f044e2ec491a90e70ccd025e011833f17cd008e00e8be9003e2f6c0238bb1000e2f9c0338be30ed21e6c3c8879d178a2f7c7dc803b169a01341748b9b0e1a008c403880d11861a5c0518bdd1aea1c945118a25165e379c47d8d991dba3bd404b83e704ca074414c40a397ce00745f488c51186062c34b804d1736011c5d8822322561b0c597800f17b2113c30d8a3d1705008e5f3806717c61da4003879117be011c5d8879d169a3ee40268b9b0e1a0ba400e8be900761e6c5e2801f17b62bfc5618d91143a286c5118a25124e25ec5088de711f640948278ca50a8a150c132809717ba088c5978381007e23ac6d281c903e6028c5c19235068a03440a8802281470e3c8ed4097978a007c5ed8a7915fe2b0c37085b9012e2f6476e8c910d3219f46ea409786b2366420a90e7165d00760238bb1000e2f9c0338be31016235404b8a471afe00743c8879d17be00ec6c88b4c803b025c52588fb148e35fc522897b008e2ec446a8be700ce2f8c40588b3000e028c6648bdd015a2f7c7dc803b009a00745e291630efe2182056cbe7000e028c6648bdd012e29246f38047176223540338be310161c3c0568083165e034c5e2863519b60fec66781f3038a2e0a069c19b0e1e2354459884d0a0218b42dc83a922761be433b81e10d2e1a745ed8e3b0cde19b405591e701cd02b65f38007014633245ee8097149623ec5238d7f148a25ec0238bb111aa019c5f1880b169a02b45c1842306d642e469d80cd03e6258c5e280b38f164052056c3db169a1c3c6648bdd17622354459884d165e187487383e3082a10745cd804d14020c2c1ec81e10ba6294c13c82dd0a05028e04b8a4b11f629144bd804717622f9c0598fb916d2028c44e82f10c7a2e6c8778f6f02fe2d32051c00701663ee43878b6917b2025c52588fb148a24dc4bd8047176223545f3806717c6202c459884d17ba1a8c06981d7173604040898b4d05d20ddc05684cf09d617a42f88e6b0c1221748ab80cd110e2e0c6f885db08463bc4051847b0a364022056c0b316d2011c5d88097148a25ec49b8fb901a6044c5a6837717ce019c5f1880b11aa001c0eb8b9b02022f6c5ee870f149623ec459884d197a17343b1859d099a07cc26084c506a639ac86a8b83110e01bc2ed8b2f015a3ed4873411397b22f743518be7000e39245979157159217a45c184cf09f9034e5ec8bdd0d46001c0598fb90e1e2da404b8a491bce291c6bf8a45126e25ec0238bb111aa2f9c0338be3101629e457f8ac3178a3b748b188171ebe17a437c84cf03261d8c1ca81f30f162d3427e9097170502ce5ec8097148a25ec0238bb117ce0cfc1138b2f15922e0a04bc047176223545f3806717c6202c0038dfb1b162e6c0808bdb0d5a1a745ec8bdd199201343c88fb8808f21345f3800700ce2f8c0238be91016025c5ec80b30f22034c4278bdd0dce34041788bdb1c620462069cbe7000e02cc3c880d301f30eac44f40d3948a24dc5f3800701661e4404b8bd9109a011c5f48d010d0a1b9c5ed8609170635ec23a40b3812e2f645f3806717c621340238be91016001c53c8aff15862f7c7dc803b009a0e7c204807919c6283c5cd90e9169a1da43048bc5013a2f746be863d17b62cbc356803f016622fc5228a431a9a24dc5088d6d0d6a17ac35b8ca501a609a41338c4c816710541f08e30813b213c6eb8d50812f2f9c0338be3109a011c5f4880b000e025c7dc803b009a01746cc80791e522e6c5ee8b4d178a458c66a88d31aa232a450c8b83135a39e41f04097909a011c5f48be7000e1e446648bdd11a61c3c391806717c6202c53c8aff1586340444f819f1e5223c43738bdb06c22d345e29163165e048c5c1869d0f16362c5228a43148e29244bd8d4d142235fc4e78de71ff23c4c812853307aa117424a84be808f2f9c0038067011a1c3c3c8804706b2239c1954047800e2f9c0238088811b007c7dc812904460e7c204897104e632ca044cd3f0381011e00f8bdb17ce001c0cf879b14b63c7406786e7113e338c5ee83611f72093438781f30ec6145c6828ef103720b12003cbe700ce00045f08bdb008e0224046809717ba001c0598be9019e18d431f809d087e05ca067ca0f113a1e9c7dc40b3812e2f745f08047169a02245f2877500022f6c0338be311a61a7447a9121072602cc6e186351a0e3ee2059c06717c202241498be3008e2d345f2809717ba234c3ba800117b61a746c58a471afe0b9447a912117b2019c5f188d30d3a362c5228db310463e5c5218a11204a29246f3893714f22bfc56189611c66182459780c907aa1adc0698814800f2f9c5f0800117b6011c0448be500ce0a4c046809717ba458c0038bc5169a1dd45f18a7915fe2b0c44f88a10f6e182439181131b9a31843628f8714c6133c26c84d503e64484478872b03522cbc0d78b69007e0df405989a5019e04c4066811d06b62fa4442830d11a601d407c8eb70fba1532098c37d021604240c892ee819f24b44988a11136e409473240b3922223840c880cf016604c4085890b1255044e5f38089008e2f840008bdb17ca) (q (ReplayFast.packedGroup 6 0x32c424e8f910a06450406184f10bb503c600e8be5012e2d34174800707061e2401c8be908be017c5ee88d9112e46d43878dbd03e603c45cd81010e7a34143ee88011962015c7c88bc50982030c03a8307208e086466040c38612030c19b4101803a2f9404b8b4d05d2001c1c1878900be2f7446c8897236a1c3c6de81c903be08c44aa8ce118ae28cc2828899170630dc0f08e2881e3225c182888d01e207240ef823103c2338461b894c81e30c141ff870f0e7a2a2c1108cb1018a05644cf409780722fa400f845f00be00740038897236a1c3c6de87950286079401a87ef012e08340788b9b060a06dc545883915a503c60038dbd112e46d400e845f00722fa43878795006a025c0f98143100207947d28b8306de32c40a687ef17c61f746fe801f17b6017c5ee8be514f22bfc561850512f225fc508891d01a61d7c24e80470a05034e403883f0eba1f143e190250aaa099c132854302d6319204bc1e51bfa1e543878013226e19ac420850305fa096201cc01d17ca001c02f8bdd11b2225c8da870f1b7a22cc08f8cc517362f6c20e8cd1148a291c5258d2b1afe23ec04b80d3169a1e5401c40d391b21e241c182e915222264377847a8147047c3f79027045200240b481d8812f3314403854b0fde1f4c81382290ae63b8202fc007112e46d46de805f010f103c2088a0900cf32c4454405f800e225c8da8053915622b44018a088073001c6de8897236a1c3c0a18077176220040f28fa517060dbc00e8be511b61fbc5f187dd17d2152c2118d3b200e07cc5228a4312f6284485c87c504c200e43358440807307943878839038e093c6bd4035900606f2011c007112e46d43f78be30fba2f9446d87891b7a152c6c68a1b143228444d687c51bf622dc130911d173500760038897236a1c3c6de878f0ff208743fd801d141222c42048f911a860a9200ec00717ba00745d888dd1b7a225c8da870f043a2d341c1878f0ff21cf40e4873b0046014c5e286251bd628ac4d6805f00721d8c403882b07ae07cc5f48631116e2cbc20a803480bf001c44b91b50ff212749434053800e36f444b91b50e1e1fe485488aa808f133c27880468047001c00e8897236a36f4387878f0ff21cf40ef821d0e761fec25684ff00460a92023c61517b1008e28a89c4803b001c44b91b50b3236f2003cbe7000e00745f287971976358c01184bb19c61b9c7dc870f0ff21cec39e804704aa084417a8485028a07a44588763003215f428b84c6808f1c3c3cb87f90e7a1b9c67184bb0b86332452d882f028a08ca011cbe7000e00745f28023197618246b18797008e215466483df1f721c3c3fc873d00a6414c11e805f099e004a029c70f0f2e1fe439e873b07be296c66488551ac60ebc11982190a5607a424e82a9054600e4458829f10fd011e003801d17ca2f9c6b18cbb0f2e011c7dc870f0ff20954108873d0546092c17c404797ce001c00e8be500462e6c65d879707e60cfc99981bb17b6082413d8642804732ec3cb902d205201340218fb90e1e1fe412a8e6111560844554401d800e2f9c4268047003a2fa4011920300ce014c02681a680cf1a3c09d805b8d8e0eb2029c84d008e008c9018be71736014c31e8b2f0c12001c00e8be9176200ec5ec8a5b178a007c5ed806717c629e457f8ac31706017c8779235061e28f4269897912fe1a5c4b38a1111f224744618807204a016c5b483e523aa0efc13482651d89016e5f3806717c600745f4801f17b6011c5d8802300a6182442692030c7a2cbc003803b17b228f434b88c3100e40943578d7b14b62f1453c8aff158603940f88b4d0fba00fc3e2810b04d2099c132819503ba2412029cbe7000e2134023801d17d2008c9018bb100762f6452d8bc5113a2284342879d06c23ee45a682230146341c597861b107e2e0c01f81648077296c68f86330d86014c1c888e702f60bea011c01d17d2007c5ed804717622f9c003802300762da444e860900b63324794839106b218e45ee8bc522c62e6c20a8b2f0696066c4cb899d12ce379c8ea86f90c9a0ea202dc01d17d200ec5f380071f721c3c011801f008e019c04382f1012e016c05c834f0282229c16440b98e1e3bc444f83af1e3a168429584f32395016e6f8805a812f00ec7dc801d17d22f9c04382f117ba2f64011889d0c12007c5ed80471762495c0bf8b2f01e22e0a043cbd917ce001c011801d17d200ec44f836116d222743048fb9003e2f6c0238bb100ce2f8c53c8aff15862e6c1f28097169a495c0bf8b2f1706017c8779235010e036451e84cf0b1e25e44bf897b197a284447c8999100e02e423b90251959025e0238bb100762da41f28bd9003a2fa45f38023113a18240038fb90e1e007c5ed884d00ce2f8c53c8ac3044a0ba438d80971d721a3c597813b010e1a5c0a0800f0d9211440c48bdd0c8604ac687819b132e267477889691bce131432c86f912b63a9c3ee8265039e243a04bcbb116d20f945f38007113e3ee43878b83075e48d44ab8f1d03e608ca01dc023003a2fa40238bb117ce019c04b889d044618243198d83044e2cbc5ec8b4d170603640698bdf007601340f790ef1735034e5f380070046025c6c18b4d04462cbc44e863b178a00fc3c5889f06c2089c3198609008e2ec438780d31736017c87784cf12fa1d8c670818681a701345f3409797ce) (ReplayFast.packedGroup 6 0x2f943dd8a6d00a62e0c91a836f113228b451989671afe31f41e082910e96391c26a8ec480a7001c6de8897236a079401c8bc500be2f742048bb111ba1044658801d0036013c3b48be10716014c59791db070a07cc67d8e0e80a70e2c7db81e5018206bc71487410942176c52680748073001c02f8bdd1b7a10245d888dd1f22157c44b91b5082232c41ff8b9b07c6006c3b4801d17c214043d587a3098a2d345f2838305d2108401c838d05da1d040e4805303e6325a029c38d0706225c6ca8357186e1054693889880732ec45a6838317ba237444b813d1c6e04aa011c08700a5006e0038897236a36f400d88011f22014c0038dbd112e46d4011811f1735008e01c8bb1000e225c8da801b0ff22f9446d8dbd10023e4400e8be10fde0a4c5f1812d19621f740118415246a03c40898b2f016a0e1423090371131044e062811c81e304f41458c3680472f7401c8bb1000e225c8da801b0ff22f9446d8dbd10023e443f78be319621f7400e8be100462d341c1802d0f1a2874597897b018a047496f40238046007c5ed8bdd00722ec40038897236a006c3fc8be511b632c40a68dbd10023e443f78be3003a04b43ee8be114f22bfc56181e51f4a41145c18c3907422cbc09e8899145a28cc5158a111afe31f462b85631fee2242011c0071b7a225c8da801b10023e443fc8be500722ec400e8be117d2008c08f8b4d173607947d2841d208a30e44e483a10279015e0038dbd112e46d401a810a8037001c44b91b500361cec00380091b79006e01c801d000e225c8da8dbd00ae042c61e80071b7a225c8da803900ae042c00d84150e2200745f0829317ca2ec4078923502262e6a085c8ab11523e442be85790e86079415240f1800e015c01c80f117d2042c44b91b5035e36f4091841508a2113c00d800f115622a44188f910af221da091cbdd1762001c6de88f3165e22a446386770d2e1b8a05acbb117ca236c44b8b2f027a0e1444c8a33146e31f447d8c61025607cc05a4113835e0ffc8288d1d1c4e395c04f82cb15160d7c0e481e517062d341748206803700e402b80f117d2007c5ed8007112e46d43888be3176236f400d88ab07c63e442af811307fe2e6a089c3c1077e09940894121818204761c68332803700e45d8800717ca236c44b91b50e2200745f08be31b7a26244b38d7f132e04740f2801b169904760048742823315bc457411384ce09a4003801d187a2f945f08897236a36f453c8aff158604cc09783b91d8a24142a2891109ba37345028a0d093623ec2588eed0e8607945a640f181e2042e50488a881e3001c44b91b50e221c5407888a880ab04bc76280550a8a28543f5827e81e32f7400e8be117c6206c5d8800711a236f453c8aff158619dc6378bdb0d3a22d4521896712d2195409281b7173610746a583bf07c622aa02bc00710a236f201cc0071b7a102401c88aa808f1f143f188148073001c44b91b51a7e001c6de8897236a200c4009145165e1fbc00e8be10ff20a4c5f28be3025a32c43ee8bdd027a236408981e50e722d341c38899146628ac65780491b9a133c6bf88610b5a14dc536401d800e225c8da8dbd0e1e00745f2805f17ba236401c8bb1081203c43ee8077100232c44018b4d0f12015c5198d7f136e042c8a28157165e012408c811d0242011c03a81df22fe22b2023c70f17ca2f7446c87dd00ee2d343c48409100232c44018057146635fc4db889702ae2cbc08e804914561bc48df873900a2011c08a8bda80a3014429b41218e1e1304275832300a314e488686450b3a014208ecbc522c600fc4308511100e394a08cccb10e6a044e8bf89708217001c6de8897236a017c00e8be517ba236401c8bb1081203c403b88011962200c5a6878900ae28ac62b89ad146635fc3f787dd0e1e2214182830706060c245cd8b8300ea0dcc0858ae113761e4c3998be922c612bc4308807083d042e00388971b7a46d402f80391762102407880771962042c0ab830317060c24183801d17ca2f7446c880110062d343c4805714561bc4267912517b235ec2f6410b860e0c2403a8303073a068c06283390e6a2b8489284eb0c823da202bcb4d112e015c1ce9145018a0c1c181830906722e0c03a873506e62b8444c9125186d03c60038dbd007232cc5d84097898601d202bc89702ae35bc5974039803a2f94003805f17ba236444b91b50e1e36f453c8aff158600e45f4801f17b6025c5a6878907060ba40788793178a458c312805711321f745198a2b146a35fc67089b70de2379c548880702161d9c0f9823103920a543a084b123ce142c517859117c61f8429981130cee372c37d869f1ab1044e00e8be500be001c44b91b501e21e4c8b18097169a0e0c3c48bdd11b2189444c8a331afe2a445e28057100e00e45f487dd0e1e33841748dbd003e2f6c4db8a2b0de2042c3b381f3046207243a091e7145e2f8c3e085330fc212c42858591052a28dc47d8a2d12ce29e457f8ac3211e22bc3e48b9b07c6106c1e18911029e2412085c70f099e142c30a84b117b21d0427a81df03c24502078c007012e2d341c1801d17ca1e2401c8be9003e2f6c02f8bdd11b2225c8da870f1b7a03c43b18761099e201c08081df02161f7439d849d228207845ec8c371b2e1852085c78911b2015c6c68bc5143a24dc0234101803e1c3c39e8d051002))))) (q (q (q (ReplayFast.packedGroup 6 0x2f3430f804f07e601641048639183a03cc59b805f19c60e7c20488ab081200143ff887502be2b6202fcbb92436235c1074059800e223c4458c1b1f720fcc5aa804f008630245e6861f26660f3c0268ba317fa2c345688a89112614743218ebf01f60e9419f8d630ed230549308ed709b627644ee8cd712d231f432a86510cb21d3c09981350b1a07f44888aeb123e125c05f85e2809f001c447804318122f347dc888b183604fc65d8c15171601345d1933317fa0fcc50788a516aa2ee419a8b3712f615945228bef20f6082460e404390aa3ee200dc01b000e222c4498b790f9e1fe402780590086131478f805680871e843fc8e0d03c6227425d88a9115618ec0218169082501663fc80071116224c5bc804f0f423c7c02c8e0d0e761c547864059809e1314003889311162de43e787f900af22a477088aa809f001c449888b16f21e843fc88a91156013c679840b0afa15e4706873b20361c540f4404f8ff222ac45487a1009e40b420090d500860de2027c7f9115205a43d089db0826256c15487131a5e383201ccc7f18e900de1c0803f1e7e1b1400e8aeb0aae04d41f38265077900760c78133021a177c32a401b8ff2006c3d080090b55006e3fc8007111600e400d8c230e1e37b200dc01d0b32079c3fc801b0e5a042a00dc745000e222c00e81df03ca2d7401c80a3185216645e0885518222b7c54c8b1b03ce07243fc873b0ed2013c3d18c0507a62f5401b88a91156047c1f18f91175615e402b9271172625e420b801b12ce04d41e040578c3e38a48c581e105f22fdc43d8699100e3b5a01bc00711162f0461892bd006d01561b580071116304456f8a99163630141e9869d20f62914521897b12d2434c69183450ca219540fd8171013215142a18c4c80731fe40044037800e222c614881b18222b7c54c8b1b111e30141e9869d1c8a290c4b389690ca219542a085450a8604940db8bab083a352c09a8133077e2bac1f381b300a900763fc80090ff23c442cc8855000e222c706874301021d046088c230ed2013c3d287a318521c548638c0507a62d745ea801d18624af434e881b06c623d45fb81f303fe2e4c6ca80ef0c8e451a00ec09516ba308c2cc8bc110aa304456f8a9916361fe445488ab023e21441f18f91175615e400d8b932316087c17c8fa910f620c4007401b882e147c978897912fa25ec4b38c7d130e0efc40f869f04d20f72003c007112e36f48da801b110600745f287f9115600241928740803b001c6de8897236a00dc5f4802317ba007c00d8307061201d41818b83110600745f0884d0ee2236401c8bb106de015c0f2805f023a1f7402c87ab14a901665ee88d9109a18945368058823b07945ee8fab0e821eac2618bc50c4a29b47c88c590d2a226433b8167146a0ce46f383a1014a2cba02fc80705261fbc624808080af001c6de801b06062e0c01c8bb106de0c145cd9235112e46d40118bdd11b200745f0877115fe2b0c5a6912125be0ba43c6897d12f6209c6708c7d133228dc6d28dbb1aa6085c017881324e500e60038dbd112e46d40118bdd11b200745f08771109a006c1818b83060a2e6c53c8ac3081225c405188ab17c60a4c3ee8cb1029a059c7cc8b4d06e6449c5028a0d1b6628444138a1d016a4b7c2158d9e806f001c6de801b060e0c2403a830317060c145cd8885110600745f08897236a29e457f88b31c6200e45f28c3d119a204445b8a451486291c4bd8db3142235fc01b874b0e9a2d34267820503ca017c39e873f1e6a1f7465884c117c6218c0a68bc523be02d42da805705d5017e00e8be1000e36f400d8303170600e461e8be510220c1471888cd116e29146d9874d040a1d2c2678b9b12f600dc5a68a491bce291c6bf8a4312d222cc4428897236a29e457f804f0f562f6c5e291df00ae2ec469f8bdd0c4a29b434e90131dea0a4432c82ea80af204446688b7148a25ec22f836f0536272406686090c0500e60038dbd00360c0c5c183051736220c00e8be1112e46d43fc8855043a166402b8bdd169a2ec4027803717b625ec15d401b803a001c44b91b51b7a006c3b4804f17b6017c5ee803917d21a74467811d07fe10245cd8bb11eda2914695812317ca1e943d18b4d0c4a422a091c01d000e225c00d804f17b636f408e83ff173600e45f48409176210741f1805f17ba1a744678f6d1486259c1e0813502660efc52588fb148a36cc3b48be1236a29e457f8ac310223bb43a5874d169a0ae40d887ab07ba2f1208ec007112e006c8da80531b7903c66318431121a26441fa83c10266021a05ac7e304ca1f12043c905121a3b1c488899104ce0fd41df4047a04a1d2c32a86511a9604cc09a858b0a8a011a01cc01b000e225c8da8dbd0072014e45588ad19621cd48bf4039800e017c5ee801b003a2f8444b91b51b7a0f8c1ff8409081e10447c88b9b176232c446e8039100e014c5f282930e2242bc3e9856b0ae2020496d81e506522d3475e83571705014e5d887a511522d342bc887b05b20be4527918b170500e6003805f17ba36f42048bb111ba006c3b4801d17c2225c8da8039178a1894029884d0f4a2d341c18deb146631f43a6882103e644845ec918b0e8e0d2432e4053800e017c01c8625178a2f746de8409176223747c8855f07fe2e6c1f1801d112e006c0278bdb0ed22f8453c8aff1586) (q (ReplayFast.packedGroup 6 0x2cb41368042804f22cc27c884d242a2edc2928ba1004e25ec2678a451aba006c4038cbc8133015c0119157001a22cc0268005109a0e7c2048d0101463ac404c84c9166a2e245d0842d01c733a46cd409991663ac422f9157000a2134003888b1126234c7498a451486292449b896712d228446f380311e76060c2658a6f247e090c56584cf0cf2196475986f70b6206342459039197a487404c8b8f016a03c204cc8d31b363ba46a5819c80af00344598023009a00140038893158e2c0c53e8bed173a2e14469805708be34040518f8d1d622fcc33c8d8b1016022e521896712d2284432c8651016a40942a180f080af01345ce800d085a00140118bed11a62cc48ab88b3109a001c5d98057000235747588beb149219e46f384a680af01345ce842d0e1e1e4402b8bf30fde3cd48e0873b267e22f4743405786da066c469880b200e34ec52581f311f6439c23d8b4f05b20e8c65a400d80460134002884d000e00345638a7d17f22fb45ce801f17d6028c04c867917e62d3c02b8b8501160cfc671889f113a2cc48ab864317660d840cd88df082e0ba423d8999132e26744bd8a111bce49246b38505094e1bec387817503e607ec01a8e11076a201c0a680b51d4d022e5c28099169e2fcc3c8811702e64c245d9841506d63f1202bc00d17f202645a780a317e6007c05f8beb009a2e740118bed14fa2c0c5638005109a0e3c18182271a0e1da43c887a7022e014c5f8817300164c243218bc717660f8c7c8841501c616e446f82e90abe01d44348493143a286c6d9896714223e1c1e08033816a3b12006c00d0f22089c006879100460134662833f19c600cc758856680671c3c3c880350d0a008c19f8643076a1044032889f06c2338c072817901463314026800500ae22b43ee8677017e16842678101004e00cc4038761118a0b440a240338306278449a8a5d104e2764508896901161054463869701d200cc15740e995662bc45be8b87122e2e3a019c0d9068e00cc0568af7172e2ef448b8bb4815b237c6ef4027966a14945c4897f01b2009a045c0ad03062784045882711be03a205fcdf11d05022e4ec89dd13c224dc4b48a111afe24d441388fb13e6297404580bf01d32cac63b8b7e817f0ba4873886708f62a9c5948b3b16661b9448b40ad968e2d245a8869913010036011804d000a2134003800d014602b40b98099063a08fc58588c303160b22056c04d1826457417b81d324ae0552006c17f000a2134003800d063a0bda006c02310ba0c0c1c78001009a001442680a3044e1da43d382ed015a05cc7148053082a37c41f18411001632c406688a90cee03a4006810b18022d4408e80be801b2b74605924f09b6003208ec5b902162ffc26d8809077608ac7de410b909a00ac4ee893718fa27cc7eb91d681d329d457d8abf17322f2c5e48bd10d3200ac49b8986817f02fc5de8bb517762edc40484db13ed02fe17480bf09b617b44ee89e118fa23ec4c7918108ed02fe9428bff181611dc7c18c90815b3ac470f404395ae15a200dc8d51bf50016003888f112600145bb8c190036008c607401b800e00144478c1911262ddc4458c2d0dc2006c0568c030d32010c6cc8bf4815b1a5c026801f000245c438787911c7617440ad803523820c246278c6f01ce479c336404380861a5c370804d0d3a1a646178bf51186028c02780998f52360a027c8c705aa0124027838f047e378c423870f0f2202b47418dff0385013e16a92d3113e07843c890a7017e114a021c6e1073e10246808c030d3a30bc4b88e1501d232ca00dc005000e224c5bb888b185a01345d4888f1832006c59e862300861da43c887a70f5230840008b5b180619e404c804f022e028c6179169184e22840d48b9103fe10b41b88ee718fe0ff2027c01b000e223c0028c1911262ddc4458c2d167a188c02187910002300c33c809925a61e9c5e987a916b600fc61087690dc201345d48bbf03360e0445080a30c86309c0f0804f017f0bb4714404f977e2d6c56d8b17152a2e4491d804f262902663d38bd30f522d6c01f879118421da40268ba915b62c5c54a8361073e0e3c0518bbf172248ec98a8c270336013e0ff80988087001c002801b167a188c4498b77111630b40268ba915b62c5c54a888f1832013c5e98f4b184e010c6108001180619e444f8361073e0e3c1d18bbf172248ec5ad820b262a066c0ff803f013325f44bf897b19c2379c4c3823708da1bda021c007000a222c616889f000e223c0028c190e1e222c616801b009e01145e98b3d0c461b844498b77009a2ea41b0839f071e0e8c5df8b9116b628f401f8bf5008602b47418dff224a1682021cbbf0336188c370889316ee222c616804d175230bc90a80431eda177c522892f021901661cf90e8809f0014003888b185a224c5bb801b167a188c0268ba9113a089c671863517222efc51e8bf48087485c5df906b1ed9006e0038893000a2ddc4458c2d074a1b840268ba9162e2a544478c19198a028c6cc8f7b1806309c76e8bf517a619e470a833f16b61da43c88c2122c2493476b89d913ba20744b48c7d0caa19443a78133026a15145754005800e223c445801b18363ee49998043181200143d689b90a3a3afc027846f166d013e305888f1116306c02680fb057e227a002c007111e3ee44458c1b2666010c1e78c09009a) (ReplayFast.packedGroup 6 0x2c17f828280cf0084006804b00320784716404f83ca3c92010c00d02a6338c010889e809700349878dc3073e0e3c010403982ee0a5c2ff860500fa42da018c6350f4e37042788f5b0b3a0a5a012c4f5228100861d18361001a0074664804d000a213466280a3113a182431a80210e1e082c0548031004a1a5c01c9181250a237c0c2880916562dfc5388abb15ee2e5c5a48bb5208616e401f81ff140a28341dd89691422209c26c8659016a40941a18c63229100e6002884d009a0e8c44e863504163324054860906c200e40258ba5177649dc0d28f8301b9012e00280070096026405d4039800a001c5558ae914c22d1c5a48b5716462d645a88809033619e401ac6f713e627c46d98969142219640234021801a007444e8635003207841908020806300144269215000e082c0549245243a00d433c80308043003400e889d0c6a00640f08609014633141d1836119920134002884d0e7a140c39f87dd100212c424e8f910b42082c05488ad0cee00d48c380250d2e00848c0928511be06144048b2b14e22aec57b8b9716922ed42dc8ebb13623c4a010c005109a082c0548007007200840259277174900e65c68b870aa22dfa010c005109a082c003802112fa25fc63e8de724c90096051804d009e230a010c005109a082c2f2800725b20d141a185b9019a181c34b86f313e627d46a68db31afe142c012874910c1006600c87152685007600e8715060e077c0298411196200243a0401d8f2200043d487a70ed20134002884d000e00741b0839f071e028c01183cb007248548c09285101202a446f818516562dfc5cb8b49176a410c01085b9085228145058415142209ac86090251e26178403340a9888e31fc8f24039800e1e9c1e5879100021ea43b480050072012c0548aab15d229845a48b4516a62c8c5ac8b511696202433c85b9014a27cc4bd8db3068a37347238085903e035406883dc8097105427c83b1118e1a5c05d804b082e2e7c33c808481772ebc5de8bb5208616e433c89e7141502a63b48005013200845bf409985d2012c0ff8c7512fa25ec63e899918c2149c23d404b8aa22e1a01cc7a90f22302c5d28b391da22eec5ff8b5724ee066c8738679217900860028007111e2ef47808b490072410a00ec00d085e00340f0879100021ea43d387690bca013400280070796008438887130e521cb417692f9227e01d491b8cb307c63e4405880950abe22a433b8035230e08fc42986070d2e1b5c00782b1003a46049428067150a2c2456683b117422f2c5a98bfb0096261a033c809109a237c0c28b2b16fe29c455d8af7172e2d245da90430b7200fc1b881ff140a0eec7ff89691422136406a8659016a319200ec00707960004026800500ce00745468ad51622302c5d28bff004a36cc93b8986803b00140268067000e0f2c4048085252e01340028007003a282c5068de7104e36a496c408597422e5c5948b4717322b5c29440679ba62e9a012ca8d16222e3459c8bcf183e2ffc5ab92651ee2038200ec001009a001400e80d709ed0076002801d24f22e0200ec74b0e9a00140038da909aa13644f989f113ea274449789691afe178c7c980250a0e019c5a38b49168a2c8c5a88ad7003a31ea033c0b31b762dfa01ac005109a22cc90a84f90069008600681e1110e0c240108074806b00144268007243a4ba45228a47149225ec6d98d7f1bce111c96c84f71b5200d46dd845480430c2402b8021064e1204456402186720084208806680af1cd419288aa80430ce47c8802109861d02021c84d241a3a4a01ac005000e2d5c5a88b4b0d3a260a018cb9f176a2f240d58b50804f19e434e91f920761942006c027071e0c0c00692d300621e443d482ed04b6002c07a80a9110d00c61138026801b009c113802700de00344598023000a213401a921510ba0c0c1c7804d000e1da43c887a900023ac402190ff0016033405191f9243a29145238a491a9a24dc6d98d7f1bce021452f80310bd6475c27b8a7d178e210c3a54043809a008c0068027071e217401a806f0f221ea40008043082232c47c882ed065e03043a084c3017e01d2021c8b31d620bb4002884d242a0c0c0038331024203ac0f381df00ea002c0668887115e10e433b91f9148a24dc2f580bb267500d6181838f08121b9c1c489611cde0cc43c887a703be41f43214027804e0e9401a840919c603ac4554035806a009c987800d1166008c002884d242a2ecc5db8baf000e1a8c459804d09f20adc5248de7000a36a433c8cc5176900d600688b3009a13e40118005109a48540038035000235747588a45149225ec49b8de700861e9c3d48edd248e297c92a92d91b5219e45a8851f17fd010e011800d116600144269215009a13e46ae8a471afe29146d9893712f60004758802700864c3c7a58a5f243a495c002884d04164b6427b8ed72535010e1d28609114500d60138791067d009e00688b300460134002884d000e222c8ab80570132485427c80270d460adc5228a49149624dc6f388fb00623cec22d85e914de3fbc91f8243099e010c3878791197a1d8c01a81f305a60bf40748db9164e1adc0cd89fd042903a63c8836115ae424c0f28dfd04be14b43214043801a015c002804d0046455c04c80270d4622cc426921509f20adc52289370bd2132c22d897b00020dd428484db164e))) (q (ReplayFast.packedGroup 6 0x2dbc73782f1199218cc5a18b630f2222844b08b7306c23b545b0401391f6005c0038893001a2dec0088005109a004c34b803116de1a745b680cb0002174404c870f0f2222346278b431e9644ec915866d0cde22f463580ab01cd00c634b8011000e224c0068a6515da2abc002884d05e23324319868516c61da43d387a9028e2dcc7a19123168600a45b68b750d661ac4018801b18a22d944b08b60806300140038a45148636cc5088f871b9a1b1405a9025099e13546258605019a026a00bc011001a001c44986230c4e2dbc89187a71991004e47d8007112600345bd8011000a21340098b6d01960004680870f0f222d948488cc914922dbc6f3809903362d0c37c85b92246370c018824519b5004e49a8007112600345bd801114ca2bb45578005109a004c2ef86790cfe2dbc1788cc90c662d8c3b487910f4e1ea44508b731e86448c5a1802906c222d401f8b75148a290c086810911ea36cc4b48a1102da07f405a85568027251c41380fb000e224c0068b7b00220014426801308be39bc5a1804900522dd47a08d8b148629244b48a111bce194432a8543024a005c5b1808f05e2052451d8b6f082a2d843798eff06e231d42d691231b822dca00bc005204a001c4498a6515da2abc05a8133025e021a009c947126a001c449800d16f600445328aed155e00144268b6500260bc46648b6321221da43c887a70f5210745228a4316e63d0c8918b43005228c46d989690e9a136426a803716e9004e006800711262d945bd8011000a21345b7819b0dee27c44f78969135a195445a88b9212204944038f411e86105409b8c690a322a6a008c00d002600a40038893001a005c5b7808916d6012c5928611000a213403e80a9003e2db444f8679002227ec4f08419207e2d946818dbe802302a40038893001a005c5b7808900fa227c1b0801f16da19e45ba801316862dac0258b250c2229945768aaf000a213441380111a060e4c18f8b6116c603646cd8c77068e276420a81f712d2284446286510caa201c2a285410065004647d88270152001c449800d002e2dbc044807d113e0d8400f8b6d0cf22dd40098b4316d6012c592861114ca2bb4557801113b224dc4b489f30ca2195437b85450a86066c5b2831f207e2d8c06c8c77068e452409a81f711c900460038893001a005c5b780a9003e2db433c808900fa227444f8b7500262d0c5b5804b164a18445328aed155e001442684190bd617a45b080cd099e1b9c5b282e90336439c54186f7082a0f8c4f8817321ba231468788ad11562844387876302223bc42be86950fba00440a680d316c502a60038893001a005c5b7808900fa2dd4025801300922d0c5b58b250c2200145bd88d3109e019c5228a491496274449b8de711f617a4267809916da19e47598eff0dee16b489180fd05c614da04ccb7b11a6032c6808b6316ca0ba420e8f8881132dac1bf86a3003e2dea00bc007112600340098b4316d6012c592861114ca2bb4002884d0052005c00f8b6d1a7e2d941c080890d2e1abc35588c3118e02a43b487910f4e2dcc297912309b6282c506803f013102a616a800711262d0c5928b6507022dac3088a6515da0014426889f113a0ebc31d8f3308a2448c41f8a81007e2dcc29784db1416283404cc26b123a248c28785ed1b4a12cc8f14089801a001c4498d3f16ca004c01482f116c62dac0258b250c2200144268a3d16c201f444f889d0c763f8c5b9870f046608641a6852b1f1e3bc203ec007112600345b5804b164a1844002884d0111005e006801300520bc4003889316d62dec00b8007112600345b5804b164a18440098b4305e22d8c5bd806916c200144268f4100fa02263c887a725c101f60038893001a2dec1788b6300262d0c0258b25000a2134373889f113a2d941b0863b11aa006c20e912323ba29143c5803f0e1e08cc493818680d303641b88d9b1b623b3a009c007112600345b5804b164a1844002884d0f5205fc1538b6100d20bc45b1801316f63d0421680e3002f1a5c356853116d9004e0068007112601a41788b6302fe2d843d482a716d6012c5928611000a213444e8e151cde18ec1b08b65047e448c51e84170d2e115c46188c7099e2c2c0098ca30e1e08f4281873f002e128470d4069800e224c0068b6b00962c940bf8b6101b21ea41538b750c2200144268b6f00ce2dec00f8b6d06fe39bc33c80f680cf095c427404b801a001c449804b24ae2d0a025c0fb000e224c0068b6b000a012c5b08ab9214a01bc5b78edd2246019c5bd88d30d4637e45b98791113d019e0038893001a012c5b0806f214a3b745b78225000a213400f837f1d721e445b98fe3005300a4034404b844a001c449800d000a0cec79691230f16012c5bd801f00ce2dcc38787910466022405c81bf05bd019e449801f16da2dac26d85ef1416247416390c90d2e2dbc46188c71956201c1a0404b800a0034003889316d63cb4891878b109a012c5b980011e860c5c5b6404b800e224c0068b6b1e5a0894002870f0f2208cc0f986850c7a2dbc3518e9501f22d92010c5b90f1618344278a45148e292449b8d7f1bce17ac29986f91ebe4a3200ecffd1b51003600680211b320072010c04b001a00144268153008a338c010838f00ce0794929840f009d019e033802112720c0c1c7800d009600640a9810f0e56) (q (ReplayFast.packedGroup 6 0x86003888f001a3ee4026801324360014007851d0c1a205c28086490d5a05842198c15148a290c5248a4b126e25a45088de71efe008460483cf1921008647d8007111e00347dc804d24362ee45d18005109a03945aa8cd5235600841f1806108ee2e2c1c090a5166d00860068007111e3ee40268ba3161a2b445448005109a0a8460b8f23204a02d472887dd116219dc32a8d4b026604bc762824703ea0b02009c007001a003c28e860d111e3ee40268ba3000a21341cf840900222ff43568161182a01e45078b55002618f45398b371e4601a40648b8b019a0c0c1f08cbf066210ec10c910103d6124438188b08027001c4478b551f72102422f80050a3a183440b850115a2302432180fb080e00847878c16802310240008ceb1afa3cbc03c87dd1812305c04e8b54801f14040068fb9000a2134003888f001e3074009839f00ba10244788c0911a600442128bfd19d633e445680a118dd004e0068007111e003c60e85e51f720134002884d11262ee490d88d5002630246968cc91a0e22846cc876917160d841d18b3716aa46ac0148697233e2ff435986b10062076c1794031807e23545868ad1148a292c493897b11f623ac11b90d3047207540fd886c8053001c447800d1f72004c6048d99166e179469688a107462d5401f83611a0e2e2c6648769000a003c60e8bb911aa013490d8ba3161a2b4454488931eda36e45228a43149607ec0fb892712f623ec4758d671ff2018411c81d5019a03441f1894902060a8448888e117fa305c2a184b309a2126a009c005001a001c447800f183a2ee446a8fb9009a486c2808ba3109a1b842dc861f0022004c5fe85d1006219dc340868300523db45238a49149635fc6f388fb0df2066c59b815300e2020c3b48b8b16aa46ac6ba836b0f9202ca014c00d000a001c4478bb911aa3ee4026921b17462c345688a89109a1a5c35386a9005219bc65688b7024a290c52389671afe0f046c288668063001c447800d1f7201345d1800f183a2ee400288d50b72187c0098bfd109a1404008921b005222dc5238a491afe379c05983a916aa020c59b4029a0963c8a00bc5531ed9004e668869d0cf2154a008c6e1000203cc1e7811a801f0034003888f1f7201345d18b0d15a22a24002801f17fa366459b80111772003c60b8017182a20243b98013171605ec60483cf0b72237c1d489f313e227d46d98967142235fc6308dcd204a02d443081f309aa1f7484188ab082a0f8c1e083bf04d23b12009c00d000e223c0028fb90022005c60a800f177214046cc92c3166e007c5fe804d109a0cec0f6823f0026302468f86c31616230a009c0070cf2004a00bc01f17fa213401d81051811003e0068007111e00445dc85011f7236649618b370bca0134002884d016e409c60a8677001e2e2c2528013181234b40f886c305560ab4150401386da00143b9800d000e223c7dc804d17462c345688a890b72237c0cd83a913e627ec4bd8d4d1b6623ec6b3834308f611e417080d501a2080c1f483dd0e96142c40984b71959003e58c8b1d1ae6003a008c00d1f72001442680bd01190036002884d000e224c00680110026007c5b68031164a005c01b8b6f006639bc18f8b4300522d8c037807d2246012c5b08cc312c20e4c21f86d70daa17e41ae8af9118901f60038893001a00144268011002600dc5b780330c6a033a037c35911ce3caa025c03f000a1e2c2dc8371000e224c5ba8a6515da2abc4268b731a16449c1dd8a051416283426c8a1111f209ac4139025016a3c4c63a85e1229204340cb8c62806f3324319817b0f4e024a019c00d000e224c5b28031164a004c00f8b6d002229945768aaf000a2134370867911be066c019870f0f2202dc1ac839111ce3ca444f8b75082a0f445b18f3322460fdc1b083af02d61b5c2dc89f113ea27ec89d88c3142223ec0f08807204a11ec23c844507d2133c65685430d361652019c00d000e224c5b2800511be004c00f8b6d0cf200c4592801700222dcc019817f16860e0429483c7224500ce0038893001a2dcc5b2800511be004c00f8b6d0cf21b840188b25002e00444268b6120023c5431a91230a52041c5a14031801a004c0088005109a001c449863911e23cb415e925701261a145b29123168600a45b78d0316e6342c10580b314064a0a009c011001a001c4498031104e004c59286390ab62d0c4788b6500662dbc17890a50d0a2d8c5b0851f16e500ce0028007112600345bd88d30066291c6bf804b002200c40098b250c72156c5a188270166448c0378f7b16c20d8421190b91a7631d406681f312c62dca019c04b0022001c449800d0062004c592863916f6001401b8b6f11a600cc45b909307562ae42118b64806f012c0038893001a00c40098b2516f6004400282f111e200da025c011000e224c006803100262c9431c855b16f6001442688071e823d0c7ad87110f2203b2018c007112600345bd8011000a2134525803116de00cc3c8804b100e3d047ad8e6d02dd012e0028007112600345bd803116de234c52588b50d3a2db40658d01006f2d8c00d8b6480670014469884d000e224c0008f43210a2db2018ca4b141a00440068005109a001c44982f1199218cc5b187690f221ea44508b731e864a0c00d839316c9004e0038893001a2dec0088005104e004c46a88d316ca) (ReplayFast.packedGroup 6 0x11445e090d905d22f543c58fd713e227d44b48d7f0ca21efc6ba401d91fa005a00dc001236a001c4458005100e003c614880918461c3c00b889316f2077c00e8b931c524c1c227821b00350076003888b0002224c5bc91b503ca2d740028807001e30a44048c23002e407c5e082e900222134902807b00fe1c3c407880d003e0f4c60280131756077c6088adf15322c6c20b836b003a0f4403987690f261d9c5ea84cf00420d0c0fb8023133627d46a98f891fae037c5fb80952249008e003800111160044608861f000a16e44498b79236a07945ae8bc105d22134902800f1852005c00f83d3180a004c5d58adf15322c6c6bf89b71aea139428587e10f7e1f042598ec5078a09bc32b4021882e25f44bd8d7f133235d46a987e109690076003888b0002224c5bc91b503ca2d740028807001e30a44048c23002e407c5e0836b109a079c1808011240a01ec03f81df00260a1c00f83d31756304446582d70d2e0b240f98f5b0a0a00745ea401b83c23fd200bc013000246d4003888b11262de40ef81e7002230440028c3111a6005c40388111016308c614870f0fde049c99f87d5180a0f4c29f82810d3a194403f89691d0e27c413b8da917a9005e0028001000e222c0088c111862234c009889316f246d400b8c290fde1c44093933f180a0f4c29f8396802f0004003888b1862004c5d5801708be005408a8c04802f001c4458001186200446088adf15322c6c4498b79236a00145e0841d003633145218c0507a6259c4b48a110d3a352c3e28dc9077d00560028001000e222c0088c1111a62eac56f8a991636224c33c869d011622d2009c001236a001c4458893023e2de2008c001000e222c4498b79004646d2007c007111600044498b79014646d2006c71103be436c4ba8d95017d00060068fb90026076c003888f001a3ee4008801500020f3c002800f179a004c60a8bb91812237c0268ba3109a409c1368b55235643c400b8b3707c622ac78787f702ce2b641c784a50d9e0cd200ac011000e223c006800f179a3ee40268015183a007c0104015800e00344478c09001e2f347dc84a3166e188c00987170f3600445dc804d000a213400a838f060624e444386351a1a45641e7805e802b2cdc3cd8c0917162a1c5f7863509e225040248038802700140068007111e00445dc8013183a23540078bcd1f72213400a920b0c76296c4a0919a802b0034003888f00263074008800f179a3ee402680150f36128c7618f29044e18248ac8248802b0034003888f18120014426801304ea3ee40268ba3182e00445dc8c1d0036290c50880b512d229146d98a4b243623545868ad1151230540008bfd01e60f3c81280270cb2352c32a89050a8a150c02387c502663b14488885904020b02009c00d000e223c60b80111772003c5e68fb9009a2e8c002884d003e09b40098015079e008400b83e3115a0b0c45540218f36128c7618f29044e182475f8248802f2ee460488df16aa213460a90f11d7a2cdc5098b8b0c46066c4ce8d071bce18d475f86f6802b09b45aa804d1746482c52d8b8b182a19cc28f401388220602008c007111e00340078bcd1f7200144268013011a004460e4013881210346598f0f0fee0fe2008c00d000e223c7dc800f179a016460a804d000a305c1368ce3141e1da431d86351812147446980670a6a033497a400f801a001c4478fb9009a2e8c002884d0a02003c28e860d0026005c5dc839f0812008460e88d3002230245fe86ad19c6283c93f806b166e2d543db806917160c0c1c483e1066210ec880849118ce1c0c06388b1002a07aa010c00d1f72001c4478017177210241cf800f0a020014426808d141e227c5398f0f0c86066406281a3080e0c241294017802600347dc8005000e223c46f8c0903e2005c2029026802f00347dc8007111e001400988d5183a237c6048223001e14743068501109a305c00b81ad044e341c01e81b4802f0034003888f000a004c46a8c1d11be302400b86971186201c463801f17fa003c28e86ab0d5e3ee40f887dd04462cdc306804d1746039419e8b5523b200fc1c08b8b1ad225e44bf8a1111f202d43e290251e7e099c1234013800e0034007851d0c1a14047dc8005109a223c0098c1d003e2ff40108c091d7e0f3c2dc8efb0de648a44f989f113ea039449b89691afe2d5466a85e90ca2133c29f8029177233d405987dd100e1efc5178c16805300347dc804d000a21340468cb30fee0682010c00d000e223c0098c1d000a21340108bb914e60232010c00d000e223c0098c1d002e1a5c46188071f7207c43ee8223166e003c28e8501009a2e8c0028021182a136c3b9874b141636cc48e8a1d188e1c845c58b55044e00f46834021900e231c42680e5067a2d5466a91d91b1a2e2c50e897b1ad1005e0068fb90446001c007851d0c1a14040268005109a223c15f88a1113e01ac3db914d011a0f24347805b059d004e280800d1f720134002884d000e223c009802117fa000400b919f22a607c40728697182e1f7466a91ab1ca1005e0068007111e00847dc804d0026486c5dc8005001e1474306881717462c345688a89181245642dc82b7002e29145218a471492292c3408683126e259c6bf8de711f63dfc37c8193195a00a41f38469048e2064375402987820efc7a38139127624f4474826311dd)))) (q (q (ReplayFast.packedGroup 6 0x32c4002884d00223314902800b0bca073400e870f218e308c0608ebd21322d7200ec001236a001c445889316f200144268011198a002c1e985e5017e304460286991756481456f8a9916361d04262857117aa419c6d48c29158227c2007c001000e222c8da889316f2002c20880c3218e006c08f800e8037104403187ef1eb202048bf83070481004e00091b5000e222c3b487ab00262f5200bc3a125e5004e003888b0022000400291b511262de466283d31782304456f8a9916360db41d489f312f636cc6b38e47010a1d2a007c001000e222c61480131756003c8da889316f2002c20880c3218e2e4c0088005109a33141e98c051782481460888ab115a1f748bf8167110a0c1c19c823f07422cfc09e819b0036005c056880710122fdc46280a71845006e11f8c110d2e1a6486088c317ee0b545858de308c5004e003888b00022eac00791b511262de400584110186431c5c98011000a213466283d3180a2f049028c1115be2a6458d8c3120f61a740518a43008630a44b48a1117aa202c6a587ab12321f12007c001000e222c5c991b511262de40088cc51782002c5ae800f018a004c5458c3109f201540518c28801f003c4038001000e222c5e0800516ba0ba48da889316f2002c20880c3218e01945c98011109a48146088b3f07664b4c82480751756006c20b89951f11004e000800f100e001c4458b9317822d741b5800505d246d44498b790016104406190c70022213466283d3180a48146088adf15320314545833717562214183841700ea006c4f78a19132a01841f3801d17aa004c2608bf701023acc2398c28803b2f045ae82e9218e2134280878b192236a46ba8bf70d2e1f74465873d23a6029c3dd401b8002001c4458b9317820dac8da889316f200446628c051822315c37892710a0a07cc7b9876717aa133c27a861f12a22fda007c001000e222c5c98bc116ba0dac4498b79001610440618011000a21348da8cc507a630149028c11001e2f543c585b90166008450e8a2317ee25ec6d98de71b7636a40528c230d2e2cfc0628a8b066e2eac44283071ace449471c400f8002001c4458bc1000a2d7417491b511262de400584110186431c0328b93002221349028c110c92003c5fb8013167e0ecc969823b067201d40b3904909d213047ac88af175612bc61487dd082e14fc7c487c31942265200bc001000e222c0088c1115be2a6458d86f71d7627ba009c41100ca18dc0628337110a1a1c93784e9098212bc04089e8801f0004003888b236a224c5bc800b0822030c8638bc100220014426920518222b7c54c8b1b0c161a646ef8b3f018a2a2c19b8bab060e01d426080810e821cfc61487dd0ed23aec50c8d8c80170004003888b0022304456f8a991636224c5bc91b5000a21340e481e503ce2d740098bab002e007c60283d3001e006c5fb8c370d32002c3a2870f003a2e4c01192051782377c20b836b00422f543c98315029a009462b86f112ca14141a285e90ca207dc06d8a26804b0dac20b82e913de25544ca8eb323e616c42db876d1202312c01781fb045d008e38781e50812407c4b888ab2202051465887350aea058c98e848c803b0004003888b11262de400e8cb3000e222c449800116f20c0c8da800b0e1e00446088017003e301400d8bf70d3230dc00783d300262eac0f28b5d03ce0014426920517820ba40108bd50f260c542088113167e066c37b89f113f625a447d865515060edc7c440219fae287c059401d800e222c449800116f20c0c00580111822005c00f8c0500362fdc34c8c37001e0f4c0098bab15be2a6458d91b5000a21343ee87ef100232c46148f9102263aec59f864513de00745ea85b91dfe1bd40c69205087e344a00ec1e500921ce439a870f00a214f4277910c80170004003888b0022304400b801f180a006c5fb8699186e003c4498b79236a07945ae8005184600743ba8ed706062f5400588ab19621cc439a8739022638a402486451f75002e003888b0002006c5fb8c230022304400b801f180a1a64007889316f246d40f28b5d000a1dd461b8e2109be138400e830307a6004c5d581df15be2a6458d884d08120ca49028bc10016033401589d913ba24dc4b48c7d13e619547c3874d23e604d4472885e8037000400b801f002646d4003888b11262de40ef81e5000a21340f0801b003a0c0c7148783218e1cc439580ef06520cb445780af02ba052c36b89b4803b001c445800111262de48da81e516ba00146118775001e004400b801f07a630140098bab18222b7c54c8b1b172636ec5028a0d12d2284441392711782102405188ab18521f7465880b5204a158c3e2814d18c6099c6a5869f1895006e00091b5000e222c4498b7903be07840f2888d1c5a0c2403a912500ae2b82007c001236a001c445889316f2077c0028807001e30a44048c230e1e006c00e913d00422fdc0f080248043001c000888b0022304440391b5002e00140078c291012308c00d889316f2079400e81451ee62f5430f85b90e1e1d843b481df227a133c407880d003e0f4c602801317562d7456f86990bd227644ee893712d226dc4f986590caa14447eb86f5026600fc036401d8036005c000800711160014403800f1852202461191b50e1e004400f83d3180a224c5bc81e516ba077c6088e2903c22fdc34c801d087e) (q (ReplayFast.packedGroup 5 0x1c44580111822224c5bc91b5000a21349028bc1198a30141e9800900060f8c1ff840f08223e44658800d167e004c5ae838b001e1d0c02784c50089003e0008007111646d44498b7900120c0c00280110016213466283d30006104465883ff081e3e440068c11240a2f0460283e3167e004c5ae838b04761e0c61491db042602446d18bab0ed21eac0078bd50c8e1a5c3008660801b0c0c1c691fd0182431c3a0873d098a130c03a90db001a071c1ab82cd0509004e174862303362a0c4ce8de707521bdc5ea86970d3213145fb87410e86220429090c68007001c445889300022de400483030022001442691b5198a0f4c5e092050016304456f8a9924a60cdc1988b5d01620d841c682e9167e04f40cd811f17560084873847d04fa106c1f383e91d4e000c37d84b113ea004c00f8d7f0fba308c43587691a090086003888b000200148da889316f20044004800b06060cdc198838d023e2eac09e8b3f016233141e98bc1182226644ce89d11bce178c1d484b117aa007c7848c22803f00048da800b000e222c4498b79002632c406190c70e7e1da40a687dd010230a45e08011182200241818331071a2cfc0cd813d000a494c5ae82e906c2213466283d3180a481456f8a99101200b40078ea3143a288c34f83e71b66379c36292b680270004003888b236a002c0408c2911262de40048303066e0cc41c68ad324a60044002884d198a301460887410e86220438787150e261da461187bb246e06dc5d5800f0d2e1a647aa8bf6801f00144048001000e222c5e0801118222cfc0cd813d109a46d44498b79198a0f4c602920515be2a6458d80348013001400091b5000e222c4498b79002233140058b93001e32c4004801d066e0cc408c80810e821d0c614870f0e2a431c611809f018220240db8b3f0766004c5d5401d9962220c3a0825d115d002600091b5001e32c400580071116224c5bc8f910012220c1838309012e1d02004c007111600044498b7907fe2eac1f191b5001e32c45c98bc1002200144269205001600743878711218e308c61480091d7a20243a18b5d0026007c59f401d800e222c000801d17ee2e4c5e0889316f20ffc5d584171f22157c1f18005236a0044005884d198a0f4c0078cb1240a30443a0873d110e12c4262876903c22f540108b3f00462d74174836b155a01841308999038e25ec4af4023800e000444580111822187c00285b9109a46d44498b79198a0f4c5e092050016089484c80b10bc627344e9804113d635fc17383bf051a21aa010c19b06da03fa00fc0c121310076000800711162e4c5e0889316f20ffc5d584171f22103c1f191b5001e) (ReplayFast.packedGroup 3 0x117c002880b0029003e003888b112600045bc800b236a004c0078cb080270004003888b11262de4659800280130004003888b11262de400184091156001c4458005000246d44498b790022304400580030012102465880c3218e1cfc2608075060e003e8bf800d8002001c445889316f225c400140099e6a30a42048bd5003216e430f800d0fba200465880c3218e01d439f849d09623104004800f16b900262048017008a0022007cb93044a1e2c0078c231012449c5058db304d628747898865167e0b641ce8e62801f167c3af400d8e7a1d0c3898d2f115d0026204839b24a60cc4439888300ee1cf2001c00b0002))) (q (ReplayFast.packedGroup 2 0x1600080071116224c5bc80030812002c00891b5001e220c0028f5912ea006c34a4005800e222c000889316f2003c1828309060e22144418c29001a002400091b500261ccc4018cb1000e222c4498b7900061024002884d18de058c0b38c0506f600546188017263a3f7a00bc0751d3a4bf446140158006) (q (ReplayFast.packedGroup 1 0x1c445889316f2000c204800b236a0014400800d0e82220c029400d800246d4002880100ca0024003888b11262de4001840900160044144801d0231) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095567 : (runProg 6 (evenMask 217) (s1095567,get4 s1095567 0) p1095567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h106 h123 h125 h126 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095567 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z2796 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z911,Z3778,Z911,Z911⟩,⟨(R u126 Z1516 126),Z4135,(R u126 Z1516 126),(R u126 Z1516 126)⟩,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2942 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3921,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1615,Z2340⟩,⟨⟨Z534,Z3352,Z534,Z534⟩,⟨Z1215,(R Z3994 u106 106),Z1215,Z1215⟩,Z1799,Z2472⟩,⟨⟨(R u71 Z723 71),Z3579,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1392,Z4065,Z1392,Z1392⟩,(R u70 Z1951 70),Z2660⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2821,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z949,Z3830,Z949,Z949⟩,⟨Z1540,Z4154,Z1540,Z1540⟩,Z2235⟩,⟨⟨(R u65 Z402 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z3940,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2387⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨Z1297,Z4014,Z1297,Z1297⟩,Z1833,Z2537⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,⟨Z1415,Z4082,Z1415,Z1415⟩,(R u71 Z1999 71),Z2684⟩⟩,⟨⟨⟨Z162,Z2850,Z162,Z162⟩,⟨Z981,Z3881,Z981,Z981⟩,Z1569,(R Z2270 u106 106)⟩,⟨⟨Z450,Z3257,Z450,Z450⟩,⟨Z1132,Z3956,Z1132,Z1132⟩,Z1722,Z2413⟩,⟨⟨Z619,Z3469,Z619,Z619⟩,⟨Z1339,Z4031,Z1339,Z1339⟩,Z1860,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z834 65),Z3665,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4099,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2049,Z2704⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2880,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,Z1589,Z2307⟩,⟨⟨Z500,Z3317,Z500,Z500⟩,⟨Z1172,Z3974,Z1172,Z1172⟩,Z1763,Z2435⟩,⟨⟨(R u70 Z673 70),Z3519,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4048,Z1375,Z1375⟩,(R u6 Z1909 6),(R Z2642 u123 123)⟩,⟨⟨Z882,Z3724,Z882,Z882⟩,⟨(R Z1480 u125 125),(R Z4117 u106 106),(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u58 Z2137 58),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2807,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3789,Z924,Z924⟩,⟨(R u126 Z1520 126),Z4140,(R u126 Z1520 126),(R u126 Z1520 126)⟩,Z2223⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u58 (R u57 Z2948 57) 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1056 u69 69),Z3925,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1635 u128 128),(R u126 Z2358 126)⟩,⟨⟨Z551,Z3375,Z551,Z551⟩,⟨(R u121 Z1252 121),Z3999,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1809,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3594,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1402,Z4069,Z1402,Z1402⟩,(R u7 Z1965 7),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2834,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z958,Z3854,Z958,Z958⟩,⟨Z1545,Z4159,Z1545,Z1545⟩,Z2239⟩,⟨⟨(R u65 Z409 65),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1100 70),Z3944,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2392⟩,⟨⟨Z584,Z3430,Z584,Z584⟩,⟨Z1306,Z4018,Z1306,Z1306⟩,Z1837,Z2568⟩,⟨⟨Z787,Z3641,Z787,Z787⟩,⟨Z1419,Z4086,Z1419,Z1419⟩,(R u71 Z2004 71),Z2688⟩⟩,⟨⟨⟨Z188,Z2856,Z188,Z188⟩,⟨Z987,Z3885,Z987,Z987⟩,Z1573,Z2276⟩,⟨⟨(R Z472 u106 106),(R (R Z3262 u123 123) u128 128),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1146 71),Z3960,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1743 u106 106),Z2418⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1347 u59 59),Z4035,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1875 u5 5),Z2613⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,⟨Z1456,Z4104,Z1456,Z1456⟩,Z2060,Z2727⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z3909,Z1022,Z1022⟩,Z1599,Z2317⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨Z1181,Z3981,Z1181,Z1181⟩,Z1774,Z2449⟩,⟨⟨(R u70 Z679 70),Z3534,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,(R Z4052 u106 106),Z1379,Z1379⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨Z892,Z3739,Z892,Z892⟩,⟨Z1484,(R Z4122 u106 106),Z1484,Z1484⟩,(R (R Z2191 u41 41) u59 59),(R Z2778 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3803,Z931,Z931⟩,⟨(R u126 Z1526 126),Z4144,(R u126 Z1526 126),(R u126 Z1526 126)⟩,Z2227⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u58 (R u57 Z2955 57) 58),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3929,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1639 u128 128),(R u126 Z2369 126)⟩,⟨⟨Z560,Z3382,Z560,Z560⟩,⟨(R u121 Z1260 121),Z4003,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1824,(R u121 Z2519 121)⟩,⟨⟨Z746,Z3603,Z746,Z746⟩,⟨Z1406,Z4073,Z1406,Z1406⟩,(R u7 Z1977 7),Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z3861,Z973,Z973⟩,⟨Z1550,Z4166,Z1550,Z1550⟩,Z2243⟩,⟨⟨Z421,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z421,Z421⟩,⟨Z1110,Z3948,Z1110,Z1110⟩,Z1693,Z2396⟩,⟨⟨Z593,Z3436,Z593,Z593⟩,⟨(R Z1317 u122 122),Z4022,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1842,Z2574⟩,⟨⟨(R u1 Z804 1),Z3652,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1423,(R Z4091 u106 106),Z1423,Z1423⟩,Z2019,Z2693⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2862,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z994,Z3897,Z994,Z994⟩,Z1579,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z477,Z3271,Z477,Z477⟩,⟨(R u71 Z1153 71),Z3965,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1747,Z2422⟩,⟨⟨(R u6 Z647 6),Z3501,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4039,Z1354,Z1354⟩,Z1886,(R Z2619 u59 59)⟩,⟨⟨Z858,Z3710,Z858,Z858⟩,⟨Z1465,Z4108,Z1465,Z1465⟩,(R u121 Z2102 121),Z2739⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2891,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3913,Z1034,Z1034⟩,Z1604,(R Z2326 u125 125)⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨Z1196,Z3985,Z1196,Z1196⟩,Z1780,Z2455⟩,⟨⟨(R u7 Z697 7),Z3563,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1383,Z4056,Z1383,Z1383⟩,(R u70 Z1938 70),Z2652⟩,⟨⟨Z897,Z3759,Z897,Z897⟩,⟨Z1493,Z4126,Z1493,Z1493⟩,(R (R Z2196 u41 41) u59 59),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3826,Z939,Z939⟩,⟨Z1536,Z4149,Z1536,Z1536⟩,Z2231⟩,⟨⟨(R u1 Z379 1),(R Z3077 u59 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z3933,Z1079,Z1079⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨Z568,Z3390,Z568,Z568⟩,⟨(R u58 Z1287 58),Z4008,(R u58 Z1287 58),(R u58 Z1287 58)⟩,Z1828,(R u121 Z2528 121)⟩,⟨⟨Z755,Z3616,Z755,Z755⟩,⟨Z1411,Z4078,Z1411,Z1411⟩,(R u71 Z1991 71),Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2845,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z3866,Z977,Z977⟩,Z1564,Z2259⟩,⟨⟨Z433,(R (R Z3234 u59 59) u61 61),Z433,Z433⟩,⟨(R u7 Z1122 7),Z3952,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,Z2409⟩,⟨⟨(R Z602 u5 5),Z3443,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),Z4026,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1849,Z2586⟩,⟨⟨(R u65 Z826 65),Z3658,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1436,Z4095,Z1436,Z1436⟩,Z2028,Z2697⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2872,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z3901,Z1000,Z1000⟩,Z1584,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z484,Z3281,Z484,Z484⟩,⟨Z1163,Z3970,Z1163,Z1163⟩,Z1752,Z2430⟩,⟨⟨(R u70 Z664 70),Z3510,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1371 u123 123),Z4043,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨Z875,Z3718,Z875,Z875⟩,⟨(R Z1476 u125 125),(R Z4113 u106 106),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2109 121),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z2907 u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,(R Z3917 u106 106),Z1041,Z1041⟩,Z1610,Z2330⟩,⟨⟨Z526,Z3337,Z526,Z526⟩,⟨Z1210,Z3990,Z1210,Z1210⟩,Z1794,Z2460⟩,⟨⟨(R u71 Z714 71),Z3574,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z4060,Z1387,Z1387⟩,(R u70 Z1946 70),Z2656⟩,⟨⟨Z902,Z3763,Z902,Z902⟩,⟨(R u126 Z1511 126),Z4131,(R u126 Z1511 126),(R u126 Z1511 126)⟩,Z2203,(R u126 Z2790 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z2797 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z3784,Z913,Z913⟩,⟨(R u126 Z1517 126),Z4136,(R u126 Z1517 126),(R u126 Z1517 126)⟩,(R Z2220 u123 123)⟩,⟨⟨Z315,(R u121 Z2943 121),Z315,Z315⟩,⟨(R Z1053 u69 69),Z3922,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1616,Z2342⟩,⟨⟨Z537,Z3353,Z537,Z537⟩,⟨(R u121 Z1246 121),Z3995,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1800,Z2474⟩,⟨⟨(R u71 Z726 71),Z3589,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1393,(R Z4066 u106 106),Z1393,Z1393⟩,Z1952,Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z950,Z3831,Z950,Z950⟩,⟨Z1541,Z4155,Z1541,Z1541⟩,Z2236⟩,⟨⟨(R u65 Z403 65),(R (R Z3102 u122 122) u123 123),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z3941,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨Z1298,Z4015,Z1298,Z1298⟩,Z1834,Z2541⟩,⟨⟨Z777,Z3623,Z777,Z777⟩,⟨Z1416,Z4083,Z1416,Z1416⟩,(R u71 Z2000 71),Z2685⟩⟩,⟨⟨⟨Z163,Z2853,Z163,Z163⟩,⟨Z984,Z3882,Z984,Z984⟩,Z1570,(R Z2271 u106 106)⟩,⟨⟨Z453,(R (R (R Z3258 u123 123) u125 125) u128 128),Z453,Z453⟩,⟨(R u71 Z1139 71),(R Z3957 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2414⟩,⟨⟨Z622,Z3470,Z622,Z622⟩,⟨(R (R Z1344 u25 25) u59 59),Z4032,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z835 65),Z3672,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4101,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2051,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2881,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1009,Z3906,Z1009,Z1009⟩,Z1591,Z2309⟩,⟨⟨Z503,Z3318,Z503,Z503⟩,⟨Z1174,Z3977,Z1174,Z1174⟩,Z1769,Z2438⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,Z4049,Z1376,Z1376⟩,(R u6 Z1914 6),(R Z2644 u123 123)⟩,⟨⟨Z884,Z3733,Z884,Z884⟩,⟨Z1481,(R Z4118 u106 106),Z1481,Z1481⟩,(R Z2139 u41 41),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2808,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3791,Z926,Z926⟩,⟨(R u126 Z1522 126),Z4141,(R u126 Z1522 126),(R u126 Z1522 126)⟩,Z2224⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 (R u57 Z2949 57) 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3926,Z1057,Z1057⟩,(R Z1636 u128 128),Z2359⟩,⟨⟨Z552,Z3376,Z552,Z552⟩,⟨(R u121 Z1255 121),Z4000,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1820,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3595,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1403,Z4070,Z1403,Z1403⟩,(R u7 Z1971 7),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2837,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z959,Z3858,Z959,Z959⟩,⟨Z1546,Z4161,Z1546,Z1546⟩,Z2240⟩,⟨⟨(R u65 Z411 65),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1102 70),Z3945,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2393⟩,⟨⟨Z586,Z3432,Z586,Z586⟩,⟨Z1307,Z4019,Z1307,Z1307⟩,Z1839,Z2570⟩,⟨⟨Z789,Z3644,Z789,Z789⟩,⟨Z1420,Z4087,Z1420,Z1420⟩,Z2005,Z2689⟩⟩,⟨⟨⟨Z189,Z2857,Z189,Z189⟩,⟨Z988,Z3886,Z988,Z988⟩,Z1575,Z2278⟩,⟨⟨(R Z473 u106 106),(R (R Z3263 u123 123) u125 125),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1148 71),Z3962,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1744 u106 106),Z2419⟩,⟨⟨(R Z630 u69 69),Z3489,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1349,Z4036,Z1349,Z1349⟩,Z1879,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z847,Z3691,Z847,Z847⟩,⟨Z1457,Z4105,Z1457,Z1457⟩,Z2061,Z2729⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2885,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3910,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1601,Z2320⟩,⟨⟨Z510,Z3322,Z510,Z510⟩,⟨Z1184,Z3982,Z1184,Z1184⟩,Z1775,Z2450⟩,⟨⟨Z686,Z3543,Z686,Z686⟩,⟨Z1380,Z4053,Z1380,Z1380⟩,(R u6 Z1925 6),Z2648⟩,⟨⟨Z894,Z3742,Z894,Z894⟩,⟨Z1486,Z4123,Z1486,Z1486⟩,(R (R Z2193 u41 41) u59 59),(R Z2779 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3806,Z933,Z933⟩,⟨Z1528,Z4146,Z1528,Z1528⟩,Z2228⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u58 (R u57 Z2956 57) 58),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3930,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1640,(R u126 Z2371 126)⟩,⟨⟨Z562,Z3384,Z562,Z562⟩,⟨(R u121 Z1261 121),Z4004,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1825,(R u121 Z2522 121)⟩,⟨⟨Z749,Z3613,Z749,Z749⟩,⟨Z1408,Z4074,Z1408,Z1408⟩,(R u7 Z1978 7),Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z3862,Z974,Z974⟩,Z1553,Z2255⟩,⟨⟨Z424,Z3211,Z424,Z424⟩,⟨(R u7 Z1116 7),Z3949,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1695,Z2398⟩,⟨⟨Z596,Z3437,Z596,Z596⟩,⟨(R Z1318 u122 122),Z4023,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1846,Z2579⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3653,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1426,Z4092,Z1426,Z1426⟩,Z2022,Z2694⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2863,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z996,Z3898,Z996,Z996⟩,Z1581,(R Z2298 u41 41)⟩,⟨⟨Z478,Z3272,Z478,Z478⟩,⟨(R u71 Z1155 71),Z3966,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,Z2424⟩,⟨⟨(R u6 Z648 6),Z3503,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,Z4040,Z1356,Z1356⟩,Z1889,Z2623⟩,⟨⟨Z860,Z3712,Z860,Z860⟩,⟨Z1466,Z4109,Z1466,Z1466⟩,(R u121 Z2104 121),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2897,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3914,Z1035,Z1035⟩,Z1607,(R Z2327 u125 125)⟩,⟨⟨Z521,Z3331,Z521,Z521⟩,⟨Z1200,Z3986,Z1200,Z1200⟩,Z1784,Z2456⟩,⟨⟨(R u7 Z703 7),Z3564,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4057,Z1384,Z1384⟩,(R u70 Z1940 70),Z2653⟩,⟨⟨Z898,Z3760,Z898,Z898⟩,⟨(R Z1505 u62 62),Z4127,(R Z1505 u62 62),(R Z1505 u62 62)⟩,Z2197,Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3827,Z942,Z942⟩,⟨Z1537,Z4150,Z1537,Z1537⟩,Z2232⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3098,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1086 70),Z3934,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1661 u41 41) u49 49),Z2384⟩,⟨⟨Z574,Z3401,Z574,Z574⟩,⟨(R u58 Z1289 58),Z4009,(R u58 Z1289 58),(R u58 Z1289 58)⟩,Z1829,(R u121 Z2529 121)⟩,⟨⟨Z758,Z3617,Z758,Z758⟩,⟨Z1412,(R Z4079 u106 106),Z1412,Z1412⟩,(R u71 Z1993 71),Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2846,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z3868,Z978,Z978⟩,Z1565,Z2266⟩,⟨⟨Z434,(R Z3235 u61 61),Z434,Z434⟩,⟨(R u7 Z1127 7),Z3953,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,Z2410⟩,⟨⟨Z610,Z3445,Z610,Z610⟩,⟨Z1322,Z4027,Z1322,Z1322⟩,Z1850,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3660,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1442,Z4096,Z1442,Z1442⟩,Z2034,Z2698⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2873,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,Z3902,Z1001,Z1001⟩,Z1585,Z2303⟩,⟨⟨Z490,Z3282,Z490,Z490⟩,⟨Z1167,Z3971,Z1167,Z1167⟩,Z1754,Z2432⟩,⟨⟨(R u70 Z667 70),Z3512,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1372 u123 123),Z4044,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1901 u69 69),Z2632⟩,⟨⟨Z876,Z3719,Z876,Z876⟩,⟨(R Z1477 u125 125),(R Z4114 u106 106),(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2112 u106 106),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z2909 u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,(R Z3918 u106 106),Z1043,Z1043⟩,Z1612,Z2331⟩,⟨⟨Z527,Z3339,Z527,Z527⟩,⟨Z1212,Z3991,Z1212,Z1212⟩,Z1795,Z2461⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,Z4062,Z1388,Z1388⟩,(R u70 Z1947 70),Z2657⟩,⟨⟨Z903,Z3764,Z903,Z903⟩,⟨Z1512,Z4132,Z1512,Z1512⟩,Z2205,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2802,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z916,Z3786,Z916,Z916⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2944 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3923,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1624,(R Z2355 u62 62)⟩,⟨⟨Z549,Z3372,Z549,Z549⟩,⟨(R u121 Z1249 121),Z3996,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1801,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3591,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1394,Z4067,Z1394,Z1394⟩,Z1958,Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z3832,Z951,Z951⟩,⟨Z1543,Z4157,Z1543,Z1543⟩,Z2237⟩,⟨⟨(R u65 Z405 65),(R (R Z3104 u122 122) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3942,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨Z1300,Z4016,Z1300,Z1300⟩,Z1835,Z2560⟩,⟨⟨Z784,Z3632,Z784,Z784⟩,⟨Z1417,Z4084,Z1417,Z1417⟩,(R u71 Z2002 71),Z2686⟩⟩,⟨⟨⟨Z164,Z2854,Z164,Z164⟩,⟨Z985,Z3883,Z985,Z985⟩,Z1571,(R Z2272 u106 106)⟩,⟨⟨Z459,(R (R (R Z3259 u123 123) u125 125) u128 128),Z459,Z459⟩,⟨(R u71 Z1142 71),(R Z3958 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,Z2415⟩,⟨⟨Z625,Z3472,Z625,Z625⟩,⟨(R (R Z1345 u25 25) u59 59),Z4033,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1869,Z2594⟩,⟨⟨(R u65 Z837 65),Z3684,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R (R Z1454 u25 25) u61 61),(R Z4102 u106 106),(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2054,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2882,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z3907,Z1013,Z1013⟩,Z1595,Z2311⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,⟨Z1176,Z3978,Z1176,Z1176⟩,Z1772,Z2444⟩,⟨⟨(R u70 Z676 70),Z3528,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4050,Z1377,Z1377⟩,(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨Z886,Z3735,Z886,Z886⟩,⟨Z1482,(R Z4119 u106 106),Z1482,Z1482⟩,Z2170,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2809,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3792,Z928,Z928⟩,⟨(R u126 Z1523 126),Z4142,(R u126 Z1523 126),(R u126 Z1523 126)⟩,Z2225⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u58 (R u57 Z2950 57) 58),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),Z3927,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1637 u128 128),(R u126 Z2363 126)⟩,⟨⟨Z553,Z3378,Z553,Z553⟩,⟨(R u121 Z1257 121),Z4001,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1821,(R Z2487 u128 128)⟩,⟨⟨Z739,Z3596,Z739,Z739⟩,⟨Z1404,Z4071,Z1404,Z1404⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2838,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z3859,Z970,Z970⟩,⟨Z1547,Z4162,Z1547,Z1547⟩,Z2241⟩,⟨⟨(R u65 Z412 65),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1103 70),Z3946,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2394⟩,⟨⟨Z587,Z3433,Z587,Z587⟩,⟨Z1309,Z4020,Z1309,Z1309⟩,Z1840,Z2571⟩,⟨⟨Z791,Z3645,Z791,Z791⟩,⟨Z1421,Z4089,Z1421,Z1421⟩,Z2011,Z2690⟩⟩,⟨⟨⟨Z190,Z2859,Z190,Z190⟩,⟨Z990,Z3895,Z990,Z990⟩,Z1576,Z2280⟩,⟨⟨Z474,Z3269,Z474,Z474⟩,⟨(R u71 Z1150 71),Z3963,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1745 u106 106),Z2420⟩,⟨⟨Z633,Z3498,Z633,Z633⟩,⟨Z1350,(R Z4037 u106 106),Z1350,Z1350⟩,Z1880,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z849,Z3707,Z849,Z849⟩,⟨Z1460,Z4106,Z1460,Z1460⟩,Z2062,Z2736⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2886,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3911,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1602,(R Z2323 u125 125)⟩,⟨⟨Z512,Z3324,Z512,Z512⟩,⟨Z1187,Z3983,Z1187,Z1187⟩,Z1777,Z2451⟩,⟨⟨(R u7 Z691 7),Z3545,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1381,Z4054,Z1381,Z1381⟩,Z1926,Z2650⟩,⟨⟨Z895,Z3756,Z895,Z895⟩,⟨Z1487,Z4124,Z1487,Z1487⟩,(R (R Z2194 u41 41) u59 59),(R u126 Z2781 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3817,Z935,Z935⟩,⟨Z1534,Z4147,Z1534,Z1534⟩,Z2229⟩,⟨⟨Z368,(R (R u58 Z2972 58) u62 62),Z368,Z368⟩,⟨(R u6 Z1076 6),Z3931,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1644 1),(R Z2377 u106 106)⟩,⟨⟨Z563,Z3385,Z563,Z563⟩,⟨Z1263,Z4006,Z1263,Z1263⟩,Z1826,(R u121 Z2523 121)⟩,⟨⟨Z751,Z3614,Z751,Z751⟩,⟨Z1409,Z4076,Z1409,Z1409⟩,Z1979,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2843,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z3863,Z975,Z975⟩,Z1561,Z2257⟩,⟨⟨Z425,(R (R Z3232 u59 59) u61 61),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3950,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1696,Z2399⟩,⟨⟨Z599,Z3439,Z599,Z599⟩,⟨(R Z1319 u122 122),Z4024,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1847,Z2580⟩,⟨⟨(R u65 Z821 65),Z3654,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1428,Z4093,Z1428,Z1428⟩,Z2023,Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z3899,Z998,Z998⟩,Z1582,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z480,Z3273,Z480,Z480⟩,⟨(R u71 Z1156 71),Z3967,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,Z2425⟩,⟨⟨(R u6 Z650 6),Z3508,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1360,Z4041,Z1360,Z1360⟩,Z1892,Z2624⟩,⟨⟨Z870,Z3713,Z870,Z870⟩,⟨Z1468,Z4110,Z1468,Z1468⟩,(R u121 Z2106 121),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2898,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3915,Z1037,Z1037⟩,Z1608,(R Z2328 u125 125)⟩,⟨⟨Z522,Z3333,Z522,Z522⟩,⟨Z1204,Z3988,Z1204,Z1204⟩,Z1786,Z2457⟩,⟨⟨(R u7 Z704 7),Z3566,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4058,Z1385,Z1385⟩,(R u70 Z1941 70),Z2654⟩,⟨⟨Z899,Z3761,Z899,Z899⟩,⟨(R Z1507 u62 62),Z4128,(R Z1507 u62 62),(R Z1507 u62 62)⟩,Z2200,(R u126 Z2787 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2818,Z35,Z35⟩,⟨Z945,Z3828,Z945,Z945⟩,⟨Z1538,Z4152,Z1538,Z1538⟩,Z2233⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z3937,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨Z575,Z3410,Z575,Z575⟩,⟨(R Z1290 u25 25),Z4010,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1830,(R u121 Z2531 121)⟩,⟨⟨Z760,Z3618,Z760,Z760⟩,⟨Z1413,Z4080,Z1413,Z1413⟩,(R u71 Z1994 71),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2847,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z3875,Z979,Z979⟩,Z1566,Z2268⟩,⟨⟨Z437,(R Z3236 u59 59),Z437,Z437⟩,⟨(R u7 Z1129 7),Z3954,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1716,Z2411⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨Z1328,Z4028,Z1328,Z1328⟩,Z1851,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3661,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1449 u25 25),Z4097,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2035,Z2700⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2875,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z3903,Z1002,Z1002⟩,Z1586,Z2304⟩,⟨⟨Z493,Z3283,Z493,Z493⟩,⟨Z1168,Z3972,Z1168,Z1168⟩,Z1758,Z2433⟩,⟨⟨(R u70 Z668 70),Z3514,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4045,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1902 u69 69),Z2639⟩,⟨⟨Z878,Z3721,Z878,Z878⟩,⟨(R Z1478 u125 125),(R Z4115 u106 106),(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2135,Z2753⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z2910 u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3919,Z1045,Z1045⟩,Z1613,Z2333⟩,⟨⟨Z528,Z3341,Z528,Z528⟩,⟨Z1213,Z3992,Z1213,Z1213⟩,Z1797,Z2462⟩,⟨⟨(R u71 Z720 71),Z3577,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,Z4063,Z1389,Z1389⟩,(R u70 Z1949 70),Z2658⟩,⟨⟨Z905,Z3775,Z905,Z905⟩,⟨Z1513,Z4133,Z1513,Z1513⟩,Z2214,(R u126 Z2793 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z919,Z3787,Z919,Z919⟩,⟨Z1519,Z4139,Z1519,Z1519⟩,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1055 u69 69),Z3924,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1634,Z2357⟩,⟨⟨Z550,Z3373,Z550,Z550⟩,⟨(R u121 Z1251 121),Z3998,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1803,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3593,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1395,Z4068,Z1395,Z1395⟩,(R u7 Z1962 7),Z2664⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z957,Z3847,Z957,Z957⟩,⟨Z1544,Z4158,Z1544,Z1544⟩,Z2238⟩,⟨⟨(R u65 Z408 65),(R u126 Z3204 126),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1099 70),Z3943,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2390⟩,⟨⟨Z583,Z3427,Z583,Z583⟩,⟨Z1301,Z4017,Z1301,Z1301⟩,Z1836,(R Z2564 u49 49)⟩,⟨⟨Z786,Z3637,Z786,Z786⟩,⟨Z1418,Z4085,Z1418,Z1418⟩,(R u71 Z2003 71),Z2687⟩⟩,⟨⟨⟨Z187,Z2855,Z187,Z187⟩,⟨Z986,Z3884,Z986,Z986⟩,Z1572,(R Z2275 u106 106)⟩,⟨⟨(R Z469 u106 106),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1144 71),Z3959,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1741 u106 106),Z2416⟩,⟨⟨(R Z627 u69 69),Z3479,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4034,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1874 u5 5),Z2601⟩,⟨⟨Z840,Z3686,Z840,Z840⟩,⟨Z1455,Z4103,Z1455,Z1455⟩,Z2059,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2883,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,Z3908,Z1019,Z1019⟩,Z1597,Z2315⟩,⟨⟨Z506,Z3320,Z506,Z506⟩,⟨Z1178,Z3980,Z1178,Z1178⟩,Z1773,Z2445⟩,⟨⟨(R u70 Z677 70),Z3531,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4051,Z1378,Z1378⟩,(R u6 Z1921 6),(R Z2646 u123 123)⟩,⟨⟨Z889,Z3737,Z889,Z889⟩,⟨Z1483,(R Z4120 u106 106),Z1483,Z1483⟩,Z2188,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2810,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3801,Z929,Z929⟩,⟨(R u126 Z1525 126),Z4143,(R u126 Z1525 126),(R u126 Z1525 126)⟩,Z2226⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u58 (R u57 Z2954 57) 58),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),Z3928,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1638 u128 128),(R u126 Z2365 126)⟩,⟨⟨Z557,Z3380,Z557,Z557⟩,⟨(R u121 Z1258 121),Z4002,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1823,(R u121 Z2516 121)⟩,⟨⟨Z745,Z3598,Z745,Z745⟩,⟨Z1405,Z4072,Z1405,Z1405⟩,(R u7 Z1976 7),Z2674⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z3860,Z972,Z972⟩,⟨Z1549,Z4164,Z1549,Z1549⟩,Z2242⟩,⟨⟨Z417,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z417,Z417⟩,⟨Z1105,Z3947,Z1105,Z1105⟩,Z1687,Z2395⟩,⟨⟨Z590,Z3434,Z590,Z590⟩,⟨Z1312,(R Z4021 u106 106),Z1312,Z1312⟩,Z1841,Z2573⟩,⟨⟨Z792,Z3651,Z792,Z792⟩,⟨Z1422,Z4090,Z1422,Z1422⟩,Z2016,Z2691⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2861,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z993,Z3896,Z993,Z993⟩,Z1578,Z2285⟩,⟨⟨Z475,Z3270,Z475,Z475⟩,⟨(R u71 Z1152 71),Z3964,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,Z2421⟩,⟨⟨(R u6 Z641 6),Z3500,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1353,Z4038,Z1353,Z1353⟩,Z1883,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z856,Z3708,Z856,Z856⟩,⟨Z1462,Z4107,Z1462,Z1462⟩,Z2063,Z2738⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2888,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3912,Z1032,Z1032⟩,Z1603,(R Z2325 u125 125)⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,⟨Z1194,Z3984,Z1194,Z1194⟩,Z1778,Z2453⟩,⟨⟨(R u7 Z694 7),Z3546,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1382,Z4055,Z1382,Z1382⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z896,Z3758,Z896,Z896⟩,⟨Z1492,Z4125,Z1492,Z1492⟩,(R Z2195 u59 59),(R u126 Z2784 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3823,Z937,Z937⟩,⟨Z1535,Z4148,Z1535,Z1535⟩,Z2230⟩,⟨⟨(R u1 Z370 1),Z3052,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3932,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,⟨Z1269,Z4007,Z1269,Z1269⟩,Z1827,(R u121 Z2525 121)⟩,⟨⟨Z752,Z3615,Z752,Z752⟩,⟨Z1410,Z4077,Z1410,Z1410⟩,(R u71 Z1988 71),Z2678⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2844,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z3864,Z976,Z976⟩,Z1562,Z2258⟩,⟨⟨Z428,(R (R Z3233 u59 59) u61 61),Z428,Z428⟩,⟨(R u7 Z1120 7),Z3951,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,Z2401⟩,⟨⟨(R Z601 u5 5),Z3441,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1320 u122 122),Z4025,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1848,Z2583⟩,⟨⟨(R u65 Z824 65),Z3656,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1431,Z4094,Z1431,Z1431⟩,Z2025,Z2696⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2869,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z3900,Z999,Z999⟩,Z1583,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z481,Z3274,Z481,Z481⟩,⟨Z1158,Z3968,Z1158,Z1158⟩,Z1751,Z2427⟩,⟨⟨(R u70 Z661 70),Z3509,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1370 u123 123),Z4042,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1895,Z2626⟩,⟨⟨Z873,Z3716,Z873,Z873⟩,⟨Z1471,Z4112,Z1471,Z1471⟩,(R u121 Z2107 121),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z2906 u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3916,Z1039,Z1039⟩,Z1609,Z2329⟩,⟨⟨Z525,Z3335,Z525,Z525⟩,⟨Z1207,Z3989,Z1207,Z1207⟩,Z1789,Z2458⟩,⟨⟨Z709,Z3572,Z709,Z709⟩,⟨Z1386,Z4059,Z1386,Z1386⟩,(R u70 Z1944 70),Z2655⟩,⟨⟨Z900,Z3762,Z900,Z900⟩,⟨Z1508,Z4129,Z1508,Z1508⟩,Z2201,(R u126 Z2788 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2819,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3829,Z947,Z947⟩,⟨Z1539,Z4153,Z1539,Z1539⟩,Z2234⟩,⟨⟨(R u65 Z399 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z3938,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨Z577,Z3412,Z577,Z577⟩,⟨Z1296,Z4013,Z1296,Z1296⟩,Z1831,(R u121 Z2532 121)⟩,⟨⟨Z763,Z3619,Z763,Z763⟩,⟨Z1414,Z4081,Z1414,Z1414⟩,(R u71 Z1997 71),Z2683⟩⟩,⟨⟨⟨Z161,Z2849,Z161,Z161⟩,⟨Z980,Z3880,Z980,Z980⟩,Z1567,Z2269⟩,⟨⟨Z442,(R (R Z3237 u59 59) u61 61),Z442,Z442⟩,⟨(R u7 Z1130 7),Z3955,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1718,Z2412⟩,⟨⟨Z616,Z3462,Z616,Z616⟩,⟨Z1330,Z4029,Z1330,Z1330⟩,Z1852,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3663,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4098,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2048,Z2703⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2878,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z3904,Z1003,Z1003⟩,Z1587,Z2306⟩,⟨⟨Z496,Z3284,Z496,Z496⟩,⟨Z1170,Z3973,Z1170,Z1170⟩,Z1760,Z2434⟩,⟨⟨(R u70 Z670 70),Z3515,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1374 u123 123),Z4047,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1905,(R Z2641 u123 123)⟩,⟨⟨Z880,Z3722,Z880,Z880⟩,⟨(R Z1479 u125 125),(R Z4116 u106 106),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u58 Z2136 58),Z2754⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z2911 u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3920,Z1048,Z1048⟩,Z1614,Z2336⟩,⟨⟨Z533,Z3351,Z533,Z533⟩,⟨Z1214,(R Z3993 u106 106),Z1214,Z1214⟩,Z1798,Z2468⟩,⟨⟨(R u71 Z721 71),Z3578,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4064,Z1390,Z1390⟩,(R u70 Z1950 70),Z2659⟩,⟨⟨Z907,Z3776,Z907,Z907⟩,⟨(R u126 Z1514 126),Z4134,(R u126 Z1514 126),(R u126 Z1514 126)⟩,(R Z2217 u123 123),(R u126 Z2794 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095567 ok1095567)
