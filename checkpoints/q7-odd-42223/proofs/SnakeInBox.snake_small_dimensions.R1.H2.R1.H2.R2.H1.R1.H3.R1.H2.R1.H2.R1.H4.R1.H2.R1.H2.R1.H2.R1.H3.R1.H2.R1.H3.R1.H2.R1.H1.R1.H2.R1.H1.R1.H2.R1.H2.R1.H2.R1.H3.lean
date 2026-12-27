import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2475663 : Store4 := (node (node (node (node (node (lf 155653) (lf 35738289045536) (lf 128108608430249) (lf 15033172022)) (node (lf 7674638256168252833928) (lf 1925315) (lf 8523833435) (lf 7674638256168252833928)) (node (lf 106113677910173) (lf 122060220711062) (lf 3326247) (lf 106113677910173)) (node (lf 4094042149) (lf 9371954918371161129118) (lf 17046683655) (lf 4094042149))) (node (node (lf 73735) (lf 55531042054213) (lf 7315693645) (lf 13423370312)) (node (lf 47832446984211) (lf 909391) (lf 572024230268092478) (lf 47832446984211)) (node (lf 441375855776923683) (lf 5973286937) (lf 3260747) (lf 441375855776923683)) (node (lf 3288670225) (lf 9445746397716005126304) (lf 1278004) (lf 3288670225))) (node (node (lf 92919001325701) (lf 56630687899719) (lf 16040911023) (lf 123158724870216)) (node (lf 972878685320454280) (lf 8265082710607389065360) (lf 17248821441) (lf 972878685320454280)) (node (lf 6778298373) (lf 14967070875) (lf 3252619) (lf 6778298373)) (node (lf 64875347238950) (lf 129757943210148) (lf 105564391079976) (lf 64875347238950))) (node (node (lf 1433745) (lf 128107668906181) (lf 974947) (lf 123159530176596)) (node (lf 14966595743) (lf 14497259716) (lf 3244303) (lf 14966595743)) (node (lf 26940786647049) (lf 14832803997) (lf 1597447) (lf 26940786647049)) (node (lf 69823216672815) (lf 1908841) (lf 647220) (lf 69823216672815)))) (node (node (node (lf 1597573) (lf 1153027620231119008) (lf 15638012073) (lf 12885450816)) (node (lf 46730922074131) (lf 6241755205) (lf 2097388) (lf 46730922074131)) (node (lf 106113677893785) (lf 48934106603545) (lf 3326269) (lf 106113677893785)) (node (lf 486421747923714060) (lf 436900847076180048) (lf 10200973336) (lf 486421747923714060))) (node (node (lf 1122439) (lf 97926681079912863791333380) (lf 15906726117) (lf 14362001475)) (node (lf 118208171548823) (lf 1958095) (lf 140754603065534) (lf 118208171548823)) (node (lf 55528088969251) (lf 123709622509769) (lf 3244381) (lf 55528088969251)) (node (lf 11879702697) (lf 7181475939) (lf 1597596) (lf 11879702697))) (node (node (lf 86321394720901) (lf 7896134315035445444742) (lf 140203773452463) (lf 14228774996)) (node (lf 121506840682651) (lf 6107619411) (lf 3227907) (lf 121506840682651)) (node (lf 1368103) (lf 53332555767885) (lf 10200743943) (lf 1368103)) (node (lf 12886417576) (lf 57731273252903) (lf 11274936360) (lf 12886417576))) (node (node (lf 927837191354318982) (lf 8560262142083443769480) (lf 67078128943186) (lf 123159664394326)) (node (lf 14966579351) (lf 47834326425623) (lf 3178773) (lf 14966579351)) (node (lf 468400752277372936) (lf 69825498701915) (lf 1105999) (lf 468400752277372936)) (node (lf 12953575583) (lf 7047274569) (lf 15033172020) (lf 12953575583)))) (node (node (node (lf 1409392645) (lf 565315) (lf 8255299691) (lf 13893107776)) (node (lf 46732801155093) (lf 14832738501) (lf 2089087) (lf 46732801155093)) (node (lf 106113677861009) (lf 5973401625) (lf 3350935) (lf 106113677861009)) (node (lf 7449468967) (lf 123710025212121) (lf 13087473688) (lf 7449468967))) (node (node (lf 40134925950981) (lf 125907571875973) (lf 1957999) (lf 15302418532)) (node (lf 13745439023113) (lf 53331750363153) (lf 2105599) (lf 13745439023113)) (node (lf 3557105701) (lf 119311307448473) (lf 3228009) (lf 3557105701)) (node (lf 12953460881) (lf 106993846205060452603936802) (lf 14228357204) (lf 12953460881))) (node (node (lf 253969) (lf 40136939708425) (lf 17248919785) (lf 15034081376)) (node (lf 120957017759884) (lf 51132995510293) (lf 3326211) (lf 120957017759884)) (node (lf 56628540153895) (lf 121510733455517) (lf 11274616839) (lf 56628540153895)) (node (lf 4362575925) (lf 4353927054535982596134) (lf 123156577386536) (lf 4362575925))) (node (node (lf 2214731785) (lf 745551) (lf 974903) (lf 139653010145376)) (node (lf 53328528793625) (lf 4353854988144777674774) (lf 3227927) (lf 53328528793625)) (node (lf 8560081976655523119240) (lf 69825364451415) (lf 14362001415) (lf 8560081976655523119240)) (node (lf 17114325167) (lf 57731139051561) (lf 12885426230) (lf 17114325167)))) (node (node (node (lf 9463472261) (lf 1614019) (lf 16040943787) (lf 125357211287616)) (node (lf 1237015) (lf 15906480269) (lf 69826438225983) (lf 1237015)) (node (lf 8265006124671624741008) (lf 5973385289) (lf 3342663) (lf 8265006124671624741008)) (node (lf 3288719401) (lf 141302345490649) (lf 123155503644696) (lf 3288719401))) (node (node (lf 79790579942186610048679940) (lf 7822338331541218279556) (lf 16040943847) (lf 17047249022)) (node (lf 101715094462601) (lf 15101206729) (lf 17249067201) (lf 101715094462601)) (node (lf 55528894308389) (lf 1008925627905540248) (lf 3244399) (lf 55528894308389)) (node (lf 3557064724) (lf 468429893160960036) (lf 15436316774) (lf 3557064724))) (node (node (lf 647215) (lf 3246987285079943315464) (lf 1153052362329948336) (lf 15436734566)) (node (lf 4228112407) (lf 414377900465750036) (lf 3227913) (lf 4228112407)) (node (lf 127005338443943) (lf 15101305037) (lf 442375) (lf 127005338443943)) (node (lf 35738356211743) (lf 130857454854310) (lf 12885426228) (lf 35738356211743))) (node (node (lf 5436088337) (lf 1679555) (lf 7986798679) (lf 5436088337)) (node (lf 53330676293649) (lf 999917878962077846) (lf 3178785) (lf 53330676293649)) (node (lf 1342130966160039970) (lf 140202833862815) (lf 15301640199) (lf 1342130966160039970)) (node (lf 35738356260897) (lf 128108608659657) (lf 647222) (lf 35738356260897))))) (node (node (node (node (lf 286725) (lf 35738154827808) (lf 15638241481) (lf 15301640246)) (node (lf 1543675923) (lf 1053962173398220994) (lf 1702429936633856090) (lf 1543675923)) (node (lf 123705863954585) (lf 1777753) (lf 3244331) (lf 123705863954585)) (node (lf 7315365937) (lf 9371954918370892693662) (lf 17046757502) (lf 7315365937))) (node (node (lf 188423) (lf 55530236715013) (lf 1639370194860933196) (lf 1597519)) (node (lf 47832447049751) (lf 1712335) (lf 572022031244836926) (lf 47832447049751)) (node (lf 1351717) (lf 123709622509781) (lf 3342667) (lf 1351717)) (node (lf 4362477585) (lf 9445746397715736690848) (lf 1278006) (lf 4362477585))) (node (node (lf 110511187370117) (lf 98530627489893313900199942) (lf 17114718383) (lf 125357748158536)) (node (lf 155037179559963) (lf 5839167571) (lf 3162371) (lf 155037179559963)) (node (lf 55528894275589) (lf 122060556427418) (lf 3187075) (lf 55528894275589)) (node (lf 64875347238934) (lf 127558718357668) (lf 11274838056) (lf 64875347238934))) (node (node (lf 1302663) (lf 7969930299079227113608) (lf 1007715) (lf 125358553464916)) (node (lf 10671579287) (lf 14765695172) (lf 3260687) (lf 10671579287)) (node (lf 216195324652584968) (lf 14832738461) (lf 1105987) (lf 216195324652584968)) (node (lf 69823216672799) (lf 7047274597) (lf 1695796) (lf 69823216672799)))) (node (node (node (lf 13020217476) (lf 1153027620231053472) (lf 1925227) (lf 13087801408)) (node (lf 46732801122323) (lf 7315628109) (lf 2097372) (lf 46732801122323)) (node (lf 123705863938201) (lf 53332287348809) (lf 3211583) (lf 123705863938201)) (node (lf 3288719399) (lf 436900847076180000) (lf 10200989720) (lf 3288719399))) (node (node (lf 1237127) (lf 125907840344261) (lf 1941733) (lf 14362894422)) (node (lf 86871620378758) (lf 1712209) (lf 140754602934462) (lf 86871620378758)) (node (lf 3557072931) (lf 119311441666201) (lf 3342685) (lf 3557072931)) (node (lf 12953460911) (lf 6778806307) (lf 13423050824) (lf 12953460911))) (node (node (lf 112710479126669) (lf 8486430125394151096454) (lf 17248936173) (lf 14362001487)) (node (lf 87971467575436) (lf 5839151123) (lf 3252619) (lf 87971467575436)) (node (lf 30239321546787) (lf 1567303803656110156) (lf 10201653272) (lf 30239321546787)) (node (lf 1564827) (lf 61029808365639) (lf 13892911144) (lf 1564827))) (node (node (lf 1140957193) (lf 8560262142083443753096) (lf 1040503) (lf 125358687682646)) (node (lf 14966841503) (lf 4353854988144777773126) (lf 3195157) (lf 14966841503)) (node (lf 468400752277356552) (lf 69825498701911) (lf 1695879) (lf 468400752277356552)) (node (lf 17114341567) (lf 7047274537) (lf 15301640244) (lf 17114341567)))) (node (node (node (lf 2483200005) (lf 581699) (lf 7449960491) (lf 116561118134336)) (node (lf 46732801122309) (lf 15906480325) (lf 69827243663455) (lf 46732801122309)) (node (lf 123705863905425) (lf 53332287332425) (lf 3227973) (lf 123705863905425)) (node (lf 7449600047) (lf 123710025212113) (lf 10201194520) (lf 7449600047))) (node (node (lf 22541666230281) (lf 125908377247941) (lf 69826438324327) (lf 15435874371)) (node (lf 396334361072549908) (lf 12396576851988690042896) (lf 17249067233) (lf 396334361072549908)) (node (lf 2751766533) (lf 123709622395033) (lf 3178861) (lf 2751766533)) (node (lf 33538661720085) (lf 1876069) (lf 14362574934) (lf 33538661720085))) (node (node (lf 647185) (lf 44535120453641) (lf 1153052362330144976) (lf 15301640271)) (node (lf 2214846487) (lf 414379549934633028) (lf 3350935) (lf 2214846487)) (node (lf 56628540137507) (lf 14832853149) (lf 11275395112) (lf 56628540137507)) (node (lf 173727132655668) (lf 4353900032388126785574) (lf 125355600674856) (lf 173727132655668))) (node (node (lf 3288473609) (lf 876623) (lf 8523800679) (lf 139653278580836)) (node (lf 53330676293663) (lf 122610110881943) (lf 3277079) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 123710025195735) (lf 14362402902) (lf 8560118005452542083208)) (node (lf 17114325151) (lf 7047028777) (lf 548918) (lf 17114325151)))) (node (node (node (lf 13221601413) (lf 1630403) (lf 130857723322538) (lf 126456722931776)) (node (lf 30238247673875) (lf 663631) (lf 572024230805094494) (lf 30238247673875)) (node (lf 2617548835) (lf 5973385241) (lf 3162443) (lf 2617548835)) (node (lf 4362477615) (lf 141302345490641) (lf 125354526933016) (lf 4362477615))) (node (node (lf 79791760533807327459983364) (lf 8412634141899923931268) (lf 17114718443) (lf 13422420040)) (node (lf 119309428007049) (lf 123709085524113) (lf 2105569) (lf 119309428007049)) (node (lf 55528088969221) (lf 1008925627771322520) (lf 3285391) (lf 55528088969221)) (node (lf 32988905898004) (lf 486444291670442020) (lf 17046929534) (lf 32988905898004))) (node (node (lf 9961593105864873607174) (lf 3837319128084159971336) (lf 1153052362061512880) (lf 17046683727)) (node (lf 6375596055) (lf 414379549934518292) (lf 3326217) (lf 6375596055)) (node (lf 95668787273862) (lf 15101304989) (lf 1105974) (lf 95668787273862)) (node (lf 69823350956087) (lf 1071984270166769830) (lf 548916) (lf 69823350956087))) (node (node (lf 5436219409) (lf 1794255) (lf 7986798647) (lf 5436219409)) (node (lf 10625612834976808763408) (lf 122060287959190) (lf 3211559) (lf 10625612834976808763408)) (node (lf 15772016811) (lf 140202699612375) (lf 15301927012) (lf 15772016811)) (node (lf 35738221944865) (lf 128108608659625) (lf 1695798) (lf 35738221944865))))) (node (node (node (node (lf 9518817198302440767492) (lf 141300197695649) (lf 15638241449) (lf 15435874358)) (node (lf 369309464572100627) (lf 5436448837) (lf 17248919773) (lf 369309464572100627)) (node (lf 123708011454623) (lf 53332287348821) (lf 3178801) (lf 123708011454623)) (node (lf 486415150853947404) (lf 1843297) (lf 10470227992) (lf 486415150853947404))) (node (node (lf 319495) (lf 55531042086981) (lf 15906726117) (lf 14227767363)) (node (lf 84022336846697872777953286) (lf 1695943) (lf 4686022498755334094910) (lf 84022336846697872777953286)) (node (lf 2751766563) (lf 119311441764553) (lf 3178833) (lf 2751766563)) (node (lf 35737416572945) (lf 9445746396616225063072) (lf 12886179904) (lf 35737416572945))) (node (node (lf 110512261177481) (lf 98531217785703672605851654) (lf 140203773485287) (lf 126457259802696)) (node (lf 10671595675) (lf 6107603027) (lf 3187075) (lf 10671595675)) (node (lf 125905424130181) (lf 1810525) (lf 3219847) (lf 125905424130181)) (node (lf 64874877337622) (lf 129757741613220) (lf 13087604776) (lf 64874877337622))) (node (node (lf 1433735) (lf 8560226109437932765320) (lf 1007699) (lf 126458065109076)) (node (lf 14966579355) (lf 1761367) (lf 3293455) (lf 14966579355)) (node (lf 468400752277372964) (lf 1826911) (lf 1597575) (lf 468400752277372964)) (node (lf 11732696719620923834398) (lf 57731273498697) (lf 14227767348) (lf 11732696719620923834398)))) (node (node (node (lf 1409359877) (lf 1153027619828400288) (lf 7449976939) (lf 109964048269376)) (node (lf 29138736029701) (lf 14027432133) (lf 1933532) (lf 29138736029701)) (node (lf 106113677893777) (lf 6510288983) (lf 3244351) (lf 106113677893777)) (node (lf 4228259887) (lf 436900846807679008) (lf 105563317338136) (lf 4228259887))) (node (node (lf 1368199) (lf 125908377215173) (lf 1941709) (lf 15033983072)) (node (lf 117658348609670) (lf 53331750395977) (lf 1153061708313116862) (lf 117658348609670)) (node (lf 6778298403) (lf 123709622493385) (lf 3318163) (lf 6778298403)) (node (lf 12953460905) (lf 7181492323) (lf 1278031) (lf 12953460905))) (node (node (lf 112710479093893) (lf 1646665) (lf 16040960209) (lf 14362992726)) (node (lf 120957017759898) (lf 1744981) (lf 3260675) (lf 120957017759898)) (node (lf 56627600613411) (lf 15101305051) (lf 1277959) (lf 56627600613411)) (node (lf 1400987) (lf 61029808136231) (lf 116559507521576) (lf 1400987))) (node (node (lf 2214731789) (lf 647245) (lf 974951) (lf 126458199326806)) (node (lf 8191210140627843104918) (lf 4353854988144777773078) (lf 3277077) (lf 8191210140627843104918)) (node (lf 101716705222821) (lf 53332690001951) (lf 14227767303) (lf 101716705222821)) (node (lf 140200686117039) (lf 7047258185) (lf 15435874356) (lf 140200686117039)))) (node (node (node (lf 4630683653) (lf 680003) (lf 16040960235) (lf 117660629778496)) (node (lf 10182836929063844724740) (lf 13758931085) (lf 69827243663423) (lf 10182836929063844724740)) (node (lf 123708011454617) (lf 6510288981) (lf 3211591) (lf 123708011454617)) (node (lf 16040452263) (lf 141302345490653) (lf 13892780056) (lf 16040452263))) (node (node (lf 40134926016521) (lf 117111747289221) (lf 69826438291503) (lf 15436636262)) (node (lf 396330512580509704) (lf 15101206733) (lf 17249067201) (lf 396330512580509704)) (node (lf 6778331173) (lf 1008925627905638600) (lf 3195245) (lf 6778331173)) (node (lf 4026966052) (lf 486445941139456068) (lf 15033663584) (lf 4026966052))) (node (node (lf 385055) (lf 57729796874309) (lf 1153052362330144944) (lf 15302516836)) (node (lf 4228128799) (lf 414379549934632980) (lf 3178761) (lf 4228128799)) (node (lf 56628540203047) (lf 15101305045) (lf 425991) (lf 56628540203047)) (node (lf 1564735) (lf 4353927053985891008550) (lf 126455112319016) (lf 1564735))) (node (node (lf 5435957257) (lf 876635) (lf 8523800663) (lf 139653412798566)) (node (lf 53328528744465) (lf 122609976533143) (lf 3326231) (lf 53328528744465)) (node (lf 8560118009301034123400) (lf 140202833862875) (lf 15033171975) (lf 8560118009301034123400)) (node (lf 1581121) (lf 13282128667113555558440) (lf 1597494) (lf 1581121)))) (node (node (node (lf 13221798021) (lf 1613893) (lf 1941613) (lf 139650862661696)) (node (lf 47832447000599) (lf 647239) (lf 572024230805094462) (lf 47832447000599)) (node (lf 6644080675) (lf 6510288969) (lf 3195211) (lf 6644080675)) (node (lf 35737416622121) (lf 9445746397716005191888) (lf 139648178307096) (lf 35737416622121))) (node (node (lf 79791760605864921497911300) (lf 8412670172895966150788) (lf 16040943791) (lf 13893173320)) (node (lf 828750302635278472) (lf 14027399313) (lf 2105537) (lf 828750302635278472)) (node (lf 3557072901) (lf 1794139) (lf 3309935) (lf 3557072901)) (node (lf 34638307581975) (lf 486445941139210276) (lf 11274715176) (lf 34638307581975))) (node (node (lf 1187975) (lf 3837319128084159954952) (lf 1153051262549885104) (lf 17047347326)) (node (lf 6375858207) (lf 120960776315076) (lf 3162383) (lf 6375858207)) (node (lf 1384489) (lf 14832804045) (lf 12885426183) (lf 1384489)) (node (lf 69823350956079) (lf 127558852591782) (lf 1597492) (lf 69823350956079))) (node (node (lf 10805715085) (lf 1925327) (lf 7986667575) (lf 10805715085)) (node (lf 10625756950164884619280) (lf 118761685827734) (lf 3227943) (lf 10625756950164884619280)) (node (lf 15704899755) (lf 140202699579551) (lf 15435874311) (lf 15704899755)) (node (lf 35738289143856) (lf 15638257865) (lf 14227767350) (lf 35738289143856))))) (node (node (node (node (lf 1106053) (lf 1153027620231119024) (lf 128108474212521) (lf 17046683702)) (node (lf 29138736029715) (lf 6241787981) (lf 17181802716) (lf 29138736029715)) (node (lf 88521223381137) (lf 5973401685) (lf 3195197) (lf 88521223381137)) (node (lf 486421748326416396) (lf 53332690051105) (lf 92369177608216) (lf 486421748326416396))) (node (node (lf 581639) (lf 55531042021381) (lf 1941739) (lf 14228676692)) (node (lf 84023517438318590189256710) (lf 1827023) (lf 140754603065566) (lf 84023517438318590189256710)) (node (lf 29139809902627) (lf 119311441764505) (lf 3195229) (lf 29139809902627)) (node (lf 11215908654132681310224) (lf 6913040483) (lf 1278019) (lf 11215908654132681310224))) (node (node (lf 110512261243017) (lf 127008023060679) (lf 140203773485231) (lf 14227767375)) (node (lf 14698127515) (lf 5704933395) (lf 3195139) (lf 14698127515)) (node (lf 11275640964) (lf 53332555817045) (lf 3277179) (lf 11275640964)) (node (lf 106115288604825) (lf 1892455) (lf 109962437656616) (lf 106115288604825))) (node (node (lf 1433759) (lf 8560262138234951729288) (lf 811091) (lf 139652204838996)) (node (lf 12819095703) (lf 52232641470535) (lf 3326223) (lf 12819095703)) (node (lf 468396903785332744) (lf 53332690034775) (lf 13422878792) (lf 468396903785332744)) (node (lf 12953575599) (lf 57731273498665) (lf 14362001460) (lf 12953575599)))) (node (node (node (lf 2483101701) (lf 1597507) (lf 7449960547) (lf 12885549120)) (node (lf 46730922074117) (lf 15906513101) (lf 17181802716) (lf 46730922074117)) (node (lf 123708011454621) (lf 53332287348761) (lf 3277119) (lf 123708011454621)) (node (lf 4228243495) (lf 436899747296051232) (lf 10201096216) (lf 4228243495))) (node (node (lf 1630343) (lf 117111478853765) (lf 15906676941) (lf 15301640259)) (node (lf 1253401) (lf 53331750395921) (lf 140203706269886) (lf 1253401)) (node (lf 55528894275619) (lf 123709622493337) (lf 3195235) (lf 55528894275619)) (node (lf 11879653521) (lf 6913024035) (lf 1695900) (lf 11879653521))) (node (node (lf 112159850864772) (lf 44535120453701) (lf 17248936145) (lf 15033172047)) (node (lf 120956816408716) (lf 46734814781461) (lf 3285391) (lf 120956816408716)) (node (lf 30239724216359) (lf 14832853205) (lf 1278087) (lf 30239724216359)) (node (lf 12752076954) (lf 4353927054535982596166) (lf 117659019165736) (lf 12752076954))) (node (node (lf 5435957261) (lf 876621) (lf 974935) (lf 126458870415456)) (node (lf 1318945) (lf 4353827965996922093590) (lf 3211543) (lf 1318945)) (node (lf 8560118009301034123428) (lf 69825498701855) (lf 14228185172) (lf 8560118009301034123428)) (node (lf 140200686117023) (lf 7047258153) (lf 17046683700) (lf 140200686117023)))) (node (node (node (lf 4630814725) (lf 811075) (lf 15906726059) (lf 123158187999296)) (node (lf 10182981044251920580612) (lf 15906611405) (lf 69827243532351) (lf 10182981044251920580612)) (node (lf 123708011454609) (lf 53332287332377) (lf 3227975) (lf 123708011454609)) (node (lf 1450033) (lf 123710025212065) (lf 116558433779736) (lf 1450033))) (node (node (lf 40134926082057) (lf 125908377182341) (lf 13503516619794991923246) (lf 17046683715)) (node (lf 396334361072549896) (lf 14027432081) (lf 17249067233) (lf 396334361072549896)) (node (lf 29139809902597) (lf 1008925627905638552) (lf 3211631) (lf 29139809902597)) (node (lf 4026966036) (lf 486445941139456036) (lf 15302099044) (lf 4026966036))) (node (node (lf 647199) (lf 3837319128084159971396) (lf 1071986469257216176) (lf 15435874383)) (node (lf 6375612447) (lf 396363501956268052) (lf 3211529) (lf 6375612447)) (node (lf 88859811084653856798556166) (lf 123709890928797) (lf 1105972) (lf 88859811084653856798556166)) (node (lf 35738356211759) (lf 130857454854342) (lf 442420) (lf 35738356211759))) (node (node (lf 3288604689) (lf 12175328519692063703106) (lf 8523800631) (lf 3288604689)) (node (lf 53330676293657) (lf 122060287959238) (lf 3195163) (lf 53330676293657)) (node (lf 1400875) (lf 140202833862871) (lf 15033491552) (lf 1400875)) (node (lf 35738356260913) (lf 15638257893) (lf 13422362678) (lf 35738356260913)))) (node (node (node (lf 1105927) (lf 46734412161093) (lf 7315742821) (lf 13422362691)) (node (lf 30238650327059) (lf 778319) (lf 572024230804963390) (lf 30238650327059)) (node (lf 6644129827) (lf 6510288921) (lf 3244363) (lf 6644129827)) (node (lf 4362477609) (lf 9445746397716005191840) (lf 11275567144) (lf 4362477609))) (node (node (lf 84122371432581) (lf 1630279) (lf 17114718439) (lf 116561655005256)) (node (lf 972865490711134344) (lf 15101206673) (lf 17248821441) (lf 972865490711134344)) (node (lf 6778429477) (lf 14967087323) (lf 3342703) (lf 6778429477)) (node (lf 34088551759894) (lf 129757943210180) (lf 11274731560) (lf 34088551759894))) (node (node (lf 1302673) (lf 114912455614661) (lf 1007735) (lf 117661971955796)) (node (lf 10805829783) (lf 14765719765) (lf 3211535) (lf 10805829783)) (node (lf 26940786663461) (lf 121510330736797) (lf 12886007872) (lf 26940786663461)) (node (lf 69823350956063) (lf 130857387475110) (lf 13422362676) (lf 69823350956063))) (node (node (lf 14027202705) (lf 1794243) (lf 8523833451) (lf 14027202705)) (node (lf 88521357631641) (lf 999917878962077846) (lf 3309863) (lf 88521357631641)) (node (lf 4094042155) (lf 8265145767599913156766) (lf 15436144742) (lf 4094042155)) (node (lf 35738289143840) (lf 15638257833) (lf 14362001462) (lf 35738289143840))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198233bc22d05b9 0x70a33cc65f061a 0xbba33dc0a303b2 0x19f623e809d061e) (w 0x2a33fc1510381 0xd1417142818502 0x1a0e0f980688d03 0x134600284d309a1)) (q (w 0xafe15f81af08b5 0x9dc26485410a3d 0x1a1e1128685800a 0x132600284cb0991) (w 0x16c263854509bd 0x4d41db44cb800a 0x1a2e07b81fe8d13 0x19fa346c1390369))) (q (q (w 0x45c034467f88f6 0x4fc0da468f820a 0x1a4e09881b48d23 0x134e02d84d309cd) (w 0x135223dc47b0389 0x16c01e84dd0a86 0x1a561f5864489cf 0x1232089c11300d1)) (q (w 0xdac1c5469786c2 0x1a6e0ed81fc8d33 0x122a34ec35505bd 0x151428e469f86c2) (w 0x1a8602d827709be 0x1a2351c2b90749 0x2a352c56f0c92 0x151427b46278c4e)))) (q (q (q (w 0xae4260845c89ef 0xc1c16182d68d4f 0x99c146823c8d53 0x7a4034426984d2) (w 0x86410d826683d3 0xee2355c00b051b 0xf0a356c3a707c6 0x91c17e46af845a)) (q (w 0x1ace21f84a88d63 0x1ad61498291090d 0x1ade0f681ef00d1 0x42c15c83330749) (w 0xdac24f46b986b6 0x79e0f381e88d77 0x18620f4c36105bd 0x7c434146bd8856))) (q (q (w 0x1afe0d6820c8d07 0x9da360c4010c35 0x12ec24546c38a3a 0x122c1ad85848d8b) (w 0x1b2625a84888d8f 0x117e251845f0941 0xed2250c2c305d9 0xeda251c40d081e)) (q (w 0x146c13b46cb874e 0xaf403444c5898a 0x6c40d580688a37 0x1b3e0d480688d9b) (w 0x114a1b9c37305ed 0x10ac24346d1884e 0x51411b83c28da7 0x130c2a184e88787))))) (q (q (q (q (w 0x143a04bc005012e 0xb8a261c4e30a76 0x74434d44e9869e 0x8c01281c48a1f) (w 0x91c1fc83dc8d37 0x40e08181128dab 0x44e01b83210169 0x148236bc4bb0ce1)) (q (w 0x342267c277099e 0x1486084848f0532 0xb5a36cc0910371 0xfec1e046db8122) (w 0xc4c11082da8dbb 0xee423382d68dbf 0xc5c07b80b28dc3 0x1b960a481648dc7))) (q (q (w 0x9da373c3a70769 0x11c4303451f8a3e 0x1bae1fb83c08dd3 0x80a376c2c305a9) (w 0xe9c1e746ef833e 0x137e26f805a8de3 0x274379c47d0385 0x1b9e11086e68deb)) (q (w 0x1a1237bc1390371 0x99a1d6c3ad075e 0xd3c1a146f9808e 0x1bf619282de8df7) (w 0x9da37fc41d0919 0x10b424345238a46 0x1c0e21f83d68e03 0xb4a26cc54109b1)))) (q (q (q (w 0x11c0ba4705843a 0x144e2a0851282eb 0x1c1e164836705d5 0x5f2384c1450781) (w 0x26417d417d8832 0x56422483d885f7 0x112623282d28833 0x116a385c1eb0415)) (q (w 0x1afa386c2a90546 0x10941e046bf838e 0x1a542e3470f880a 0xfcc1f485d48d2b) (w 0x11c430246958d2a 0x1c4e0f584ac8e23 0x1c5609f81310ba5 0xb3e23382cf0771))) (q (q (w 0x1c5e161830705a5 0x1a3c35b84430959 0x82a1cbc397022e 0x10fc22d44ad81de) (w 0x86411e468f87fa 0x1ade0f3820a847b 0x1c6623784710bfd 0x19a618a83070cd1)) (q (w 0x166238dc12302e1 0x1ba238ec3150636 0x14ec27146e988d6 0x794261805a89c7) (w 0xbfe12382fe8987 0x1c7e15382a30745 0x13e626e854309f1 0xbe207dc05b01f6)))))) (q (q (q (q (q (w 0xbaa390c57306ca 0x16a391c389049e 0xfdc1df44f989f2 0x73c0be84a88e4b) (w 0x6ac25c86cd018a 0xb3c169417d83d6 0x7ae20285ca8357 0x1c2a393c091036d)) (q (w 0x1054254417d82fa 0x14742a28536882b 0xe7213bc277086e 0x14761bb82b90652) (w 0x95a385c2210779 0x131c00247298442 0x138e271805a898f 0x91c37c472b89e6))) (q (q (w 0xb0c04e82ec8df3 0x1cbe12383d68e5b 0x92a15dc2bb00d1 0x86c124424b8436) (w 0xe0e15383828493 0x8ea1bfc2a706fd 0xa9c1c0423b8432 0x19a633486788703)) (q (w 0x2aa0adc02d02b5 0xac05640ab8056 0xb0615182c0815b 0x29a11cc2190471) (w 0x9c12140a78046 0x91601382448487 0xea01cc0210071 0x8401e403b8042)))) (q (q (q (w 0x10de1508436807b 0xaca114c2110451 0x85c1d842b38536 0x55e01281568763) (w 0x1b2a052c0230149 0xd8c290467987c6 0xc26184872c8a43 0x9a2273c02109cd)) (q (w 0xc1c3764269851a 0xeb610b83ac851b 0xe5a13bc2a104ed 0x11f433d43978982) (w 0x19ee18587228983 0x16a002c4cd0009 0x137402d44cd89c2 0x16e272805a89bb))) (q (q (w 0x120a1d8c52f0761 0x150c26e44838a8e 0x13862a284ea89bb 0x149a272c5450a0d) (w 0x151429a44eb8a8a 0x131e2a284c68a0f 0xec2293c5450d85 0x150428b43b18a8a)) (q (w 0x13c62a084f08a2f 0x14c227ec54109f9 0x14ec002452f8a82 0x16e296805a800b) (w 0x13d226dc51109b5 0x144428044f58a22 0x142628885088a03 0x2a10cc2190015))))) (q (q (q (q (w 0x83c005427984f2 0x86e10d800a841f 0x2a13fc27f0015 0x188c00545118ac2) (w 0x14c6310800a8a5b 0x2a29ac5c50015 0x18c4005453b8c72 0x150e2d4800a8a83)) (q (w 0x2a2a2c6350015 0x177400545478c56 0x16a6305800a8ac3 0x2a2e2c5f50015) (w 0x18b400545918b22 0x2600482828017 0x90a141c5650505 0x84c12242438426))) (q (q (w 0x90e14e8242848b 0x92a122c29d0489 0xa94124424b854a 0x83e2b1820e8493) (w 0x144210dc02f0435 0x15a42964511803e 0xa0e2b582828a5b 0x14d2298c5670a61)) (q (w 0x160c29d45358aa6 0x15062bd85408a77 0x15122a1c54f0a85 0x15cc2a345458afe) (w 0x153e2b786268a8f 0x16a22b0c5570ac1 0x156c2e245658abe 0x152e2a585908ad7)))) (q (q (q (w 0xc22005c5770015 0x12e40be430988fa 0x15be10c82e282fb 0x160e2cf81390b6d) (w 0x79c03480c5039d 0x18f418e86508b23 0x83c29684ca8b53 0x38e07180ac8b8b)) (q (w 0x59a222c44507ad 0x10da092c14b024a 0x15922eec05b0a7a 0x242b045f58012) (w 0x188616382d48c17 0x188e1b4836f0d41 0x189e1f882210dc1 0x1334315c5170489))) (q (q (w 0x18c623a86ba8c5b 0x148e1a383490a45 0x24c342463589a2 0x242b546398116) (w 0x3dc2da46bb8bf6 0x182e2f1860a8d87 0x1492365c41d0d11 0x1332159c2b3098a)) (q (w 0x1172292c1dd03be 0x242a142b5856a 0x17d630885f488bb 0x1232376c0090a9d) (w 0x5241ec47238852 0xfe41df43d982ca 0xd1c16a422b8456 0x2429a42c5858a))))))) (q (q (q (q (q (q (w 0x9841e047318b96 0xa8414f849a8e67 0x35406b849e8e6b 0x12f4258861c81af) (w 0x1ce625d864e8e6f 0x1cee16a828905ad 0xe32114c2290d51 0x1b5a354c29b053e)) (q (w 0x8405b46d78962 0xd1c1c540218046 0x59400781688e7b 0x1d0606c80b28e7f) (w 0x137a3a1c129076d 0x16da3a2c1e303c2 0x11bc25047478856 0x1d2e21585ea8e93))) (q (q (w 0x195421680090a81 0x1d3e21685f48e9b 0x1bb23a6c42b0e99 0x6440b446ed8c92) (w 0x18bc2bc86a08ea3 0xfe41e045798ca6 0x1d0e1d587428ea7 0xb4a3aac69b0ab1)) (q (w 0xe223abc2150422 0x96a3acc29b053e 0x4ec370475b806e 0x7740fe475d844e) (w 0xeac264475f833a 0x119c1e947618a3e 0x34c06d838a8ec7 0x1d9e1d486888ecb)))) (q (q (q (w 0x56a3b4c40f08d1 0x87c3504195832a 0x87e18982db058a 0x1dae23a836b0935) (w 0x1db60ed8477093d 0x1a123b7c4470951 0x1d9a3b8c2c90596 0xde415d4767883e)) (q (w 0x9aa15dc39f074a 0x145c28f426b8572 0x70a1cfc24306f3 0x6bc36743a583b6) (w 0x1dce0a181b88d9f 0x7643bac0f303fd 0x1dde215848883b3 0x8e23bcc0f70401))) (q (q (w 0xd2431c477b803a 0x8fc1784639868e 0x1dfe11782e08efb 0xf3a3c0c34f05bd) (w 0x1204350478388ce 0x1e1e16182ea8f0b 0xefa3c2c47f0f09 0x1044234477b8ef6)) (q (w 0x1e2612287068823 0x6da052c0830149 0x1e2e26f84c7010e 0x80a3c6c0e90159) (w 0x3e4350478f81f2 0x7f410181d903ae 0x7040af81b48f23 0x11dc0e0415f83fa))))) (q (q (q (q (w 0x1e560a8879383b6 0x1e5e0a7814b0995 0xe323c5c12b0f15 0x12a23ccc07500e2) (w 0x1e6e21f84a701d6 0xddc3cec4b7094d 0x1e861fb87028f3f 0x146e347879b0a35)) (q (w 0x1cba3d1c10100d1 0x4343d147a58872 0xd8c216848c8f47 0x1ea625886b28f4f) (w 0x1acc36681ed0a35 0xea43b0451b8f36 0xb5c23383b48d67 0x11762d7845c8ec3))) (q (q (w 0x17342e883050b9d 0x1a76191869c8b5f 0xb6610a821105b1 0x1eae15482a7094d) (w 0x1d1426f836f093d 0x110c25447ad88ee 0xf6a3d8c1ed0f5f 0xa4c11e47b38862)) (q (w 0xa4e1a2848a847b 0x11cc0ee84350939 0x1ed609584c888e7 0xb8416f82910475) (w 0xd7c1a880088f6f 0x1eee02480ca8f73 0xdac318846505d5 0x1efe158825c8f7b)))) (q (q (q (w 0x1f0615880f9071d 0x9223e1c363091d 0x10a42444249805e 0x1f1e20383be8f8b) (w 0xe7e1b58369073d 0x98a3c1c78305dd 0xee217ac2f505e6 0x14ea0a1c2230286)) (q (w 0x92a111c65d0012 0x10ac392424b805e 0x1e961fe87a48e4b 0x1ec23a4c3070e91) (w 0xf9437344b98972 0x1b9e25e848a87cb 0x146a3b8c2150ee1 0xa7c1cf451b8962))) (q (q (w 0x11e623c8782873f 0x1712311c29f0c45 0x1c7c15d45c58a22 0x1c7e01287968577) (w 0x87a3c1c4750f79 0xaa41ed421f85b2 0xbc1ed42d9854a 0x84c1cf4797805a)) (q (w 0x1ec609f83b6873f 0x33a1a1c0c70685 0x11dc1d247bd818e 0xb7c3dc87b68f93) (w 0x3f627c80fc8f6f 0x91401d84db0a31 0x136e1b582eb0f32 0x49e09b81270991)))))) (q (q (q (q (q (w 0x180a01bc037016d 0x122227cc67303b6 0x109c35d47b9884e 0x122a3e6c3530f97) (w 0xa5c3e647cf86a6 0xf123e6c4bd0912 0xcc05b43c5884a 0x64c24d403381ea)) (q (w 0x109c2474193893e 0x1f4606280cc884b 0x31c35d47d38f9a 0x1b3425e86b68fab) (w 0x1ade2ad85fb0fa6 0x33425e84250fa9 0x1adc3e680d10096 0x109625e82068097))) (q (q (w 0xa3e22d828f08a9 0x12c3e682050915 0x156c08086cd084a 0xf3a080c04b0bf6) (w 0x79c0804205873e 0x156c2fd804b021a 0x4061ad848a8097 0x13a086c0890c41)) (q (w 0x1f606680cf00fa 0xa5e24482970915 0x131a01bc09d006d 0x7021cfc7570116) (w 0xfbc2de442588c2 0xaa438944618bd6 0x6b438646b7854e 0xffc16c4713880a)))) (q (q (q (w 0x1f4e33c86588f9b 0xe9c1f187b10bc5 0x12c43d547b1883a 0x9f43d8874c8f57) (w 0x1f363e6865904f6 0x149c0cd81a309bd 0xffc3d886588fab 0x17ec0cb850e8f63)) (q (w 0x19e432c83ff0e1a 0x1eac32e450f827e 0x1c3428785e28e1b 0x9ec13e874d083a) (w 0x116c3d8865484f7 0x9ec30881ad0e26 0x70213dc2a30552 0x197430885fb03b6))) (q (q (w 0x12c432e846b0292 0x172c3e6827b097a 0x9f609c816684f7 0x196416cc6e505b1) (w 0x107409a819f0cf2 0x10ac308865507de 0xfbc16c450f84f6 0x65c09a87d30caa)) (q (w 0x107415182a908b6 0x10ac28784bd0caa 0xdc2ca42d984f6 0xcbc18180ef0c9a) (w 0xa9c1ce83a10646 0x9440b340378546 0x18c417682eb037a 0xd5401b425186d6))))) (q (q (q (q (w 0x71404c8300806f 0xf7c12881490c9a 0x18f42d4846308ce 0x19641fe8689077a) (w 0xa9c15486510cf2 0x11c409a83e1054a 0x1c2c01b864884a3 0xff43e940378caa)) (q (w 0x197412880370c7a 0x4d41f085fb0d6e 0x114413d841d0caa 0x5241ef403785b2) (w 0x67c33c865902ca 0xf8420e82a50552 0xdc30881350caa 0x10ac16c827b0caa))) (q (q (w 0x184425e8489006f 0x50e0a1809684a3 0x6fa13dc2e907a5 0x67c0fe42a582a2) (w 0x4fc0f58654854f 0x7ae0e881b50d26 0x149416cc1a30f1d 0x9440f585e288a3)) (q (w 0x946258848883d7 0x65c0fe81db0bf5 0x197425e861108ae 0xa8c01b84530962) (w 0x7442f1450f8552 0x114c25e850f0c22 0x7ac01b82a30552 0x7ae10e83bc806f)))) (q (q (q (w 0x1462151c11b0995 0xd7422e42a989a2 0xe32287c361069e 0x168a143c38b050e) (w 0x8622cac5fd06c2 0x1bfc1da42318462 0x172e04886e28b53 0x79a034c03700d1)) (q (w 0xdc08141e7806e 0x178e01b86cc8207 0xe5a0bec03702f9 0xdc3414397806e) (w 0x164601b85908bf7 0x1b3a004c0370011 0xdc28d4611806e 0x18f601b87a28a37))) (q (q (w 0x1e2a01bc0370f6d 0x36405b4649827a 0x19361a986ec81b3 0x1946330835b0b61) (w 0x1b4a32ac3610b69 0xa4c1c546598962 0x1a0e213874e8cbb 0x1a7a35bc3610b49)) (q (w 0x1a7c2dc46cd8962 0x74439346cf8962 0xff422946e38cc2 0xd5424546e5887e) (w 0x1c4e15c86e48e1b 0x15123a7c43f0f3d 0xa0c10c478b8012 0x190a119c2370466)))))))) (q (q (q (q (q (q (q (w 0x2a3c7c3f307de 0x242a3479f8012 0xe8e19483a28f47 0x122a3d5c35d0f3d) (w 0x12c2d147b18962 0x11b623687108097 0x1c461a983630d75 0x168a3dbc1d10c39)) (q (w 0x65c0b747cd8202 0x8fc3d9416f8246 0x97c37247b38292 0x1e8421587250492) (w 0x1b96004854084bf 0x7a23e9c10700d1 0x8c413347d7864e 0xfec1958247008e))) (q (q (w 0x1ad403f82c08463 0x1c94397845308aa 0xdec253407f87ee 0x114e15e868e8583) (w 0x6d235ac1d10d25 0x10ac03f47d983a2 0x1f6e0f485a280ff 0x2fa12fc4b104bd)) (q (w 0x1dda3eec03f020e 0x1f7e35a846b0e6e 0x180c3f0c1390fb1 0x1f7e3ef84710fc7) (w 0x17c23f2c1e90b49 0x152a3efc7df08e2 0x11c402547e78012 0xd743f3404b8fbe)))) (q (q (q (w 0xb043e5845486bb 0x12c43cd8611051e 0x16fc2ad843f07fe 0x12c37484710e32) (w 0x94621582508097 0x126a025c04b08d9 0x1baa147c19304ee 0x1c942158239003a)) (q (w 0x8e6079838a803b 0x6ae11081ab0dbd 0x189c1d483ab0c71 0x4e411083b90356) (w 0xd8c02680d08583 0x12341b1801c809b 0x31c37d446d8856 0x109c21687310c4f))) (q (q (w 0xc9c1b08383091a 0x94c3a846398b9a 0x18c43c1845f0f0a 0xab40fd80f303f2) (w 0xdac3e083890716 0x1c94148801c83f3 0x91414283788523 0x1c5c1c4847f0902)) (q (w 0x1ba61b586310f06 0x1c6610987830c51 0x1e1a316c29d0c59 0x2940db475186d6) (w 0x1dd60ef87748fbf 0x1da623f87690ed5 0xe2c14383470a4d 0x21606180848fcf))))) (q (q (q (q (w 0x33424680c70d05 0x9d421b40c386c2 0x9d6295853f0696 0x332153c1d1054d) (w 0xa9c2d047e986a6 0x10ac20183c08fd7 0x3e427885248807 0xa343a4838b014a)) (q (w 0x1fb63ac81df06d6 0x179a3f7c42d0c15 0x69415947f1854e 0xace1008287071a) (w 0x138c39d84f30149 0x7442f6473b8f0a 0x3cc07c873a8fe7 0x67412082768feb))) (q (q (w 0xa7410082870566 0x120421a87f5033b 0xdac318845f08fe 0x10d614e82130586) (w 0x1fd6011802705e1 0x77c0b5807101f9 0xa9c09886ef0ebe 0x1232038c1d1033e)) (q (w 0x3fc06546ef8856 0x1fde3c284688ebf 0x854314836b05d5 0x1e640b542138426) (w 0x1f7e27887de8ff3 0x1e7a3fdc07901f5 0x1ff614b842706a6 0x10cc31147ff8916)))) (q (q (q (w 0x1f4a239c49d08e6 0x10cc3b5462381fe 0x1dc0cd80fc8867 0x1cf23e9c1ff03fa) (w 0x1f7c292473d86d2 0x1f7e0ef81a503ee 0x13d428980a50451 0x126c23f85230a3e)) (q (w 0x5a409c8137079a 0x90414e836b02d6 0x2961a3834907d6 0x1e6439d84330d41) (w 0x1f7c1a48347014a 0x10d40ef81dd0fda 0x1fd417282130586 0x1d4414e836b0e92))) (q (q (w 0x8a61a286ee814b 0x1682219c07b0719 0x6843fc44f583a2 0x1cee062875e8a27) (w 0x1c5a3afc7690fcd 0x17b23b4c2c30cf6 0x1e640b447df854e 0x8b420382668fcf)) (q (w 0x17f23f6c04704cf 0x119433f82ed086a 0xdac3fa86310f06 0x1d441e6845e886b) (w 0x17340ed88018382 0xf42401c36b0b7e 0x9da1e8c469092a 0x117c0e08805829e)))))) (q (q (q (q (q (w 0x201e23f84810692 0xb1c0e1808305a9 0x1d72404c757098e 0x133426c803b001a) (w 0x5ac07980f9029e 0x13661f7820102ca 0x17723aec2270771 0x117c23f87550542)) (q (w 0xd2429345dd8eda 0x11fc24086e90a2a 0x1d44318829d048a 0x13a374c2e50e32) (w 0x344246804f8532 0x145407c875e8533 0x1d7e3a882450c5a 0x12740c884fd02ad))) (q (q (w 0xea41d584250a3e 0xee4145834708c6 0x13f611083bd0356 0x118c21288050939) (w 0x6ac1dc8349068e 0x109611081350ece 0x11fc0e0814f086d 0x202e1b5863108be)) (q (w 0xb4a219c0770865 0xf5a149c2210526 0x1fa20cac3dd032a 0xa2c1de47e9818e) (w 0x175a1dec2250e2e 0x4053480d854e 0x137c266880909e2 0x1f7a000c7c10eca)))) (q (q (q (w 0x202640684f18cfe 0x2022407c4350dd1 0x13b404a481188da 0x4a409d82c7000a) (w 0x8840d586df05a6 0x176c21285ea8253 0xf1c40884ed854e 0x1b7e1818809101a)) (q (w 0x1b7e36f82a70bbd 0x118c10b87350d65 0x22c0498349068e 0x88437b81ab0772) (w 0x11b43c748118272 0x29a36fc8090dbe 0x1792409c3450eca 0x1b7e36f8815854e))) (q (q (w 0x9341e386e90fe1 0xaa61548244902f 0x20661958303102d 0x53c40dc0f90bb9) (w 0x12040e084c10566 0x197c1b5876d08fe 0x20642fe86250c8e 0xf1c36f824d0656)) (q (w 0x204a36fc3031012 0x24c26386ef09de 0x182409881b90116 0x52c0e188098aba) (w 0xfcc16086190382 0x183c2ae86130c1a 0xc0c19a82e50c12 0x145c29c880a9027))))) (q (q (q (q (w 0xcac30a8751048a 0x184c33f8813049a 0x2bc36f85f10bb2 0x5340b246df8606) (w 0x740da860503ee 0x22c0498127073e 0x102c29284df043e 0xd1438883630f82)) (q (w 0xfcc16086030dde 0x15640ee81df0bee 0x76c2fe85f90be6 0xb0c052875e829b) (w 0x93419585ff06d6 0x77c18180af029a 0x17e42f9855903ba 0x76c2eb81db0bfa))) (q (q (w 0x5fc09040a58dbe 0x1a4c4048165075e 0x7140bfc1510262 0xd8c00e861b02a2) (w 0xfcc16086190dde 0x183c309855d0c1a 0xcd417281df8c12 0x7de18185f1015e)) (q (w 0x87e1c587fb0711 0x24c16886ad09b5 0xfbc09c86f704fa 0x1bbc30c43af8586) (w 0x6f410f8345075e 0xcac30a836b0e92 0x183c05781f7049a 0x78c18186130aba)))) (q (q (q (w 0x1b7c2ec85f103c2 0x55400040a5814a 0xd8c00e85d502a6 0x15442e486ef068a) (w 0x62e385cd0b82 0x40fbc7150fb1 0xc0c057833505ca 0x16f40e181c10b82)) (q (w 0x200c37443af8b7e 0xc0c126832b0b9e 0x136e2df81db0b9a 0x136c2df81db075d) (w 0x13f2052c0a50b82 0xfb411083af8d5a 0xa9e0ed82a689b7 0x17442f486170c02))) (q (q (w 0x7ac27440a5814a 0x109c30186bb026a 0x1234377841d085a 0x14961b085f707e6) (w 0x1fc22e3c01b0475 0x1b2c246469383b6 0x11842f5876d08c6 0x1a4c1b586ef054e)) (q (w 0xc9c198852506c2 0x3fc3e84461814a 0xb341b084610c72 0x3e40ce4461814a) (w 0x12040e0814f0bba 0x50a292c45f08fe 0x70405084630296 0x1a820a1c6f30c62))))))) (q (q (q (q (q (q (w 0xac43418767067a 0x3bc246838d050e 0x50c0f181e10186 0xb3437786190dee) (w 0xdac2ae86090c1e 0x2bc2ec836107e6 0x183419386150be2 0x11842e083030662)) (q (w 0x1c42f44143814a 0xfcc2ba864f015e 0x174405283310c82 0x1faa038c1430c2e) (w 0x50e2d180a583b6 0x6fe0118025037d 0x50a19ec4490939 0x1204159414380e2))) (q (q (w 0xace0ed876d08fe 0x50e03881430b3d 0x12040e082ad1009 0x19fc22f838908fe) (w 0x50c2d24449893e 0x67422f407180e2 0x11fc240871905d6 0xdac0ed876d08ca)) (q (w 0x6761a787aa8287 0x652230c80d0b7d 0x1f620cac24707f2 0x1f8c20186398246) (w 0x16fc18a85d7029a 0x5362d184610bfa 0x11860ed801d09e1 0x1184278c3630ddd)))) (q (q (q (w 0x11840ca87de88c3 0x13b2230c79503b6 0xaca276c78f03b6 0x6940fd871f06de) (w 0x1bdc26c808b0126 0x190c0af81c10272 0x6fc30f863b0bbe 0x1e5427681a583b6)) (q (w 0x7ee0a68461015e 0x7ec159c1db1029 0x76c3ef41fb829a 0x70c04c86b088c3) (w 0x1c43ca81fb08c2 0xaca0fdc14d03b6 0x7ee0a681fb062a 0x24c1cf84ef014d))) (q (q (w 0x100c09181b90116 0xd142ea876502a6 0xb9437780010daa 0x5242e683150aa2) (w 0x16f43e481f70382 0x5340ed80af03f6 0x7de1a482768003 0x7e422f847f0902)) (q (w 0x195c322836b0c62 0x11b438c86950cda 0x57c33f81c1029e 0x57e33481db037e) (w 0x177c1b582290891 0x76c38c815f0bce 0x1e54336415f8cd2 0x2bc1268817101e))))) (q (q (q (q (w 0x50a0fcc66903b6 0x19ac1b584c11036 0x19fc0e08811029e 0x201a0a1c1db037e) (w 0x4a41b58631086a 0x6940a185e70bd6 0x2bc0fc815f0f1e 0x433481bf0e32)) (q (w 0x1492094c14d03b6 0x13043c18631086a 0x76c38c865f06d6 0x53405786690252) (w 0x6440fb41298002 0x12040e0876908be 0x200c374876d08fe 0x17342e785af06d6))) (q (q (w 0x76c00081290b86 0x2640e14001829a 0x1cfc01d412985fe 0xbec0e1403b82d2) (w 0x4ee09d875c8287 0x26417c823f07a5 0xe9c1f38151054a 0x11fc249820482bf)) (q (w 0x3e40d18200834b 0x8940d2847303ef 0xe9c1f186ad0442 0x534052859e834b) (w 0x1d9410f40018002 0x70c0a786ef068a 0x2962ae860f0382 0xd941b581430c29)))) (q (q (q (w 0x17c405780a50be2 0x1832052c613062a 0x1854358814d884a 0x19fc30d83ef0c12) (w 0x184c18a81c30132 0x1344291821e83f3 0x52c0fc80a10146 0x7040e1813b029e)) (q (w 0x183c24f846308fe 0x184c18a855d0c12 0x4a40a6413b87de 0xdac30a815f0c36) (w 0x18641f7813b06ca 0x17c430480af014a 0x11ea052c613062a 0x186c0a883eb02fe))) (q (q (w 0x17c405781df032a 0x185430985c1062a 0x8a410f836b0bb2 0xc542ae860f015e) (w 0x7840f185a50c26 0x17c403885c1014a 0x1acc1dc41298002 0x1bdc045809305a2)) (q (w 0xd241a385d90272 0xfbc2ae86090c1e 0x11a411286b28277 0x22c04982cf05a6) (w 0x17640a6c1390dee 0x4ec10f8369092e 0x784094861907de 0x1c405780a503c6)))))) (q (q (q (q (q (w 0x17c42ae86090c1e 0x430985c1062a 0x1d443d9845e8003 0x109c37640a58382) (w 0xa5c24483530253 0xc4c160413b8916 0x5fe045862082bf 0x77e16182c7014d)) (q (w 0x2920fcc7850939 0xa9c2d140a5860a 0x167c000807103d2 0x7ee000807103d2) (w 0x1c40fd81e90b41 0xabc26941fb8002 0x81621b82770a7e 0x117c1c68191079a))) (q (q (w 0x12040e084c105d6 0x76c3b6846508fe 0x7a2152c30d06d6 0x7ec2d2800100e2) (w 0x174415386168003 0x42f480010c02 0x1c6213879e8003 0x24c1cf812b0369)) (q (w 0x1e1424f41fb836e 0x137c0fd8349070e 0x7f40ff819b0346 0x15aa0fdc1d10eea) (w 0x1c4421484050e12 0xb6426f42a78dde 0x1a4427c42b3898e 0x7442d181fb054e)))) (q (q (q (w 0x17c42fc85f30ab2 0x17f42eb8001062a 0xb061f683ae854f 0x6d40a481970e35) (w 0xb660ed879303fa 0x2ee0e880bb080a 0x7f40da814902dd 0x74420281db0f26)) (q (w 0x18bc26340bb8176 0x29c095813f09de 0x22c0df87c9036a 0x7fc0db80f30126) (w 0x2ec079c1d103b6 0xb6205dc2e5015e 0x11c0b7c1d10812 0x159205dc0bb066a))) (q (q (w 0x17d421484050e12 0x1694377835306c6 0x4fc26d42d98002 0x40ae82d90c32) (w 0x1aca17dc6090c1e 0x24c0458421068e 0x6e438583b90356 0x186409f83ed0442)) (q (w 0x183c195860d05b2 0xe1e181855d0c12 0x117c05283cd0c35 0x87a052c36b0382) (w 0x101c05281e10452 0x28c3a8855d0c1e 0x1b021cfc36b0942 0x70422f80a5079a))))) (q (q (q (q (w 0x107c1bc43af86d6 0x1acc35683bb048a 0x87c1a4834705a2 0x6e404983af03c2) (w 0x2841cf8619027e 0xdac3a884a10146 0xe1c19a8615049a 0x2ec30786090aba)) (q (w 0xa9c1818001015e 0x4ac09e80968177 0x25e3e481b50106 0x15b431281d1036e) (w 0xa9c05780bb0c26 0xa8414f845e8177 0x1eb423f852286f3 0x29c02a80510eca))) (q (q (w 0x134400284c709e6 0x64400a833c80a3 0x13cc27084e3012a 0xde404180a709de) (w 0x13cc0c884e2802b 0xb5423281df093a 0x70400ac379002a 0x76c0df876503ee)) (q (w 0xb9405783a50452 0xb1c04182d680ab 0xb04096814100a2 0x176c2ef85eb0442) (w 0x2bc1d28379037e 0x15417281db02ba 0xc0c19580558002 0x1ba204ac2a70176)))) (q (q (q (w 0x4b60ed836b1002 0x25419a824d0bce 0x176415380bb0606 0x25605d85e50176) (w 0xde40df875703f5 0x3cc11481db062a 0x3ce04987728177 0xb9415380af0175)) (q (w 0x77e0c885dc8177 0x1d4422f80f90482 0xdac152812d0982 0x76c18a8379037e) (w 0x2ec38c81fa825b 0x76c18a81bf06f2 0x1cac05340bb854e 0x7f40ec81a30336))) (q (q (w 0x8e61b782388583 0x8e40e080150385 0xc540fb8555015e 0x1ab200ac2e503b6) (w 0x54c02882270282 0x176c2aa86b10bda 0x26417283150bc2 0xe9c0aa87f68283)) (q (w 0x17b420086f882ab 0x27c16b821d02aa 0x70c0a08083058e 0xd2411485eb0382) (w 0x40578055002a 0x7dc2f085db0aaa 0x70200ac1db062a 0x179a02ac1db025a))))))))) (q (q (q (q (q (q (q (q (w 0x2ec2ed8055002a 0x186a00ac2a7012a 0x22c02881530d62 0x186409f80f30372) (w 0x2bc17d82d90c1a 0x7042ae86090c1e 0x185418a81c30132 0x13f408d815680a3)) (q (w 0xfec29186190a02 0x18341f0861b043e 0x2941e6847f0322 0x18c4051845f075e) (w 0x70c028836b0ea2 0x40ae80af0382 0xc542ae86090c1e 0xc541f681aa80a3))) (q (q (w 0x27e1f186f080ab 0xbe417f823f0c36 0x186c12382f6814b 0x27c0ab40bb82a6) (w 0x131c28c84fb0486 0x15430680bb09a2 0x157430480f3027e 0x27e18a817f0c2a)) (q (w 0x71430680990149 0xd9424c809f00aa 0xc542ae860f043e 0x4fc30a81e103c6) (w 0x1acc37f83ba813f 0xb441a28349068e 0x4fc0dc809f0116 0x2bc16c861901e6)))) (q (q (q (w 0x1824307800102ba 0xa9c04a80510aba 0xfb4315409f802a 0x11fc35683b90a3e) (w 0x1acc0dc846905a2 0x8a430c80f3027e 0x28410f8349068e 0xdac16184a10ea2)) (q (w 0x1440f181e1013e 0x18243078095015e 0x5418a82a70aba 0x6da00ac0150bb2) (w 0x1f240e882c10106 0x191c2b680af0bca 0xf340ef405183b6 0x3e43c9878308be))) (q (q (w 0x15b40e182a50146 0xdac0ed86470c4a 0xa9c00a861300a2 0x11c0b7861280a3) (w 0x18fc15380010bca 0x600a8051063a 0x1fa43d387cb0919 0x3bc16685a30b2a)) (q (w 0x1a4430140158002 0x541c583450dde 0xc9c2ff836b03a2 0x43ed80010606) (w 0x6dc38c8096802b 0xc9c0e881db0d36 0x416680af0606 0x4c2654051802a))))) (q (q (q (q (w 0x169c07c818b0236 0x7fc0fe81b50106 0x1f243aa83790eea 0x7a40ed81b70f26) (w 0x74402880150002 0x109c3f4860a802b 0xa94077848d0f4e 0xd842aa85db0bc2)) (q (w 0x5419385d70bce 0x7a400a85a10002 0x5600a85a10002 0x5400083270fc9) (w 0x25606185a480a3 0xbc417581bd0ec5 0x204bc3e90482 0x1e1204ac015012a))) (q (q (w 0x18c422f80a30322 0x27e1b581c10386 0x9fa052c3ed0945 0x102c30c8233046e) (w 0x14fc3b58437014a 0x78404b84d30f0a 0xb8c10e809f03c6 0xa1c1c683450562)) (q (w 0x183c04a80ef0716 0xdac2af855d0c12 0x18342f88615061a 0x1440008331002a) (w 0x600a80010fca 0x62c03b80d301f9 0x1e4c0e881fd03fe 0x15d432780af0386)))) (q (q (q (w 0x4300861703b6 0x1460e88690802b 0x600080150bd1 0x70403b818b0545) (w 0xaca00ac1fd03fe 0x540eb80778256 0x2560da80930116 0x1edc04bc1b703b2)) (q (w 0x181c32d86370b02 0x27e000861d0ce2 0x1bec19380ff0705 0x88c3c087e9018e) (w 0xd84246842d084e 0x16ec000809f0cce 0xd438f409f8002 0x2ee2138222806b))) (q (q (w 0x6000809f0bdd 0x4c0e180830029 0x7643ea8790802b 0xc7c38e85968107) (w 0x15b42e58548813f 0x1b6c2c740c38046 0x3e610a82110c4a 0x4ac264845103f5)) (q (w 0x6dc0bf80930fb2 0x3e4061875903a2 0x6d207ec001013e 0x77403d812b8c92) (w 0x3dc3458203071e 0x7443ba80fd0b2e 0x27c07c80c30eb2 0x1a442cd407b8002)))))) (q (q (q (q (q (w 0x1c9c1a280010dde 0x1bbc09f8662813f 0x1ec1a2809f036a 0x7440db407b83a2) (w 0x1ec3718598813f 0x135c01e407b8002 0xa4436940c3898e 0x3f63cc80b681f3)) (q (w 0x184c00086d90b19 0xd4c2fa412d80f6 0x4bc343414186c6 0x183c20583c50c32) (w 0x874091855d0c12 0x4fc30c412f802e 0x4be097814082ab 0x169409786ef02a9))) (q (q (w 0x24416282db021a 0x42c68617062e 0x4341148154821b 0x1ee03d8613025a) (w 0x19e2086c0010b12 0xd8c380412d8dfe 0x5560cf8778825f 0x5540b7c1db0bad)) (q (w 0x55603d85e9021a 0x115c218819b03f1 0xab42f5874b080a 0xe3c02a87c10556) (w 0x17842ed85550472 0x18d20c5c1970bd2 0xeac1d4808f0112 0x8841f683b90dc2)))) (q (q (q (w 0x62c1a286ef0bd6 0x17842ed85550402 0x5bc2f480f7062e 0x1f1c23287048113) (w 0x10ac22b8431093a 0xd4c1a1408f8812 0x62c3d3860a8317 0x17ac0d285ed0f4a)) (q (w 0xdac15585e7011e 0x15541c5838f06ca 0x8040cb85bd0bb6 0x112c397408f8bd2) (w 0x4b4245848d0bda 0x60c33c412d8812 0x4b42f3418b83fe 0x1bbc2f5818b0dd2))) (q (q (w 0x17a4100808f068a 0x2240b785bd0bbe 0x5542de80f7062e 0x168403d85e9021a) (w 0x12440fa82cd00f6 0x1a2c0c082008113 0x1ec0b7408f81ee 0x23c24881f5059a)) (q (w 0xb3403d85890112 0x2260fa84910002 0x1244166807b0bd1 0xefa044c08903ea) (w 0x302047c4050856 0x34c00a410d8086 0x5561a6845c825b 0xa5c213834d0dc9))))) (q (q (q (q (w 0x16820b7c4890916 0x24298418b8202 0x6dc09681b4834b 0x6da096c7c903fe) (w 0xa542e341dd8116 0x6761aa819c83bf 0x70a0fbc04b0381 0x12dc38941f98096)) (q (w 0x846198877e83f7 0x712013c0270c59 0x11d43a842158096 0x88e34f813a843f) (w 0x1b1a10bc2170d65 0x12ec0b742278976 0x816150820482df 0x1da0afc3f102bd))) (q (q (w 0x12f43bb407783a2 0x87e182821e8453 0x6aa11bc3ed0e15 0x6cc00a41ab8626) (w 0x1de09e8076802b 0x70a0a6c04b0299 0xc401a423981a6 0x90e25d86d2806b)) (q (w 0x34203dc04b00f5 0xc3c34c42918036 0x40448596852b 0xa8e235849103ea) (w 0x1f32152c4bb0d71 0xa9e0ed82a30976 0xa8a156c0070a95 0x109c0aa4227844e)))) (q (q (q (w 0x122414b848b0567 0x8dc0d987608583 0xb16110831907da 0xb6c16981b3059d) (w 0xb1420e848f068a 0xfb418c82210d22 0xa942fb85d70976 0x6ce11382a30b46)) (q (w 0x11ac0ff82390fa5 0xa8c1c281bf06f2 0x62a0d9c1b3054e 0x6cc15181d10976) (w 0x62c0b782a28317 0x1794348866282df 0x5bc2f281d102de 0x24c09e81ba82df))) (q (q (w 0x62e1a68242827b 0x6ce21584bb0911 0xf020ddc16f0546 0x402113c2b50ef6) (w 0x8e623580890976 0xb02121c42708b9 0x11ac04482390976 0xa5c08082b28473)) (q (w 0xa8e25d84890916 0x1a8210bc2170771 0x1e1a153c6290ae2 0x3dc35442b388de) (w 0xb0621f84ae856b 0xb1614e87870c95 0x1d02153c64b054d 0xa7c16242c781aa))))))) (q (q (q (q (q (q (w 0x10ec097860a858b 0x12c425584a906f6 0xb560ea85e70b42 0x12aa16bc4b30201) (w 0x7543a483650962 0xb562eb82d5013a 0xb5616a81d10e4e 0x8e416a87270bdd)) (q (w 0x8e416a85ef03a2 0x12241a980ba85ab 0x17ba05dc48b052e 0xb5434542d983a2) (w 0xbee36181fe85b7 0x12dc15c83770745 0xc1625b851c85ff 0x552022c04504c9))) (q (q (w 0x12cc245415586b2 0x12cc08087b902aa 0xc3e213874c82ab 0x122416a868b00e1) (w 0x12c42458353052e 0xb540aa82fb02aa 0x1a42fd87ae82ab 0x16ec36b810085f7)) (q (w 0x8e40aa82db0ce2 0xd1c16882168203 0x1ff424441558692 0x109c0e8860a85b7) (w 0x12c409783530912 0x122a097c1010f62 0xb5e16b84b105b6 0xaac2dc868f0b55)))) (q (q (q (w 0x1d1c1c7867900aa 0x12c43d88489068a 0x65c0c081830b6a 0xc6c08082d50402) (w 0x1b0a0c0c2a3025e 0x4be09781810546 0x8e409782d90201 0x4be1a887bc8203)) (q (w 0x3620c0c34f0e61 0x4e40b540d581aa 0x36e06d81f881b3 0x15020c1c33f05c5) (w 0x6aa100c54507c6 0x1b84045809302aa 0x6ae110831307da 0xbb417580a3004d))) (q (q (w 0xbac05082a885ab 0xaa618382c30e92 0x145c050824505dd 0xaa41b8851f0d0a) (w 0xb72154c3070586 0xdd43ce42d98646 0xbbe1a7835c85b7 0xbc2189c1db0259)) (q (w 0x744096431786d6 0x11ac2c9858f0a92 0x4b62c4858b03b6 0x1872191c2bd08b5) (w 0x5440e2407b80f6 0x16942138140867b 0xd461aa86c48687 0xa0c004821905b9))))) (q (q (q (q (w 0x1fb41e1821a86bb 0x8bc10c4371880e 0x81c08881e686ef 0xdec0004387841a) (w 0xbde02582f706e6 0x12221b9c3070565 0xac41c4437b897a 0x10740f5430b8616)) (q (w 0xbfc1cb830483d7 0xd4c3dc878a85ff 0x2540db430586c6 0x12c32b86330afa) (w 0x199204ac5ed03b2 0x25633a80950d9e 0x195c319857d0625 0x181404a85ed0096))) (q (q (w 0x12f430d40958fe6 0xc142454095812a 0x71c1c34095812a 0x25604a85b8860b) (w 0x82410681b103cd 0x1f6063807c841b 0x89e21586a7044d 0x25604a82a30cdd)) (q (w 0x110c22681030741 0xb6e1a6837505b6 0x13dc043809b0109 0x794286850b0992) (w 0x2162ad8563003e 0x6ea043c0070a85 0x8a42bd409b8202 0xd4c21382828377)))) (q (q (q (w 0xe1e1b085428627 0xbf42b94397800e 0x1c015800b061a 0xe7e1a88303005e) (w 0x153c18a82a30aed 0xbf21cfc007073e 0x150a17ec02f0056 0xe2a1d0c00703d2)) (q (w 0xbc015828d0e42 0x27c2ab43a3873e 0xf841348566813f 0x15ec09f82170356) (w 0xbc0148569003e 0x1c2a780930116 0x404f82d10cb2 0xd1c2a181090aca))) (q (q (w 0x2c23883450692 0x155c00383a10a9e 0x1044041409f8ab6 0x2541d683cf03a2) (w 0x954127857b0f42 0xa1413185670442 0xb0c38b8367043a 0x4242b985650002)) (q (w 0xd94155854305f2 0xe8c1c5838f0126 0xac077809f02fe 0xa42b18569003e) (w 0x155c0058471005e 0x156c00383a10a9e 0xa401580bf073e 0x27e1f781ba8107)))))) (q (q (q (q (q (w 0x17408c83450dcd 0x21a08cc08300c6 0xd1402e81190532 0x12d429d4087800e) (w 0xc242af836b0916 0x466003855b0202 0x46436483630625 0x150c2af836b0a76)) (q (w 0x1c00581010612 0x46604182ad0ab6 0x93c05283f70af5 0x15fc10280270f2e) (w 0xb243b58431079a 0xe2417680f508ca 0xdac18b81e3052a 0x7140c78563003e))) (q (q (w 0x11c41cf86f5013a 0xb41ef40a58ab6 0x29429d843f005e 0x2c04182ad010e) (w 0x2343b9417f800e 0x159c04282670af6 0xbb4120836d06ce 0x63c01780290cfa)) (q (w 0x5442a981530dea 0x2162ad809d038a 0x2cc05b800d0991 0x130c0f280f50a1a) (w 0x7962b18569003e 0x79406e80f10715 0x2540a980850596 0x7140c780a502fe)))) (q (q (q (w 0x1c00585570dea 0x2740438471073e 0x1a9404182ad0ab6 0x17403280630232) (w 0x14ec3668542810b 0x21407b8295000e 0x18c02e81190d4a 0xab4003800b00ca)) (q (w 0x15ca032c0870106 0x130a032c06505fa 0x10042a9408381ee 0x15fc01387970066) (w 0x7143b583cd0862 0xbb40f081e308ca 0x2741b586f5062e 0x60a019c24d0ab6))) (q (q (w 0x12bc3cb837f04c2 0x15fc031c43f00c6 0x3f2042c1d500ca 0x34061408781ea) (w 0x158c00f82c701aa 0x3c0dc8556814b 0x2342ab400f801a 0x2942e2800f016a)) (q (w 0x2140a88153010e 0xcc29d824d05ca 0x63c16580070016 0xe7c37a809d038a) (w 0x20a042c55b08e2 0x20e2b4818f003e 0x2dc006871f0079 0x137426a80830166))))) (q (q (q (q (w 0xe7c2b18569003e 0x19201ec18f0ab6 0xa2c3b8406380c6 0x8b42bd84a3076a) (w 0x7c23c82e3043a 0x2961a284670ad2 0x294100822d05c5 0xd14031809502a6)) (q (w 0x2dc0068075071e 0xb9c01e80f50166 0x7140ea808506da 0x27417282cb0dea) (w 0x2c019853b049a 0x156c238839f000e 0x11c41e481c4801b 0x11c40e2403d8ab6))) (q (q (w 0x1a041c740638ab6 0x3c27380f500ea 0x8b4031818f02a2 0xbb41b6824d0ad2) (w 0xcdc003800b001a 0x27403282e50672 0xab42ad8471073e 0x12ac22784ae80c7)) (q (w 0xbe017802904ca 0x1024017821d0b51 0x3d403a838f068a 0x9342b4818f09ce) (w 0x7142a983a703aa 0x18c2bd833d001e 0x19f4019853b007a 0x34176836d06ca)))) (q (q (q (w 0x1941728339066e 0x11c41cf82ad013a 0x3e003800b0ab6 0x75400782c10afd) (w 0xbb41b280330a76 0xb9419c8337001a 0xe7c156809d00ca 0x1c005855b08e2)) (q (w 0x3e2ad82ad0dea 0x712017c6f50ab5 0x274238802f0106 0x2dc07a836d0ab6) (w 0x27400682ed001e 0xb9419c8033066e 0xe7c00582ad00ca 0x36003855b08e2))) (q (q (w 0xa420481ad02e1 0x1232007c553005a 0x13a2016c007070e 0x10b421582830476) (w 0xc94003802d084e 0x36006857300ca 0x157c0918131001d 0x155c04881b90202)) (q (w 0x1c006854f0676 0x1ec2006c2ad00ca 0x156c2388001072e 0x13c34b400f801a) (w 0x1c084836101a2 0x1c007854300ba 0x10a4399400f801a 0xb62788283078a)))))))) (q (q (q (q (q (q (q (w 0xd9c26784830299 0x158c2b4801f06d6 0x1c7c0cc8164805f 0xe2c28980a301f6) (w 0xef40aa802f0e92 0x22c016857b0ece 0x4c40dc87e90126 0x71c2a98147013e)) (q (w 0x15a400f802b017a 0x2bc00580290ac6 0x3408481f50a9e 0xb9419a80070a86) (w 0x156c1cf800f00ca 0xa401580bc805b 0x6ea014c00d0212 0xa40e3855302be))) (q (q (w 0x15a400f85570016 0x1c007854f0ac6 0x34032832b0ace 0x150c2ab802d0ae6) (w 0x74404b400d800e 0x158c2b4801f0aae 0x2c2b2800f0a9e 0x342ad8471000e)) (q (w 0x34c0ff40078546 0x361fb80948017 0x252007c3c70495 0xf5c04a401f887e) (w 0xae1ee80948053 0x252016c3db0129 0xff404a402f87be 0xf61fc80948067)))) (q (q (q (w 0x252027c4010129 0x10e404a405d87fe 0x196220809480c7 0x25203ac2470129) (w 0x106404a408382b2 0x25e2228094810b 0x25204fc3d90129 0x8ac04a40a58ea6)) (q (w 0x2d628d80948167 0x25205bc79b0129 0x1ea404a40c38e4a 0x356375809481a7) (w 0x252078c7030129 0x1d3c04a40f58e5e 0x46612f809481fb 0x2520a3c1fb0129))) (q (q (w 0x1fc04a414d88a6 0x54e118809480ff 0x25200ec01d0129 0x3e404a4159832a) (w 0x25636e809481f3 0x11620482bd0089 0x1c140850f0add 0xd720afc1010a9e)) (q (w 0x5fe1c2832f033a 0xa040bf81b302dd 0x1244000827904fe 0x7d40af854b08d6) (w 0x35c1c5415f800e 0xd5416c40d786de 0x1a6003806882ff 0x40a0c1c00703cd))))) (q (q (q (q (w 0x1c2f14103800e 0x5f6003817c831f 0x16420cac0070bf5 0x1c13c4199800e) (w 0x6ce0038280833b 0x9fa0ddc0070d55 0x1c10c41e5800e 0x7ee003861083cf)) (q (w 0x2d20ffc0070575 0x1c31e40b5800e 0x54e00381528403 0x188a10bc00705f5) (w 0x1c1bb4219800e 0x8c600382fe8457 0x83211dc0070609 0x1c16d420d800e))) (q (q (w 0x2e0058014800f 0x198402580890dad 0x5425e8616802b 0x22620e8488802b) (w 0x2ac07380df0415 0x7c03f81188157 0x16d400a87fe80ff 0x19da00ac0150912)) (q (w 0x8bc0ef40df8662 0x1b5c0af84e9025e 0x10b4038842b0d3e 0x195424640718b6a) (w 0x1152038c01500e2 0x12f40d6842700c6 0x1a7c2da411980ba 0x540388617097a)))) (q (q (q (w 0x1c600f84a6802b 0x1fa00ac0150bd1 0xd1432c407f8962 0x5d60e38174845f) (w 0x6d40db800b0385 0x4b42ce400b8096 0x4aa096c04b0002 0x80c0d186a90042)) (q (w 0x8607b831f03a2 0x80c0c681db0be6 0x3dc0e887750d16 0x19ca095c015025a) (w 0xd840e886ef0d22 0x4b4080812b0cce 0x6343ba8020825b 0x8607b82030d16))) (q (q (w 0x3de096812b0b75 0x13a403e801b025d 0x123421685a50d06 0x1ec35b80f700f6) (w 0xa841e7407b81ee 0xc843ad407d853a 0x4ae1ad85ac81ef 0x4b602583eb00f9)) (q (w 0x4be116832d05c1 0xde20c6c1010c8e 0xa942d641b783b6 0x5d60d68174838f) (w 0x5c6023863902e1 0x3141be80a901d9 0x1abc3238315058a 0x51429640a982da)))))) (q (q (q (q (q (w 0x7f40ea80a902e6 0x7ec2d681d10432 0x183c0b881970352 0x1014025804702ea) (w 0x3b618f82b48153 0xe34077817d0b59 0x196c00a829f0536 0x164c18f80ed0c1e)) (q (w 0x2a632d80150152 0xc6c16282310c1d 0x164c09786470202 0x12c32d80a9038e) (w 0x183c0c6807a8153 0x20a2c5930452 0x12440a281c702ea 0xfa40a4863b0152))) (q (q (w 0xa74025807d07aa 0x4b42e484050542 0x194c1f1807c8003 0x126a000c04b0002) (w 0x118c14f82a10096 0x94432d407d8002 0x41d3865300fa 0x1f61f980f68003)) (q (w 0xc6432381e90b59 0xd5416e40a98606 0x1f5c32540f7865e 0x1cd423282eb0b5a) (w 0x4b614f829d0096 0x51614d86810711 0x3dc00a416d853e 0x30a07bc21d02da)))) (q (q (q (w 0x30c329416d8002 0x87407b86470442 0x1f42c980a904ae 0x414e829b07e6) (w 0x194c1f6872880fb 0xc7414e829b02da 0x3dc0a2864681ef 0x95a07bc31d053e)) (q (w 0x87418e829d0536 0x1fc32940f781ee 0xe1400080f707da 0x754256407f8cb6) (w 0x3de1bc86a9097a 0x1fc248807b035a 0x1f42e48385063a 0x23c0c5823280ff))) (q (q (w 0x6e2047c1ad044e 0x192c178813f0162 0x191c096817f0b26 0x96c12b821d0442) (w 0x464047865307da 0x17414f829d0536 0x1f42e4807f002a 0x17e2047c04b0002)) (q (w 0x23c058c60f036e 0x23e054807f0e72 0xb404180b700d1 0x12dc15f80fd0492) (w 0x174047865b003e 0x1f42e4824d0002 0x2d203ec07f002a 0x1f431d865b0002))))) (q (q (q (q (w 0x10b4004823c80ff 0x51c1358427000e 0x4042c98333008e 0x4027807f0c1e) (w 0xd44323865b0966 0xaa003c07d0c76 0x1ce4386402b80ea 0x1c057816f070a)) (q (w 0x1a74325407f8c1e 0x164c18d83110c8e 0x12fc08a86be8107 0x1fe041807f011f) (w 0x20e25f835b0d45 0x16b2054c10f0b59 0x1f431d80a90106 0x192c39686468107))) (q (q (w 0x17e40418329065a 0xa7c025808f0b26 0x2c403f807d0c76 0x3dc32d4007800e) (w 0x6b411d407f816a 0x1fa054c4bd0107 0xc7c03e863b0002 0x164c0d68007002a)) (q (w 0x7cc0fd407f8152 0x5340ca40b181a6 0x1ec05880d30962 0x18ec003807f0002) (w 0x1e1c323400780fa 0xc0c194832d0c96 0x18ec14f829d0096 0x24296407f80fa)))) (q (q (q (w 0x40c09581fe8163 0xd4432381010b26 0x1f431d804f010a 0x191a042c00100fe) (w 0xd5433b40b58136 0x1fc042865b016a 0x1fe003807d0c76 0x12cc32d812f0169)) (q (w 0x1c03e863b00fe 0xacc0a9864a80ff 0xa7406f8647062a 0x164c0008007053e) (w 0x183c03f801501da 0x1d62042c07d0c76 0xcc41b840b5862a 0x2141a280b50c8e))) (q (q (w 0x1fc00a80ed0b26 0x1c03e863b0c1e 0x13c1e1852c80ff 0x2ce21780b2810b) (w 0x5205bc3530b59 0x1b642c9808f016a 0x2c421480a50246 0xd140428647016e)) (q (w 0x18ec00380b300fe 0x1fc373800100fa 0x1b9c1b085ac800f 0x12c425d807a80ff) (w 0x1ec11185ac80f7 0x1b4203fc64700fe 0x12e4100406380c6 0x17c0cc408582fa))))))) (q (q (q (q (q (q (w 0x12fc00a405f80ce 0x23e087801480cf 0x52052c4b30029 0xd5400a40b78976) (w 0x37e197801481a7 0x52076c3990029 0xd6c00a40f78722 0x40e085801481fb)) (q (w 0x52085c3570029 0xe5400a410f86b2 0x4ae1ba80148233 0x52096c39b0029) (w 0xae400a412f8726 0x51e1998014828b 0x5208ac1150029 0x41400a414d869a))) (q (q (w 0x45e08b8014820b 0xe0a00ac39d0029 0xe141c04153870a 0x1ee25e807a82db) (w 0xc5a0b8c0d30ca1 0x1f40d5417388ea 0x5f623e82d482eb 0x5140a680630161)) (q (w 0x1fc1a280b5021e 0x178425e848b0066 0xa7c14e837280c7 0x1c3f085c8816b) (w 0x5fe031860f0bc2 0xf405980970161 0xbdc32d817f0af2 0x2d4153832b00ea)))) (q (q (q (w 0x16402b826d04e2 0x4042c9827300a6 0x1784031860f00fe 0xf40ac816e807b) (w 0xb3408080b5054e 0x183c2f0800700fe 0x16402b805300c6 0x1e139827104da)) (q (w 0x1c31d807d0bc1 0x1c00085e0800f 0x1e3e185b08003 0xf62fa800902bd) (w 0x1372029c0010999 0x402d40578002 0x16e00084e280b3 0x149a031c00109a5))) (q (q (w 0x426240758002 0x1fe000874480fb 0x3ea04bc0010e3d 0x43c240b18002) (w 0x2d600087d28167 0xd203bc00100ed 0x434240358002 0x556000815481f7)) (q (w 0x2a0afc0010551 0xd040b640018002 0x5fe11185b08017 0x82a0c5c539086d) (w 0x10b4094408f811e 0x63604486788253 0x1e3768129000d 0x17ba094c1d703f9))))) (q (q (q (q (w 0x3ea05dc0bb00f6 0x2340dc4197844a 0x37c16f408d826e 0x4de1b5843281bf) (w 0x9da0ccc36b0fce 0x62a0d4c25d0512 0x11fc17582450a2e 0xc34318845f08ca)) (q (w 0x1e41c4418b86d6 0x1b4037838c8357 0x62c3cc81a880df 0x10c411f802d07c2) (w 0xf3410283890292 0x7040c8846505d6 0x117c23f86f30146 0x12040df82e50426))) (q (q (w 0xdac238830d0c62 0xe400181568317 0x13fc144825d006a 0x1640be80b309aa) (w 0xf841c4818b00ae 0x8fc1e6802d040a 0x70417581490322 0x1194240847f0862)) (q (w 0x18c422f80a30142 0x11c40df82130de6 0x1bd41b5830d05ca 0xe611485d28007) (w 0x16f42c480a90bb1 0x64600181db0317 0x1ec309869f0b49 0x122c21382ee8353)))) (q (q (q (w 0x2a42cb84bd0912 0x109c0c041a98352 0x12f4244848b052e 0x6440d485cd0b82) (w 0x1daa0c0c00303b6 0x18620c8c4630796 0x166a0d4c07b0eee 0x6de25e80a90eee)) (q (w 0xf8c0c581a90072 0x87c0de819107a2 0x76c1b584710e92 0xe60c082c30006) (w 0xbaa0c0c27b07a1 0x62e1b584670322 0xfac0c581810389 0xc34238803902a2))) (q (q (w 0xf343b540398006 0xbb417881c508ca 0xc342388039013a 0x1742e9403986d6) (w 0x10dc20683b7001a 0x119c0ab811b07c2 0x21c02c853d09fe 0xb40f081e30fea)) (q (w 0xbb4232876b0862 0xc0e281490072 0x11c418682f1047e 0x622006c36b013a) (w 0x10dc0e98413081a 0x44c04680130022 0x139429e800d012e 0x1fc01380590ed6)))))) (q (q (q (q (w 0x21c0e284650596 0x84c3fa82ed05e2 0xc341728471013a 0x7840f181db06d6) (w 0xe2a006c0390006 0x4e05880118696 0x5ac09b807f09d6 0x76c1b5830d006a)) (q (w 0xd600181e103c6 0xdac18681370ff1 0x10dc1378034810f 0xb2c164876b004e) (w 0x1d2417682f108ca 0x84c0068039037a 0x21c02c853d05ca 0xc341b584710fea))) (q (q (w 0xd600181e103c6 0x23612980b10719 0x10da04ec36b0fea 0x119c3b581210826) (w 0x131c04e82eb08ca 0x14f417282130062 0xc61b587f500b2 0x1dac21b826f0025)) (q (w 0x1e1c38384650027 0xc4013817d013b 0xd40e281670142 0x1fc02c84eb0a7a) (w 0x7840f181db010e 0xc3fa800d0072 0xc6238830d06d6 0x5840998125098d)))) (w 0xb2c0de803b006b 0xdac013817d02e6 0x78402b84d500fe 0x3b83c6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949674379627129561587718),(1,572010484828979255),(2,14794586003383372529668),(3,1153050162098765908),(4,128657491853445),(5,1144036911503073377),(6,572010484828921881),(7,13423403111),(8,861635587262143584295285522464),(9,150581143224720704692726628695435147174740550531692933135923806214),(10,9445732885817342951520),(14,1031440876592234598),(15,17114718310),(16,38386973738388089511256089),(19,3763460089245669244944),(20,130857454583910),(21,1044953324540182630),(22,1071984267951915110),(23,130855172620390),(24,38387232132428804185727012),(25,15638012006),(26,7971244485712583221896862419271686),(27,8634103165972662255773),(28,572013784035156023),(29,778585566117210779885113609494603522761694693701514821638),(30,1053962173263904895),(34,905332389907341457),(37,974901),(38,112710680551557),(39,128106594902118),(40,6778527797),(41,1783450743219552262),(42,3726679202636424093732),(43,1751925545827958790),(44,1823983139865886726),(45,1805968741356404742),(46,15637749862),(47,106114281889949),(49,1841997538375368710),(50,16040452198),(51,17248559200),(52,11678236816),(55,436900846807162893),(56,140754602934374),(58,1769972933713297474),(59,1967557159286397832114633198157830),(61,2105397),(62,1751958535203815490),(63,14462819345579271913478),(65,140750441750681),(66,17114341533),(68,2097261),(70,1081714102921686240568715827832074758099378182),(71,9445602264932790018144),(74,1062975417483559014),(75,163424709428498568361369796612),(77,116556756066369),(78,150581143224717711537373375005926338736939563409520608672449953798),(79,71939646024751076688076836),(82,17249067104),(83,10256777031044749778962),(84,12953395353),(85,1153027619291332759),(86,14362591383),(88,19344510362924130062434310),(89,314473947251642101741538902022),(90,29016618026736846693924870),(91,2105440),(93,17046937726),(97,15369535590),(105,14832803936),(106,129757741351014),(107,38387896309796549945917471),(108,3837377660034230853640),(109,427876053152079903),(111,120960574496864),(113,14362566807),(118,141302211223648),(120,140203303420006),(121,55531041890309),(122,1071984269093052518),(123,122610379333728),(124,1153047412916944998),(125,262470491963644302907209203716),(126,14832345184),(128,5704785945),(129,88521223381088),(130,106113677910112),(133,121510330343520),(134,7969898764533436194949),(135,14832738400),(138,106113677860960),(139,106113677795424),(140,141302211256416),(147,119988322805682997972582406),(148,292766964819296303),(149,140202699612256),(150,141302211158112),(151,122610379268192),(155,4685909892270431543313),(157,140751716720724),(158,46733271146501),(160,1053963821725753408),(161,8191327264451972284471),(162,14027399264),(163,119310501748832),(166,14832853088),(169,1144036915261194337),(170,17282012708762353449240757578055598084),(172,1031442525658087526),(173,11678318759),(175,11601985134577428216211373449534982435462579273732),(182,1144036915529629793),(183,1026937271796375576),(184,14831845460),(185,4685909892270431715350),(186,30528955996465790372315142),(190,2069038538899434169059723526389776),(191,17181605972),(193,12953575568),(198,140744401395748),(199,12953460894),(201,572024230804963375),(202,17114325136),(203,17614319690375003425671461013129576452),(204,314468205628861285081289113617),(206,1679492),(210,1053962173263970376),(212,105559827677237),(213,3579091739248066568209),(217,1925252),(219,106114214297624),(221,1044953874295750788),(236,436884902009823263),(238,46733271146515),(239,125357748953229),(242,1794180),(243,1613956),(245,1067461420562292772),(251,34088551882790),(252,34088551882774),(258,18445188629502782599727253331441336326),(262,140750441873568),(263,1081411),(264,117111478493317),(265,7895778485578060464195),(266,30240126844950),(267,140754602410128),(268,95668317429913),(269,1630340),(276,1876161),(277,14295834821),(279,17114636381),(283,486444290798067748),(284,8523522113),(289,130306759295132),(290,179227241021511),(314,123314529237294834260738094),(318,3837377660033761067016),(323,436900846807654432),(326,50583374045204),(327,2576168112700570624422408457125954),(328,990900230655549573),(329,9445187877685871394889),(331,2097357),(359,3837377677628765667349),(363,17114046560),(378,67405547480326508163293320),(389,3579091739247999787025),(391,15906586724),(401,9445804950007443751057),(417,130306960523328),(445,1933505),(472,14499618279578013556770),(498,486445391383535689),(522,1153061708246114494),(539,1648378493627318318),(558,128657491853468),(611,14499438098204019703812),(612,14647012050793696116740),(616,15089733908562725355524),(628,14698586308),(629,3219805),(632,15369609373),(634,10469515325),(643,3219821),(644,3350845),(647,15705284821),(648,1081351),(651,3252551),(656,1153034217501991065),(663,3252585),(666,11275370536),(675,14362378326),(679,14228160596),(688,1081396),(690,12885983296),(693,1081398),(705,1026913084486623269),(773,128657491853364),(787,122060489269405),(806,8634071638575643074644),(814,1152974837229748256),(828,59380540940324),(829,292183169190877664491053064261),(831,56629010030633),(833,130306759196736),(836,486445941139456041),(838,55529364168745),(840,6778486837),(843,15839436957),(847,17181614237),(858,4362510377),(861,128657491853366),(862,130305013612608),(863,1153027618821636249),(873,17181745372),(876,46732801245209),(882,1053967671761666148),(887,1876188),(891,55528894308372),(894,120960709206217),(899,4353868500592994476102),(900,1062977070777573509),(903,129207985578148),(906,125355600289829),(913,15772459228),(920,1053962173263708200),(923,17248010304),(925,87421711753356),(926,4685909893919766388768),(929,486445941138989091),(931,15906078820),(932,51682885672982),(933,15905620020),(934,130307833151588),(939,50583441154115),(947,58830852235305),(949,572024230268117079),(951,1153061708111528111),(955,2097381),(958,7342335617775384059926),(963,4353854988144777797702),(964,807172572689319261029171650632),(966,14967029911),(972,436900846807162889),(977,1053962173935091798),(984,2089180),(986,119988322805680797674160132),(988,2097387),(989,720662262378012805),(991,31435650374687562141933576),(993,140753327726749),(994,17181794533),(996,69823350890518),(999,17181663389),(1004,4362510372),(1006,7969700589106730508421),(1012,14698152093),(1015,130307833151540),(1018,531476438982516743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475663,get4 s2475663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x119416182c90025 0x16429e84eb06d6 0xd404681688027 0xbb417580a1037a) (w 0x76c03f803b0026 0xb9410981e103c6 0xe22009c36b0fea 0x1e400840358696)) (q (w 0x14e421b826f006a 0x5c3df82450a2e 0x463cc84eb098e 0x9bc13a801709a1) (w 0x91421b830b0f7e 0x1dac00885150a6e 0xbc423282cb0592 0x6f40a5874905da))) (q (q (w 0x78400981990f32 0x84c00680390006 0xdac23887f505ca 0xa1a008c031061a) (w 0x74c0c340138162 0x5cc0de8163024e 0x14ac28b8509048a 0xe3401a806d0a52)) (q (w 0x84c01c800303b6 0xfcc23887f505ca 0xdac1868799026e 0x123200bc2cb0586) (w 0xc61f781310e96 0x5240de877d0059 0xc61a28030805b 0x103400b80790716)))) (q (q (q (w 0xb94109828f0826 0x10c40168163092a 0x11c4001803907c2 0xdac1868799026e) (w 0xabc0188388802f 0xb40b180170063 0xc01c83e10862 0xc343cc813708e2)) (q (w 0xec428a401786d6 0x11a4122811d081e 0xb2400b403b85d6 0x125401681630076) (w 0xf8400180390862 0x4dc00883f307de 0x11c4186836b0f32 0x14540188074802f))) (q (q (w 0xbac0de824502c6 0x1194240847f05da 0x4dc3cc80170ed6 0x84c01c800306d6) (w 0xfcc238830d05ca 0x14f404e40178022 0x164013817d09d6 0x441f9801700fe)) (q (w 0xdac18684710fea 0xc0f081e303b6 0x612008c00d0072 0xc3413a8063026e) (w 0x15c28281a6802f 0x9d2013c30d026e 0x7840f1806f00c6 0xe4206826f002e))))) (q (q (q (q (w 0x103c23482c30826 0xc341b587f5092a 0xc0f181e108e2 0xe2403c80b0802f) (w 0x78c0ed80170716 0xdac3fa800d03c2 0x5e0018471061a 0x1e22018c1ab0715)) (q (w 0x14e428b82050562 0xeea01dc53f00c6 0xd4233828b0512 0x9143c382eb0e0e) (w 0xd202bc03107ea 0x1e1c38382590512 0x108a01ac0310f32 0xec408f81850516))) (q (q (w 0xfb401a82e908d2 0x1bc018803b00ae 0x14bc28384eb00c6 0x14e429b853f0a2e) (w 0xb941098027086e 0x5c186836b0fea 0x10c424a802d038a 0xe40f081e303b6)) (q (w 0xdac00183e10022 0x2ca00bc471061a 0x31c18740138026 0x5dc24681cf0e8e) (w 0xd141458027830a 0x14cc2118026805b 0x1bc1f6802d00fa 0x9e1868031068a)))) (q (q (q (w 0xa2414583bb0059 0x9c122851500ea 0x4c09b806f0062 0x1194240847f05d6) (w 0x1fd400b876b08c6 0xc3417284710426 0x78c0ed81d506d6 0x3401c800303c2)) (q (w 0x161c09f81b68027 0x35200bc58d0b12 0x1c52013c6190d7a 0x2a42e085bd0452) (w 0x4c0068011002e 0x9a00bc00303b6 0xe400b85d9027e 0xc0ed80130246))) (q (q (w 0x82c077865c8027 0x16342c384bd035a 0xb4c33d817c802f 0x5a013c0310586) (w 0x76c00680110152 0xc341b5800303aa 0x22c0aa8026805b 0x169434f86130126)) (q (w 0x1ec0d4813f0372 0x176418684710fea 0xe400981e1005a 0x4e1b5800303b6) (w 0x4243f487b90e61 0x170425e859f0a42 0x3400880170026 0x76c0ea836b061a)))))) (q (q (q (q (q (w 0x1ec24340038006 0x1692006c0d30e8e 0x19c245401189ea 0x1a3400880d30027) (w 0xecc00640178b6e 0x3600185b1002e 0x43c0a687b908b9 0x1694033848b0006)) (q (w 0x57a00bc00303b6 0x30c2db8221044a 0x1174049821d0816 0x43c0a6828d05a6) (w 0x169c0018471068a 0x9e16183070a9a 0x9c016c07b0915 0x7dc0a5867f001a))) (q (q (w 0x13d405a400d802e 0x76c3e480a30a9a 0x1afa00bc0030b4a 0xc03d8017022a) (w 0x1684006859f015e 0x5e05b848a801b 0x1614001810102e2 0x534121400d801a)) (q (w 0x19c14b84890916 0x36001800d0b4a 0x9e0d1819b00a5 0x1a7a01ac1eb090d) (w 0x35c058403980f6 0x120439e81930062 0x1ec244403186d2 0x14e0c7820a8077)))) (q (q (q (w 0x8241038105031d 0x63c047405780ce 0x4440d8808080b3 0x1b603d86d280c7) (w 0x5ba005c0e50015 0xe42ec406f8202 0xe425e869e8073 0x13c43e2864c8073)) (q (w 0x12f409d40758da6 0x176201cc0390c26 0x2ec2dd407980f6 0x1fe21387ee80fb) (w 0x11dc0f180970389 0x51405280148103 0x43c07e845c802b 0x236004821a810f))) (q (q (w 0x14e06480c500a5 0xf2047c34f0ddd 0x3d2049c427085a 0x65c16940978066) (w 0x37406d40318062 0x60c08b820c813b 0x28e0a085a48143 0x16dc2c184bd0319)) (q (w 0x4fc36c40b18b42 0x168405880830b0a 0x20e11485b7097a 0x122200ac1470029) (w 0xb3404d85bb014a 0x16aa052c0830b4a 0xf940a6812b002a 0x109c216874708ba))))) (q (q (q (q (w 0x26c2dd81010b0a 0x107404185a5059a 0x42d04015814a 0x16942d185a70a9a) (w 0x1dc0da40018106 0x15340eb85a103ba 0x168c00a81d90b4e 0x600080830b4a)) (q (w 0x600080830021 0x122414b833f0485 0x425880710f62 0x8a409f85b68023) (w 0x16842c280910372 0x167c2d280a90b4a 0x14602885a0802b 0x1d1c04a4083802a))) (q (q (w 0x16dc0e881b50246 0x167c00a85a10106 0x1ec07c40158002 0x342d98159059a) (w 0x540ae80010b76 0x20e2d085b70022 0x3c401982930b55 0x1c41b282eb047e)) (q (w 0xb0c00685bb0962 0x40418471060e 0x1a2421080fa801b 0x10dc25284630902) (w 0x13cc0538767013a 0x53c26480050a72 0x160fb81f90296 0x594279807300b5)))) (q (q (q (w 0x4e40de80a704fa 0x1ac044818480b7 0x1d9c0d0817901b2 0x2040a584c90a06) (w 0x7840f1805b042a 0x4e4048808b000a 0x169c2a686f701e6 0x3400a83ef08e2)) (q (w 0x16ec03785a5097a 0xb3404183b30022 0x62d185a10002 0x1602780470375) (w 0x3638781230369 0x143c00686b50b3d 0x74400085b100da 0x1692006c5a10b4a))) (q (q (w 0x3600685b700a2 0x4603380a100ad 0x143a00ac4090645 0x11e244848b084e) (w 0x3425e80010b62 0x1619580048003 0x38c0e780e70159 0x5541678030801b)) (q (w 0x12c37b80f30116 0xc61d982cd00de 0x862027c7cf0001 0x109c20d4051887a) (w 0x14610c817b00a2 0xb8a02bc1950edd 0x189c004823506be 0x84401b832702a6))))))) (q (q (q (q (q (q (w 0x3fc057807d02de 0xb201bc0510206 0x42402885d90282 0x241a986ee805b) (w 0x85a028c05109e2 0x3fc02880370962 0x106a016c02d020e 0x7342238057090a)) (q (w 0x11dc2eb403780c2 0x72c3dd404b8096 0x5a02bc19500a3 0x1ec3e2401781fa) (w 0x16e2ae81750c32 0x18605e82f30f19 0x16c3068043021a 0x13401c8009002e))) (q (q (w 0x17040e481310fd2 0x30200bc5d9005a 0x1054244404380c2 0x124402b873700b7) (w 0x73c20b848880c3 0x5b4005807b01d6 0x13400485d900c2 0x1832030c02d0fd2)) (q (w 0x4fc11b800d05ea 0x107420b801b017e 0x344076812d0c32 0x3f42458723091a) (w 0x13401c800900c2 0x1042ec802d0fd2 0x42c06f400d802e 0x6e042807c802f)))) (q (q (q (w 0xe602b84b500b5 0x5b402f841706f5 0x1fa402680090072 0x2fa01cc02d001a) (w 0x106074873b0032 0x640c180530195 0x14e01680bf0fba 0x2e40c1804900c5)) (q (w 0x460c780110416 0x14a024c0510305 0x3dc08c80410022 0xb40068039025e) (w 0x31403380588023 0xe40248011019a 0x1a2006c02d001a 0x1cec07e800b006e))) (q (q (w 0xfc00c80d10196 0xb43f4804d0012 0x5bc20287088017 0x1a5c24484b100fa) (w 0x2c02181c9084e 0x2bc3f4804d0012 0x2e00681f5005a 0x2402b84b100b5)) (q (w 0x3601687e9009a 0x26400e800f0601 0x179c0a181c30656 0x1ec2eb800303b6) (w 0x1f4025816f0f8a 0x2400580af001a 0x2e01687e9009a 0x2c1b0829105c5))))) (q (q (q (q (w 0x5bc03e400b805a 0x3f416b80090e46 0xb405787e9009a 0x1222005c00b002e) (w 0xb43f480790d06 0x1ee4004400b8016 0x12f401687e9009a 0x1a443a6400b8016)) (q (w 0x1ec2b2848903a2 0x15840d981e50152 0xc00d400d8016 0x153c17083270a8e) (w 0x3e005856b03ce 0xfbc3a187670061 0x12f409884890e9a 0x83c0d981e500fa))) (q (q (w 0x4604283150a22 0x2bc008841d06f5 0x1584007800d0a6a 0x1ad42b0400f8016) (w 0x3c2b2800d0a6a 0x3e16b800d8016 0x79404380130079 0x1f4006819d0366)) (q (w 0x2005c00b001e 0x3605b848b01fa 0x2007c7c30001 0x744010401186a6) (w 0x179403d807502de 0x4e00686250002 0x4c03e84b102fd 0x5e00f807c8027)))) (q (q (q (w 0x9a00cc4b100f9 0x2c2c4401b8f6a 0x2e00080130202 0x180a00ec23900f9) (w 0x7e03d8777027e 0x6d403b801b0251 0x2a00dc1d103b2 0x8542ac40218fb2)) (q (w 0x7a011c023004a 0x7440ee813d0036 0x18ba00dc0130046 0x4fc00d8757045e) (w 0xc54005801d0042 0x6e006800b8026 0x184a00ec3610001 0x1bc009401f8026))) (q (q (w 0x560d780148027 0x1f2010c4b500f9 0x7bc03e402383da 0x9e0f8807c804b) (w 0x1f2016c4a900f9 0x31c0004031894e 0x77c0678000806f 0x34047800a8003)) (q (w 0xc37e85e68073 0xf61a785d7001a 0xf401b800109d1 0x3a000c039069e) (w 0xde305807f097a 0x5d201cc4bd052d 0xe40048511027e 0x3c3724039801a)))))) (q (q (q (q (q (w 0x12f407c8039061e 0x1e25e8037000e 0x12f400382970349 0x13a003c4bd0f72) (w 0x1e003800f897a 0x13a201bc4bd008d 0x1a01ac34f006a 0xc35d4007806e)) (q (w 0x82a001c00d0f46 0x2ac18080eb01c2 0x1140d6800500d2 0x25c015806502b6) (w 0x86c0f3819d0006 0x1c25e80330366 0x1ee414b80088007 0xe00784bd0006))) (q (q (w 0x1621682b708b1 0xa4017805d02b5 0x122419f8427011a 0x63c03480050916) (w 0xb401880250046 0x742464005802e 0x4c03d8046800f 0x1c00080928013)) (q (w 0x600981f50012 0x2600e80190915 0xea007c0170059 0x13c1874013884e) (w 0x8e2f5807b0912 0x1cdc24583430911 0x34004800a804b 0xcc00b809e8017)))) (q (q (q (w 0x109c02a8679034a 0x12241a28011083a 0x7c00c848b052e 0x67c006800907de) (w 0x260118135004a 0xa5c21380110e61 0x2400c84890916 0x6409f818c8013)) (q (w 0x3ac0138068804b 0x5c00780150062 0x15740ba860d004a 0x240068019027e) (w 0x7c011800b0bb2 0x18341f680348013 0x121c34184e90456 0x1764011813f0032))) (q (q (w 0x260058009003a 0x2e09f80210319 0x122c244801100fd 0x8c0058021001b) (w 0x84002400b8012 0x222002c00b0012 0x4fc011867900f6 0x28c24540098046)) (q (w 0x14000801300f6 0xe00480050006 0x42ec84bd0019 0x10ac000c003000a) (w 0x163bb80008007 0x12000c2290001 0x6c2ec400580f6 0xc0034005800a))))) (q (w 0xc00080048007 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h89 h93 h94 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475663 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2683,(R Z4043 u91 91)⟩,⟨Z386,(R u101 Z1899 101),(R u57 Z3117 57),Z386⟩,⟨Z787,(R (R Z2222 u105 105) u123 123),Z3506,Z787⟩,⟨(R u22 Z1087 22),Z2432,Z3937,(R u22 Z1087 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1726,(R u22 Z2772 22),Z4080⟩,⟨Z509,(R u37 (R u7 Z1974 7) 37),(R (R Z3235 u64 64) u191 191),Z509⟩,⟨(R (R Z833 u25 25) u145 145),(R u60 Z2243 60),Z3666,(R (R Z833 u25 25) u145 145)⟩,⟨(R u22 Z1194 22),Z2485,(R (R Z3962 u14 14) u90 90),(R u22 Z1194 22)⟩⟩,⟨⟨Z181,Z1773,(R u120 Z2839 120),Z4107⟩,⟨(R Z598 u74 74),Z2059,(R u120 Z3310 120),(R Z598 u74 74)⟩,⟨(R u22 Z883 22),(R u101 Z2317 101),Z3854,(R u22 Z883 22)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R Z2589 u113 113) u122 122),Z3984,(R (R (R Z1363 u25 25) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z321 71),Z1858,(R u57 Z2920 57),Z4133⟩,⟨(R u71 Z740 71),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3385,(R u71 Z740 71)⟩,⟨Z982,(R u126 Z2374 126),Z3912,Z982⟩,⟨Z1571,Z2647,(R Z4023 u90 90),Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1655 u94 94),(R u120 Z2692 120),Z4065⟩,⟨Z444,(R u37 Z1910 37),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z444⟩,⟨Z796,Z2227,Z3604,Z796⟩,⟨(R (R u22 Z1101 22) u150 150),(R (R Z2456 u64 64) u176 176),(R Z3942 u90 90),(R (R u22 Z1101 22) u150 150)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1735,(R u126 Z2784 126),Z4087⟩,⟨Z526,(R u101 (R u71 Z2000 71) 101),(R (R Z3259 u123 123) u125 125),Z526⟩,⟨Z868,Z2254,Z3745,Z868⟩,⟨(R u120 Z1215 120),(R u57 Z2493 57),(R Z3967 u14 14),(R u120 Z1215 120)⟩⟩,⟨⟨Z284,Z1813,Z2850,Z4115⟩,⟨Z682,(R u57 Z2076 57),Z3321,Z682⟩,⟨Z917,Z2340,Z3895,Z917⟩,⟨(R (R (R Z1442 u90 90) u91 91) u124 124),Z2604,Z3988,(R (R (R Z1442 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1869,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4140⟩,⟨(R u71 Z749 71),Z2185,Z3412,(R u71 Z749 71)⟩,⟨(R (R Z995 u28 28) u148 148),Z2385,Z3919,(R (R Z995 u28 28) u148 148)⟩,⟨(R u93 Z1582 93),(R u60 Z2655 60),(R Z4027 u90 90),(R u93 Z1582 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u37 (R u1 Z1666 1) 37),(R u37 Z2714 37),Z4069⟩,⟨Z456,(R u101 Z1936 101),Z3211,Z456⟩,⟨Z801,(R u60 Z2233 60),Z3613,Z801⟩,⟨(R u7 Z1148 7),Z2462,Z3947,(R u7 Z1148 7)⟩⟩,⟨⟨Z157,Z1754,Z2806,Z4092⟩,⟨Z548,Z2029,(R u126 (R u120 Z3292 120) 126),Z548⟩,⟨(R u22 Z875 22),Z2264,Z3795,(R u22 Z875 22)⟩,⟨(R u120 Z1228 120),Z2511,(R Z3971 u14 14),(R u120 Z1228 120)⟩⟩,⟨⟨(R u7 Z304 7),Z1822,(R u120 Z2896 120),Z4119⟩,⟨(R (R Z704 u74 74) u94 94),Z2135,Z3327,(R (R Z704 u74 74) u94 94)⟩,⟨Z926,Z2362,Z3899,Z926⟩,⟨(R u22 Z1511 22),(R Z2616 u179 179),Z3992,(R u22 Z1511 22)⟩⟩,⟨⟨(R u7 Z339 7),(R u37 Z1879 37),(R u60 (R u57 Z3003 57) 60),Z4152⟩,⟨Z765,(R Z2195 u171 171),Z3425,Z765⟩,⟨Z1019,Z2394,Z3923,Z1019⟩,⟨(R u93 Z1594 93),Z2663,(R Z4035 u91 91),(R u93 Z1594 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2742 101),Z4073⟩,⟨Z493,(R u101 Z1941 101),Z3231,Z493⟩,⟨Z809,(R u60 Z2237 60),Z3651,Z809⟩,⟨(R u22 Z1183 22),Z2467,Z3953,(R u22 Z1183 22)⟩⟩,⟨⟨Z162,Z1760,(R u120 Z2833 120),Z4102⟩,⟨Z580,(R u120 Z2054 120),(R u120 Z3299 120),Z580⟩,⟨Z879,(R Z2274 u124 124),Z3821,Z879⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),(R Z3975 u14 14),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z316 7),(R Z1840 u164 164),(R u120 Z2909 120),Z4123⟩,⟨(R u7 Z722 7),(R (R Z2142 u58 58) u170 170),Z3353,(R u7 Z722 7)⟩,⟨Z950,(R u126 Z2369 126),(R Z3905 u91 91),Z950⟩,⟨Z1559,(R (R Z2642 u113 113) u123 123),(R Z4019 u90 90),Z1559⟩⟩,⟨⟨(R u7 Z343 7),(R u101 Z1890 101),(R u57 Z3013 57),(R u7 Z343 7)⟩,⟨Z778,(R Z2218 u105 105),Z3469,Z778⟩,⟨(R (R Z1049 u5 5) u29 29),Z2418,Z3927,(R (R Z1049 u5 5) u29 29)⟩,⟨Z1609,Z2676,(R Z4039 u91 91),Z1609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2685 120),(R Z4044 u91 91)⟩,⟨(R u1 Z389 1),(R u101 (R Z1904 u69 69) 101),(R (R Z3129 u29 29) u62 62),(R u1 Z389 1)⟩,⟨Z791,Z2223,Z3521,Z791⟩,⟨(R u22 Z1091 22),Z2433,Z3938,(R u22 Z1091 22)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1728,(R (R Z2774 u56 56) u62 62),Z4083⟩,⟨Z512,(R u101 (R u71 Z1988 71) 101),(R (R Z3236 u64 64) u191 191),Z512⟩,⟨Z864,Z2250,Z3670,Z864⟩,⟨(R u22 Z1196 22),Z2486,(R (R Z3963 u14 14) u91 91),(R u22 Z1196 22)⟩⟩,⟨⟨Z182,Z1787,(R u120 Z2841 120),Z4108⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u57 Z2067 57),Z3317,(R (R (R Z623 u5 5) u14 14) u29 29)⟩,⟨Z884,(R (R Z2325 u105 105) u125 125),Z3866,Z884⟩,⟨(R (R (R Z1364 u25 25) u28 28) u155 155),(R (R Z2591 u113 113) u122 122),Z3985,(R (R (R Z1364 u25 25) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z327 71),Z1866,(R u57 Z2923 57),Z4134⟩,⟨(R u71 Z742 71),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3386,(R u71 Z742 71)⟩,⟨(R (R Z991 u28 28) u148 148),(R u126 Z2375 126),Z3913,(R (R Z991 u28 28) u148 148)⟩,⟨Z1572,(R u60 Z2649 60),(R Z4024 u90 90),Z1572⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R Z1656 u94 94),Z2700,Z4066⟩,⟨Z450,(R u37 Z1913 37),(R u126 (R (R (R Z3207 u94 94) u122 122) u125 125) 126),Z450⟩,⟨Z797,Z2228,Z3608,Z797⟩,⟨(R u7 Z1135 7),(R (R Z2458 u64 64) u176 176),(R Z3943 u91 91),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1750,(R u126 (R u120 Z2790 120) 126),Z4088⟩,⟨(R (R Z540 u73 73) u91 91),Z2011,(R (R Z3260 u123 123) u125 125),(R (R Z540 u73 73) u91 91)⟩,⟨(R u22 Z869 22),Z2258,Z3749,(R u22 Z869 22)⟩,⟨(R u120 Z1217 120),(R u57 Z2497 57),(R Z3968 u14 14),(R u120 Z1217 120)⟩⟩,⟨⟨Z288,Z1814,(R u120 Z2887 120),Z4116⟩,⟨(R (R Z699 u74 74) u94 94),(R u57 Z2080 57),Z3322,(R (R Z699 u74 74) u94 94)⟩,⟨Z919,(R (R Z2354 u14 14) u62 62),Z3896,Z919⟩,⟨(R u93 (R u89 Z1485 89) 93),Z2606,Z3989,(R u93 (R u89 Z1485 89) 93)⟩⟩,⟨⟨(R u7 Z335 7),Z1870,(R u60 (R u57 Z3000 57) 60),Z4141⟩,⟨(R u71 Z751 71),(R Z2191 u171 171),Z3413,(R u71 Z751 71)⟩,⟨(R (R Z996 u28 28) u148 148),Z2388,Z3920,(R (R Z996 u28 28) u148 148)⟩,⟨(R u93 Z1583 93),(R u60 Z2656 60),(R Z4028 u90 90),(R u93 Z1583 93)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1672 1) 37),(R u37 Z2716 37),Z4070⟩,⟨Z460,(R u101 Z1937 101),Z3225,Z460⟩,⟨Z802,Z2234,Z3635,Z802⟩,⟨(R u7 Z1149 7),Z2463,Z3949,(R u7 Z1149 7)⟩⟩,⟨⟨Z158,Z1755,Z2817,Z4093⟩,⟨(R (R Z569 u28 28) u140 140),(R Z2034 u56 56),(R u126 Z3293 126),(R (R Z569 u28 28) u140 140)⟩,⟨(R u22 Z876 22),Z2267,Z3810,(R u22 Z876 22)⟩,⟨Z1305,Z2541,(R Z3972 u14 14),Z1305⟩⟩,⟨⟨(R u7 Z306 7),Z1825,(R u120 Z2906 120),Z4120⟩,⟨(R u7 Z710 7),(R (R Z2138 u58 58) u170 170),Z3328,(R u7 Z710 7)⟩,⟨Z932,(R u126 Z2365 126),Z3900,Z932⟩,⟨(R (R (R Z1523 u14 14) u29 29) u62 62),(R Z2618 u179 179),Z3993,(R (R (R Z1523 u14 14) u29 29) u62 62)⟩⟩,⟨⟨(R u7 Z340 7),(R u37 Z1880 37),(R u57 Z3010 57),Z4157⟩,⟨Z768,Z2203,Z3427,Z768⟩,⟨Z1020,Z2409,Z3924,Z1020⟩,⟨(R u93 Z1595 93),(R u60 Z2667 60),(R Z4036 u91 91),(R u93 Z1595 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1698 65) 101),(R (R Z2748 u113 113) u125 125),Z4074⟩,⟨Z496,(R u37 (R u7 Z1962 7) 37),(R (R Z3232 u64 64) u191 191),Z496⟩,⟨(R u1 Z814 1),(R u60 Z2239 60),Z3661,(R u1 Z814 1)⟩,⟨(R u22 Z1184 22),Z2469,Z3954,(R u22 Z1184 22)⟩⟩,⟨⟨Z163,Z1761,(R u120 Z2834 120),Z4103⟩,⟨Z592,Z2055,(R u126 (R u120 Z3304 120) 126),Z592⟩,⟨Z880,(R Z2275 u124 124),Z3823,Z880⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),(R Z3979 u14 14),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1843 u164 164),(R u120 Z2910 120),Z4130⟩,⟨(R u7 Z723 7),(R (R Z2143 u58 58) u170 170),Z3359,(R u7 Z723 7)⟩,⟨(R (R Z964 u81 81) u91 91),(R u126 Z2371 126),(R Z3906 u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨Z1560,(R Z2643 u113 113),(R Z4020 u90 90),Z1560⟩⟩,⟨⟨(R u7 Z344 7),(R u101 Z1895 101),(R u57 Z3014 57),(R u7 Z344 7)⟩,⟨(R Z779 u14 14),(R (R Z2219 u105 105) u123 123),Z3500,(R Z779 u14 14)⟩,⟨(R u93 Z1064 93),Z2420,Z3928,(R u93 Z1064 93)⟩,⟨Z1620,Z2677,(R Z4040 u91 91),Z1620⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1651,(R u120 Z2686 120),(R Z4045 u91 91)⟩,⟨(R (R Z410 u25 25) u137 137),(R u37 Z1906 37),(R u126 Z3198 126),(R (R Z410 u25 25) u137 137)⟩,⟨Z794,Z2224,Z3545,Z794⟩,⟨(R (R u22 Z1099 22) u150 150),Z2435,(R Z3939 u14 14),(R (R u22 Z1099 22) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1729,(R u120 Z2780 120),Z4085⟩,⟨Z514,(R u101 (R u71 Z1997 71) 101),(R Z3237 u191 191),Z514⟩,⟨(R u22 Z865 22),Z2251,Z3689,(R u22 Z865 22)⟩,⟨Z1199,Z2487,(R Z3965 u14 14),Z1199⟩⟩,⟨⟨Z186,Z1788,Z2843,Z4109⟩,⟨(R u93 Z628 93),(R u57 Z2070 57),Z3318,(R u93 Z628 93)⟩,⟨Z906,Z2329,Z3868,Z906⟩,⟨(R (R (R Z1365 u25 25) u28 28) u155 155),(R (R Z2592 u113 113) u122 122),Z3986,(R (R (R Z1365 u25 25) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z328 71),Z1867,(R u57 Z2924 57),Z4135⟩,⟨(R u71 Z746 71),Z2170,Z3388,(R u71 Z746 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2382,Z3914,(R (R Z992 u28 28) u148 148)⟩,⟨(R Z1577 u29 29),Z2650,(R Z4025 u90 90),(R Z1577 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1658 u94 94),(R u37 Z2703 37),Z4067⟩,⟨Z454,(R u101 Z1932 101),(R u126 (R (R (R Z3209 u94 94) u122 122) u125 125) 126),Z454⟩,⟨Z798,(R u60 Z2229 60),Z3609,Z798⟩,⟨(R u7 Z1137 7),(R (R Z2460 u64 64) u176 176),Z3945,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1752,(R u126 (R u120 Z2793 120) 126),Z4090⟩,⟨(R (R Z545 u73 73) u91 91),Z2022,(R Z3261 u125 125),(R (R Z545 u73 73) u91 91)⟩,⟨(R u22 Z871 22),Z2260,Z3756,(R u22 Z871 22)⟩,⟨(R u120 Z1226 120),(R u57 Z2499 57),(R Z3969 u14 14),(R u120 Z1226 120)⟩⟩,⟨⟨Z291,Z1818,(R u120 Z2888 120),Z4117⟩,⟨(R (R Z701 u74 74) u94 94),Z2117,Z3323,(R (R Z701 u74 74) u94 94)⟩,⟨Z921,(R u126 Z2358 126),(R Z3897 u14 14),Z921⟩,⟨(R u93 (R u89 Z1490 89) 93),Z2613,Z3990,(R u93 (R u89 Z1490 89) 93)⟩⟩,⟨⟨(R u7 Z336 7),(R u37 Z1873 37),(R u60 (R u57 Z3001 57) 60),Z4142⟩,⟨Z754,(R Z2193 u171 171),Z3417,Z754⟩,⟨Z1007,Z2389,Z3921,Z1007⟩,⟨Z1588,(R u60 Z2661 60),(R Z4029 u90 90),Z1588⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z4071⟩,⟨(R Z461 u14 14),(R u101 Z1938 101),Z3226,(R Z461 u14 14)⟩,⟨Z803,(R u60 Z2235 60),Z3644,Z803⟩,⟨(R u71 Z1174 71),Z2464,Z3950,(R u71 Z1174 71)⟩⟩,⟨⟨Z160,Z1756,Z2824,Z4094⟩,⟨(R (R Z570 u28 28) u140 140),(R u120 Z2051 120),(R u126 Z3294 126),(R (R Z570 u28 28) u140 140)⟩,⟨(R u22 Z877 22),(R Z2270 u124 124),Z3811,(R u22 Z877 22)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R Z2562 u58 58) u178 178),(R Z3973 u14 14),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z314 7),Z1830,(R u120 Z2907 120),Z4121⟩,⟨(R u7 Z713 7),(R (R Z2140 u58 58) u170 170),Z3351,(R u7 Z713 7)⟩,⟨Z935,(R u126 Z2367 126),(R Z3903 u90 90),Z935⟩,⟨Z1553,(R Z2620 u179 179),Z3994,Z1553⟩⟩,⟨⟨(R u7 Z341 7),(R u37 Z1885 37),(R u57 Z3011 57),Z4161⟩,⟨Z776,Z2214,Z3430,Z776⟩,⟨Z1021,Z2411,Z3925,Z1021⟩,⟨Z1606,(R Z2670 u56 56),(R Z4037 u91 91),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1712,Z2753,Z4078⟩,⟨Z503,(R u37 (R u7 Z1971 7) 37),(R (R Z3233 u64 64) u191 191),Z503⟩,⟨(R u1 Z821 1),(R u60 Z2240 60),Z3663,(R u1 Z821 1)⟩,⟨Z1187,Z2482,Z3959,Z1187⟩⟩,⟨⟨Z164,Z1763,(R u120 Z2836 120),Z4104⟩,⟨(R Z593 u74 74),(R u120 Z2056 120),(R u126 (R u120 Z3305 120) 126),(R Z593 u74 74)⟩,⟨(R u22 Z881 22),Z2276,Z3824,(R u22 Z881 22)⟩,⟨Z1358,(R (R Z2567 u58 58) u178 178),(R Z3981 u90 90),Z1358⟩⟩,⟨⟨(R u71 Z319 71),(R Z1844 u164 164),(R u120 Z2911 120),Z4131⟩,⟨(R u7 Z725 7),(R (R Z2164 u105 105) u122 122),Z3382,(R u7 Z725 7)⟩,⟨Z970,(R u126 Z2372 126),Z3909,Z970⟩,⟨Z1562,(R (R Z2644 u113 113) u123 123),(R Z4021 u90 90),Z1562⟩⟩,⟨⟨(R u71 Z362 71),(R u101 Z1896 101),(R u57 Z3015 57),(R u71 Z362 71)⟩,⟨(R Z780 u14 14),(R (R Z2220 u105 105) u123 123),Z3501,(R Z780 u14 14)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2427,Z3929,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2679 120),(R Z4041 u91 91),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1654 u94 94),Z2689,(R Z4049 u91 91)⟩,⟨Z443,(R u37 Z1907 37),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z443⟩,⟨Z795,(R u60 Z2226 60),Z3599,Z795⟩,⟨(R (R u22 Z1100 22) u150 150),Z2439,Z3940,(R (R u22 Z1100 22) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1732,(R u126 (R u120 Z2781 120) 126),Z4086⟩,⟨Z515,(R u101 (R u71 Z1999 71) 101),(R (R Z3258 u123 123) u125 125),Z515⟩,⟨Z866,Z2253,Z3743,Z866⟩,⟨(R Z1207 u56 56),(R u57 Z2490 57),(R Z3966 u14 14),(R Z1207 u56 56)⟩⟩,⟨⟨Z187,Z1799,Z2847,Z4114⟩,⟨(R u93 Z635 93),(R u57 Z2074 57),Z3319,(R u93 Z635 93)⟩,⟨(R (R (R Z911 u81 81) u86 86) u90 90),Z2330,Z3870,(R (R (R Z911 u81 81) u86 86) u90 90)⟩,⟨Z1437,Z2594,Z3987,Z1437⟩⟩,⟨⟨(R u71 Z330 71),Z1868,(R u57 Z2926 57),Z4139⟩,⟨(R u71 Z748 71),Z2181,Z3390,(R u71 Z748 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2383,Z3916,(R (R Z994 u28 28) u148 148)⟩,⟨(R u93 Z1581 93),Z2651,(R Z4026 u90 90),(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1659,(R u37 Z2712 37),Z4068⟩,⟨Z455,(R u101 Z1934 101),(R u126 (R (R Z3210 u94 94) u122 122) 126),Z455⟩,⟨Z800,Z2230,Z3610,Z800⟩,⟨(R u7 Z1146 7),(R (R Z2461 u64 64) u176 176),Z3946,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1753,(R u126 Z2796 126),Z4091⟩,⟨Z546,Z2026,(R (R Z3263 u123 123) u125 125),Z546⟩,⟨Z873,Z2262,Z3767,Z873⟩,⟨(R u120 Z1227 120),(R u57 Z2503 57),(R Z3970 u14 14),(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1819,(R u120 Z2893 120),Z4118⟩,⟨(R (R Z703 u74 74) u94 94),Z2126,Z3324,(R (R Z703 u74 74) u94 94)⟩,⟨Z922,(R u126 Z2361 126),(R Z3898 u14 14),Z922⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2615 u179 179),Z3991,(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R u37 Z1876 37),(R u60 (R u57 Z3002 57) 60),Z4148⟩,⟨Z758,(R Z2194 u171 171),Z3424,Z758⟩,⟨Z1018,Z2392,Z3922,Z1018⟩,⟨Z1589,(R u60 Z2662 60),(R Z4033 u90 90),Z1589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1678 1) 37),(R u101 Z2736 101),Z4072⟩,⟨(R Z462 u14 14),(R u101 Z1939 101),Z3227,(R Z462 u14 14)⟩,⟨Z804,Z2236,Z3645,Z804⟩,⟨Z1182,Z2465,Z3951,Z1182⟩⟩,⟨⟨Z161,Z1758,(R Z2829 u56 56),Z4101⟩,⟨(R (R Z571 u28 28) u140 140),(R u120 Z2053 120),(R u120 Z3298 120),(R (R Z571 u28 28) u140 140)⟩,⟨Z878,(R Z2272 u124 124),Z3820,Z878⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R Z3974 u14 14),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u7 Z315 7),(R Z1839 u164 164),(R u120 Z2908 120),Z4122⟩,⟨(R u7 Z714 7),(R (R Z2141 u58 58) u170 170),Z3352,(R u7 Z714 7)⟩,⟨Z940,Z2368,(R Z3904 u90 90),Z940⟩,⟨Z1558,(R (R Z2641 u113 113) u123 123),(R (R Z4017 u90 90) u91 91),Z1558⟩⟩,⟨⟨(R u7 Z342 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z3012 57),(R u7 Z342 7)⟩,⟨Z777,(R (R Z2217 u105 105) u123 123),Z3443,Z777⟩,⟨Z1023,Z2414,Z3926,Z1023⟩,⟨Z1608,(R u120 Z2674 120),(R Z4038 u91 91),Z1608⟩⟩⟩,⟨⟨⟨Z88,Z1723,(R u22 Z2760 22),Z4079⟩,⟨Z505,(R u37 (R u7 Z1973 7) 37),(R (R Z3234 u64 64) u191 191),Z505⟩,⟨(R u1 Z830 1),(R u60 Z2242 60),Z3665,(R u1 Z830 1)⟩,⟨(R u22 Z1193 22),Z2484,(R Z3960 u14 14),(R u22 Z1193 22)⟩⟩,⟨⟨Z178,Z1765,(R u120 Z2837 120),Z4105⟩,⟨(R Z594 u74 74),(R u120 Z2057 120),(R u126 Z3306 126),(R Z594 u74 74)⟩,⟨(R u22 Z882 22),(R u101 Z2304 101),Z3825,(R u22 Z882 22)⟩,⟨(R (R (R Z1362 u25 25) u28 28) u155 155),(R (R Z2588 u113 113) u122 122),(R Z3982 u91 91),(R (R (R Z1362 u25 25) u28 28) u155 155)⟩⟩,⟨⟨(R u71 Z320 71),Z1845,(R u57 Z2919 57),Z4132⟩,⟨(R u71 Z736 71),(R (R (R Z2166 u74 74) u105 105) u122 122),Z3384,(R u71 Z736 71)⟩,⟨Z971,Z2373,Z3910,Z971⟩,⟨Z1563,(R (R Z2646 u113 113) u123 123),(R Z4022 u90 90),Z1563⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z1898 101),(R u57 Z3116 57),(R u71 Z370 71)⟩,⟨Z785,(R Z2221 u123 123),Z3505,Z785⟩,⟨(R u22 Z1078 22),Z2430,Z3930,(R u22 Z1078 22)⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2680 120),(R Z4042 u91 91),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
