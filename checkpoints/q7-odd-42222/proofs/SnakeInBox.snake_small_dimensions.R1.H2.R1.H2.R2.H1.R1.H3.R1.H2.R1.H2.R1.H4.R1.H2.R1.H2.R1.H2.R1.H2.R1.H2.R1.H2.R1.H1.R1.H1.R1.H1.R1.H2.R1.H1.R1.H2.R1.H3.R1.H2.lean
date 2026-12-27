import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 1581121) (lf 7315742765)) (node (node (lf 110512261177481) (lf 94568469331996) (lf 110512261177481) (lf 110512261177481)) (lf 3154452519) (lf 647245) (lf 208915598884972)) (node (node (lf 1946329107) (lf 13893058618) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 1540282755446358086) (lf 3178789)) (node (node (lf 102814874558611) (lf 15033401440) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 7181492323) (lf 3342667))) (node (node (node (lf 1089541) (lf 11275395112) (lf 1089541) (lf 1089541)) (lf 11476967587) (lf 1597507) (lf 15906668748)) (node (node (lf 647199) (lf 98967321215016) (lf 647199) (lf 647199)) (lf 10920688686960707141640) (lf 5167947789) (lf 3350935)) (node (node (lf 99516339658901) (lf 126456722931776) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 136904298930377) (lf 3391789)) (node (lf 87971467575436) (lf 170428463366166) (lf 130307497681093) (lf 3178845))) (node (node (node (lf 13221601413) (lf 1695879) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 125907840344261) (lf 1657385143260282928)) (node (node (lf 3288473609) (lf 102266124582956) (lf 3288473609) (lf 3288473609)) (lf 32438747504683) (lf 1695943) (lf 3211535)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 4362477609) (lf 1024091) (lf 3522871)) (node (lf 12819112095) (lf 1531963) (lf 131407277777095) (lf 3506533))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 99517413531813) (lf 40136939708425) (lf 3080313)) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (lf 11068532859376786292748) (lf 712787) (lf 3408153)) (node (node (lf 119307817394325) (lf 15435874383) (lf 119307817394325) (lf 119307817394325)) (lf 3557187619) (lf 12913153249393756454942) (lf 3227973)) (node (lf 35736342700049) (lf 35738356244527) (lf 1117020816129425608) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3375485) (lf 548899) (lf 548899)) (lf 123708011454617) (lf 175926223028256) (lf 8389501029)) (node (node (lf 24740957888517) (lf 10469531676) (lf 24740957888517) (lf 24740957888517)) (lf 88859811084653856798556166) (lf 876623) (lf 17114710206)) (node (node (lf 1946361877) (lf 126456320278586) (lf 1946361877) (lf 1946361877)) (lf 7449468971) (lf 12617996332616565440534) (lf 3309863)) (node (node (lf 981886983952621714) (lf 15301836900) (lf 981886983952621714) (lf 981886983952621714)) (lf 101167217918116) (lf 15369789603) (lf 3342673))) (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 15235113123) (lf 811075) (lf 7449960495)) (node (node (lf 1302673) (lf 13087604776) (lf 1302673) (lf 1302673)) (lf 1333091880732491784) (lf 15906513101) (lf 3482023)) (node (node (lf 810731505810817156) (lf 13422362691) (lf 810731505810817156) (lf 810731505810817156)) (lf 26941189365801) (lf 1117015867454570696) (lf 3178801)) (node (lf 2214846491) (lf 101716973658265) (lf 8707908163813707907236) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528894341157) (lf 1026930679425286276) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 109962706092076) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831861283) (lf 6510223437) (lf 3326223)) (node (node (lf 963857191810515078) (lf 2080963) (lf 963857191810515078) (lf 963857191810515078)) (lf 97318524526761) (lf 1024097) (lf 3522875)) (node (lf 855771900802187414) (lf 11585104751532957843482) (lf 1071984270166769830) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 125906229469349) (lf 12101424440460528091144) (lf 136904835801273)) (node (node (lf 10134659219) (lf 117659824472116) (lf 10134659219) (lf 10134659219)) (lf 130304007577771) (lf 5839151123) (lf 3522841)) (node (node (lf 7969714099905612644488) (lf 1695868) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417811) (lf 6510338081) (lf 3342663)) (node (lf 87046200935750735069642768) (lf 4228341807) (lf 7449976939) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 106115691389089) (lf 8389500973)) (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (lf 783718705347707014) (lf 1794243) (lf 3195139)) (node (node (lf 29139004465157) (lf 12885450816) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 118761685827734) (lf 3457321)) (node (node (lf 2214830093) (lf 16644014200) (lf 2214830093) (lf 2214830093)) (lf 101167217803412) (lf 59930162520133) (lf 3473749))) (node (node (node (lf 4630683653) (lf 12886007872) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 1859779) (lf 139654017630414)) (node (node (lf 1433759) (lf 117659019165736) (lf 1433759) (lf 1433759)) (lf 128105521225897) (lf 15906480269) (lf 3178761)) (node (node (lf 2080579607) (lf 14362001475) (lf 2080579607) (lf 2080579607)) (lf 4362477615) (lf 778331) (lf 3473717)) (node (lf 2080595991) (lf 136902151184553) (lf 1892455) (lf 3490145))) (node (node (node (lf 319495) (lf 16643981319) (lf 319495) (lf 319495)) (lf 88255274378863047984037892) (lf 98530627489893313900199942) (lf 679987)) (node (node (lf 10805715081) (lf 125355869110316) (lf 10805715081) (lf 10805715081)) (lf 102816082665643) (lf 6510223377) (lf 3424531)) (node (node (lf 18143619768329) (lf 125357748158536) (lf 18143619768329) (lf 18143619768329)) (lf 97318390276241) (lf 1024077) (lf 3375425)) (node (lf 35736342749209) (lf 105015911211163) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 79791760605864921497911300) (lf 13892780056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692565637) (lf 119311039013061) (lf 136904768684216)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 792728653582860428) (lf 981902380672499858) (lf 3326235)) (node (node (lf 7969822190145161560200) (lf 125358687682646) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148170915) (lf 15101264080) (lf 3457353)) (node (lf 123705863954589) (lf 106115691405471) (lf 7449960547) (lf 3506547)))) (node (node (node (node (lf 1335443) (lf 10201653272) (lf 1335443) (lf 1335443)) (lf 2886000675) (lf 106115624272032) (lf 59930162339885)) (node (node (lf 253969) (lf 136349911810076) (lf 253969) (lf 253969)) (lf 26940786663461) (lf 663629) (lf 3260675)) (node (node (lf 86321931657363) (lf 13893107776) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 123709622509721) (lf 3244331)) (node (lf 88521223348365) (lf 1396149972701069334) (lf 1603340847750594596) (lf 3408215))) (node (node (node (lf 11074084997) (lf 13422362631) (lf 11074084997) (lf 11074084997)) (lf 55528894275619) (lf 4899512325) (lf 7449976881)) (node (node (lf 1140957193) (lf 136350717116456) (lf 1140957193) (lf 1140957193)) (lf 8560118005452542083208) (lf 647239) (lf 3178765)) (node (node (lf 5838659603) (lf 15301640259) (lf 5838659603) (lf 5838659603)) (lf 35737416605713) (lf 14698569883) (lf 3408183)) (node (lf 6375596055) (lf 1116998273120764072) (lf 1612349146651181126) (lf 3375461))) (node (node (node (lf 1368199) (lf 2080775) (lf 1368199) (lf 1368199)) (lf 125905424130211) (lf 7896134315035445444742) (lf 1728691)) (node (node (lf 14027071633) (lf 17047060524) (lf 14027071633) (lf 14027071633)) (lf 1417261) (lf 123709085524113) (lf 3227927)) (node (node (lf 1261025489527685128) (lf 14362001487) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 864788446912512144) (lf 12839492374438240419868) (lf 3506497)) (node (lf 35736342732825) (lf 102816283967642) (lf 136904835899593) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 136349643374616) (lf 110511187370117) (lf 110511187370117)) (lf 1368103) (lf 8560226109437932765320) (lf 8389615675)) (node (node (lf 15944596496403) (lf 12482797626) (lf 15944596496403) (lf 15944596496403)) (lf 1062946280693858444) (lf 565269) (lf 3277089)) (node (node (lf 10404368998033204142098) (lf 17047404630) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1482805) (lf 1859683) (lf 3195211)) (node (lf 88521223381137) (lf 140200551866543) (lf 109412288176133265261609002) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (lf 123708011454621) (lf 35738356162593) (lf 68726792478821)) (node (node (lf 110512261243017) (lf 98966515908636) (lf 110512261243017) (lf 110512261243017)) (lf 56628003282983) (lf 745549) (lf 2089198)) (node (node (lf 3556941843) (lf 117660227125306) (lf 3556941843) (lf 3556941843)) (lf 7449485359) (lf 1540282755446358038) (lf 3195173)) (node (node (lf 120407060603027) (lf 17047486560) (lf 120407060603027) (lf 120407060603027)) (lf 169328347742228) (lf 6913024035) (lf 3178833))) (node (node (node (lf 872488965) (lf 11543085063) (lf 872488965) (lf 872488965)) (lf 12013838499) (lf 565315) (lf 15906472108)) (node (node (lf 647215) (lf 102265856147496) (lf 647215) (lf 647215)) (lf 1333091880732508196) (lf 893005) (lf 3391749)) (node (node (lf 99516071190661) (lf 136352327729216) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 123709622395033) (lf 3440941)) (node (lf 86321998758028) (lf 106115288703145) (lf 130307766132933) (lf 3277149))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 55528894308389) (lf 125907571875973) (lf 202317522141232)) (node (node (lf 5435957257) (lf 105564659515436) (lf 5435957257) (lf 5435957257)) (lf 32438613270563) (lf 1958095) (lf 3244303)) (node (node (lf 118208171548823) (lf 1015875) (lf 118208171548823) (lf 118208171548823)) (lf 3288670225) (lf 745501) (lf 3359035)) (node (lf 10671579287) (lf 11584834533905444192282) (lf 1071984270166999238) (lf 3539301))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552453) (lf 44535120453641) (lf 3080313)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 11068532859376786243596) (lf 745555) (lf 3424537)) (node (node (lf 101715094446217) (lf 16643981391) (lf 101715094446217) (lf 101715094446217)) (lf 3557187603) (lf 12913148743045081579550) (lf 3211591)) (node (lf 53328528744465) (lf 35738356244511) (lf 1049465172316979368) (lf 3482023)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454609) (lf 1441187619047604256) (lf 7315693645)) (node (node (lf 42334217805837) (lf 13087506460) (lf 42334217805837) (lf 42334217805837)) (lf 127004935774371) (lf 876635) (lf 17114710206)) (node (node (lf 29138736029701) (lf 136351925076026) (lf 29138736029701) (lf 29138736029701)) (lf 4228243495) (lf 118761685926086) (lf 3375401)) (node (node (lf 1286173) (lf 17047519332) (lf 1286173) (lf 1286173)) (lf 101167217918100) (lf 15504007331) (lf 3375445))) (node (node (node (lf 2483134469) (lf 12482723847) (lf 2483134469) (lf 2483134469)) (lf 8338730055520019054755) (lf 1614019) (lf 7449927727)) (node (node (lf 1433745) (lf 109962437656616) (lf 1433745) (lf 1433745)) (lf 101716168335525) (lf 14027432077) (lf 3514795)) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 1008925627905540248) (lf 3375413)) (node (lf 2214846487) (lf 136901614280873) (lf 1044961022799544484) (lf 3277151))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (lf 55528357404677) (lf 1026932878448541828) (lf 1007667)) (node (node (lf 10805715085) (lf 11543371820) (lf 10805715085) (lf 10805715085)) (lf 10994736874783114616866) (lf 6510223433) (lf 3490065)) (node (node (lf 1253401) (lf 13422420040) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 794653) (lf 3211583)) (node (lf 1318945) (lf 11585104749883086422042) (lf 1071983720075411622) (lf 3539303))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 125905424130181) (lf 1477220814650114056) (lf 16712007896)) (node (node (lf 10403094675) (lf 123157382692916) (lf 10403094675) (lf 10403094675)) (lf 130303739125901) (lf 14698602707) (lf 3195163)) (node (node (lf 7969822190145161576596) (lf 2080847) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840803) (lf 53332689952801) (lf 3375433)) (node (lf 87046201075363972919820304) (lf 4228341791) (lf 7315742819) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 106115288670369) (lf 7315497005)) (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487942) (lf 119860593524930) (lf 3219847)) (node (node (lf 1946329093) (lf 13087801408) (lf 1946329093) (lf 1946329093)) (lf 11879702695) (lf 118211594469526) (lf 3506473)) (node (node (lf 88521223397525) (lf 17047683192) (lf 88521223397525) (lf 88521223397525)) (lf 4228276263) (lf 55531981545509) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1597447) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 1613893) (lf 131407076245678)) (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (lf 6789194545579406164104) (lf 1062963875027648652) (lf 3211529)) (node (node (lf 47830836387863) (lf 14362894422) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 745499) (lf 3506485)) (node (lf 4228112411) (lf 136902151184537) (lf 61029808365607) (lf 3514795))) (node (node (node (lf 581639) (lf 16644104312) (lf 581639) (lf 581639)) (lf 88255274414894044026257412) (lf 98531217785703672605851654) (lf 1666398938913718322)) (node (node (lf 11879456905) (lf 126455380754476) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 101553310987325458780586000) (lf 3490067)) (node (node (lf 18143619751945) (lf 136352864600136) (lf 18143619751945) (lf 18143619751945)) (lf 106114751766673) (lf 630813) (lf 3408193)) (node (lf 53328528793625) (lf 104466155454634) (lf 136904835915977) (lf 3211631))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 128107668906181) (lf 136904768684216)) (node (node (lf 14161240211) (lf 12080611380) (lf 14161240211) (lf 14161240211)) (lf 1062946280693907620) (lf 680005) (lf 3178785)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 15101264032) (lf 3490121)) (node (lf 106113677910169) (lf 140200686117051) (lf 8255299691) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 10469212167) (lf 1597587) (lf 1597587)) (lf 6644129827) (lf 106115624206496) (lf 68726792233005)) (node (node (lf 385041) (lf 10469998620) (lf 385041) (lf 385041)) (lf 22542605918217) (lf 7315529805) (lf 3285391)) (node (node (lf 99516071190675) (lf 117660629778496) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 136903762043081) (lf 3260715)) (node (lf 720662262378037388) (lf 170428463464486) (lf 1603336999258325028) (lf 3473751))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 6778626117) (lf 202317522370640)) (node (node (lf 2214731789) (lf 11275305000) (lf 2214731789) (lf 2214731789)) (lf 8560118009301034123400) (lf 778319) (lf 3195149)) (node (node (lf 5838725143) (lf 15302418532) (lf 5838725143) (lf 5838725143)) (lf 4362477613) (lf 14698561690) (lf 3424567)) (node (lf 6375858207) (lf 1116998273120764056) (lf 1612349146651181094) (lf 3391845))) (node (node (node (lf 1630343) (lf 2080903) (lf 1630343) (lf 1630343)) (lf 99517413499043) (lf 8486430125394151096454) (lf 15168323762)) (node (node (lf 14027202705) (lf 102266661453876) (lf 14027202705) (lf 14027202705)) (lf 59926672416811) (lf 941365585509941392) (lf 3277079)) (node (node (lf 1261025489527668744) (lf 15033172047) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1466419) (lf 53332690034775) (lf 3522881)) (node (lf 53328528777241) (lf 855786745484361882) (lf 136904835899561) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 10201563160) (lf 110512261111941) (lf 110512261111941)) (lf 25841275035683) (lf 8560262138234951729288) (lf 8255266875)) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 186922480205844) (lf 3326241)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 169328347856932) (lf 6913040483) (lf 3244363)) (node (lf 106113677893785) (lf 140200551866527) (lf 1941613) (lf 3424633))))) (node (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 106113677861009) (lf 1441187619047604256) (lf 59930565189677)) (node (node (lf 7379454313395251101828) (lf 102265050841116) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6912548903) (lf 876621) (lf 17114710206)) (node (node (lf 15944596496389) (lf 123157785346106) (lf 15944596496389) (lf 15944596496389)) (lf 3154468903) (lf 1540278906820018198) (lf 3227941)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 101716973740197) (lf 106993846205060452603936802) (lf 3211601))) (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (lf 15235063971) (lf 581699) (lf 1957999)) (node (node (lf 9961593105864873607174) (lf 105564391079976) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1333088032240467976) (lf 630797) (lf 3416479)) (node (node (lf 99516339626117) (lf 12885917760) (lf 99516339626117) (lf 99516339626117)) (lf 8781505959783715651750) (lf 136904298930329) (lf 3457325)) (node (lf 87971467526284) (lf 106115288703129) (lf 1062977070778040516) (lf 3162463))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 55528088969221) (lf 125907840311429) (lf 202317387923504)) (node (node (lf 3288604689) (lf 11543273516) (lf 3288604689) (lf 3288604689)) (lf 58827831877675) (lf 1712209) (lf 3260687)) (node (node (lf 711652314142883974) (lf 1597564) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362477585) (lf 8389353501) (lf 3391803)) (node (lf 12819095707) (lf 11585104751532957909034) (lf 1071984270166999206) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 44535120437257) (lf 3080313)) (node (node (lf 1812127763) (lf 12080242740) (lf 1812127763) (lf 1812127763)) (lf 97318390292645) (lf 679955) (lf 3473689)) (node (node (lf 119309428007061) (lf 16644694136) (lf 119309428007061) (lf 119309428007061)) (lf 483379) (lf 1843297) (lf 3227975)) (node (lf 53330676293657) (lf 4362592303) (lf 1117020816129196200) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 175926222913568) (lf 7315693613)) (node (node (lf 9887797112474236461060) (lf 109961632350236) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338443943) (lf 12175328519692063703106) (lf 3162371)) (node (node (lf 1677893637) (lf 12483264570) (lf 1677893637) (lf 1677893637)) (lf 7449468967) (lf 118761685926038) (lf 3408169)) (node (node (lf 2214830107) (lf 15436054630) (lf 2214830107) (lf 2214830107)) (lf 828761849185206420) (lf 1035953273856082082) (lf 3391829))) (node (node (node (lf 4630618117) (lf 12483354682) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 1630403) (lf 13503516619794991923246)) (node (node (lf 1302663) (lf 11274936360) (lf 1302663) (lf 1302663)) (lf 97318121824393) (lf 15906480325) (lf 3547567)) (node (node (lf 1677910035) (lf 1695811) (lf 1677910035) (lf 1677910035)) (lf 35737416622121) (lf 1117012018962432152) (lf 3391797)) (node (lf 4228128799) (lf 136901614280857) (lf 1062975421309026468) (lf 3318163))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 55528894275589) (lf 1630279) (lf 811091)) (node (node (lf 11879456909) (lf 117659287601196) (lf 11879456909) (lf 11879456909)) (lf 10994736881380318601250) (lf 53331750363153) (lf 3358995)) (node (node (lf 18143619768341) (lf 117661166649416) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783081) (lf 8389402701) (lf 3277119)) (node (lf 18144022470681) (lf 94905178124557991190806554) (lf 136904835916005) (lf 3441003))) (node (node (node (lf 79790579942186610048679940) (lf 109961363914776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 99517413499013) (lf 1477224663142154248) (lf 16712007864)) (node (node (lf 12013707411) (lf 125356405981236) (lf 12013707411) (lf 12013707411)) (lf 97318390243469) (lf 14430134419) (lf 3244315)) (node (node (lf 7969822186296669536392) (lf 2080975) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959840787) (lf 6510223393) (lf 3408201)) (node (lf 88521357631641) (lf 11732417495893935505438) (lf 8255283307) (lf 3424627)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 2885984291) (lf 869299194036617376) (lf 68726792429645)) (node (node (lf 95118293049477) (lf 125354795368476) (lf 95118293049477) (lf 95118293049477)) (lf 1035923583015338118) (lf 1679437) (lf 3227907)) (node (node (lf 3557007381) (lf 109964048269376) (lf 3557007381) (lf 3557007381)) (lf 12819243183) (lf 123709622509769) (lf 3522857)) (node (node (lf 88521223397517) (lf 2080892) (lf 88521223397517) (lf 88521223397517)) (lf 3422871575) (lf 59930162274341) (lf 3539285))) (node (node (node (lf 78582687194285503361908741) (lf 1105987) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338083) (lf 5167980613) (lf 139654017433774)) (node (node (lf 927837191354318982) (lf 125355600674856) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560118009301034123428) (lf 1695823) (lf 3227913)) (node (node (lf 5838675991) (lf 15033172035) (lf 5838675991) (lf 5838675991)) (lf 26941055115281) (lf 8255168603) (lf 3522869)) (node (lf 6375596059) (lf 136901614182553) (lf 56631493189671) (lf 3228003))) (node (node (node (lf 1122439) (lf 1015815) (lf 1122439) (lf 1122439)) (lf 95119098552483) (lf 98531217821735768159698950) (lf 1859795)) (node (node (lf 14026940553) (lf 136350985551916) (lf 14026940553) (lf 14026940553)) (lf 95669055742114) (lf 123709085556937) (lf 3522835)) (node (node (lf 1261025489527685140) (lf 13422788680) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106114751733905) (lf 1024029) (lf 3440961)) (node (lf 53330676293663) (lf 104466155454618) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 8412490009117514285188) (lf 128107668971721) (lf 8389615723)) (node (node (lf 7748434236364146507923) (lf 17047126068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1062946280693907596) (lf 679957) (lf 3211553)) (node (node (lf 32437539397651) (lf 136353804124246) (lf 32437539397651) (lf 32437539397651)) (lf 12550824099) (lf 15101198496) (lf 3539273)) (node (lf 123705863954585) (lf 140200686117039) (lf 7449960491) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 10470088732) (lf 1597603) (lf 1597603)) (lf 87650737709102135901454371) (lf 869299194036617376) (lf 110016824868412175078228012)) (node (node (lf 647185) (lf 17046929436) (lf 647185) (lf 647185)) (lf 26940786663433) (lf 630853) (lf 3293443)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 119311441666201) (lf 3309867)) (node (lf 720662262378037388) (lf 170428463464470) (lf 13134568224772871192612) (lf 3490135))) (node (node (node (lf 10000375941) (lf 1695751) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 6778560517) (lf 202317522370608)) (node (node (lf 5435957261) (lf 17047027752) (lf 5435957261) (lf 5435957261)) (lf 8560118009301034107016) (lf 909391) (lf 3326221)) (node (node (lf 84023517438318590189256710) (lf 15436636262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288702993) (lf 794715) (lf 3473719)) (node (lf 10805829787) (lf 1116994424494424216) (lf 1612345298024710182) (lf 3424613))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 125905692565667) (lf 8486466157489704943750) (lf 2039929)) (node (node (lf 7674638256168252833928) (lf 105565196386356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11068262641749675245580) (lf 1008921229322190992) (lf 3326231)) (node (node (lf 119307817394327) (lf 15034081376) (lf 119307817394327) (lf 119307817394327)) (lf 434227) (lf 53332690001951) (lf 3547567)) (node (lf 35736342732817) (lf 1564735) (lf 128108474212521) (lf 3408241))) (node (node (node (lf 92919001391241) (lf 17046896664) (lf 92919001391241) (lf 92919001391241)) (lf 2751782947) (lf 8560262142083443769480) (lf 8255135803)) (node (node (lf 1677893651) (lf 109963645616186) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 1761367) (lf 3359011)) (node (node (lf 102815008792731) (lf 126458870415456) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856916) (lf 7181475939) (lf 3260747)) (node (lf 123705863938201) (lf 864796144299262110) (lf 7315742821) (lf 3449251))))) (node (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 175926223028272) (lf 68726792478765)) (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 6912598055) (lf 745551) (lf 2089150)) (node (node (lf 29139004497941) (lf 125356808634426) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 1540282755446259734) (lf 3309861)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 15504023779) (lf 3244369))) (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 680003) (lf 7449960551)) (node (node (lf 1187975) (lf 11274838056) (lf 1187975) (lf 1187975)) (lf 1333091880732508168) (lf 14027432133) (lf 3449251)) (node (node (lf 702645114753925252) (lf 17047224384) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 136903761928345) (lf 3522861)) (node (lf 1302559) (lf 136902151184565) (lf 1062977070778040484) (lf 3211615))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 29140078338053) (lf 918844288368394372) (lf 1007715)) (node (node (lf 5436088337) (lf 13087637548) (lf 5436088337) (lf 5436088337)) (lf 32438747488291) (lf 5436448841) (lf 3293455)) (node (node (lf 963853893275631750) (lf 2080835) (lf 963853893275631750) (lf 963853893275631750)) (lf 91880723694654925561987088) (lf 794701) (lf 3440955)) (node (lf 12819095703) (lf 11585104751532957909018) (lf 1044962122311188646) (lf 3408231))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 99517145063557) (lf 1477224663142154308) (lf 3080313)) (node (node (lf 82814444134824463330082835) (lf 13893009460) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318390292621) (lf 6107619411) (lf 3490073)) (node (node (lf 6789122479188201341064) (lf 1015887) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 417827) (lf 6510338129) (lf 3260743)) (node (lf 53330676293649) (lf 4362592287) (lf 1117020815994978472) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 106115691389105) (lf 8389501005)) (node (node (lf 86321394720901) (lf 10469629980) (lf 86321394720901) (lf 86321394720901)) (lf 127005338427555) (lf 1794253) (lf 3187075)) (node (node (lf 3556974613) (lf 17047175226) (lf 3556974613) (lf 3556974613)) (lf 7449600047) (lf 972895731106496662) (lf 3424553)) (node (node (lf 2214830101) (lf 17047535718) (lf 2214830101) (lf 2214830101)) (lf 99517749035156) (lf 1876069) (lf 3424597))) (node (node (node (lf 2483200005) (lf 12885426183) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 1728707) (lf 140203773452463)) (node (node (lf 1433735) (lf 13892911144) (lf 1433735) (lf 1433735)) (lf 101716168335497) (lf 13758931085) (lf 3383707)) (node (node (lf 47830433718291) (lf 1597519) (lf 47830433718291) (lf 47830433718291)) (lf 3288719401) (lf 1794139) (lf 3424565)) (node (lf 6375612447) (lf 106115288604825) (lf 1062977070777794724) (lf 3342687))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (lf 88253503491431971867082756) (lf 56630687899719) (lf 811059)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (lf 96218878664867) (lf 5436416017) (lf 3391763)) (node (node (lf 13745439023113) (lf 123158724870216) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766697) (lf 8389402653) (lf 3350935)) (node (lf 35736342749213) (lf 105015911276699) (lf 128108608659657) (lf 3178861))) (node (node (node (lf 79791760533807327459983364) (lf 10201194520) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125906229502117) (lf 1477224663142137864) (lf 16711876792)) (node (node (lf 14161191059) (lf 126455917625396) (lf 14161191059) (lf 14161191059)) (lf 130304007577765) (lf 14698569875) (lf 3277083)) (node (node (lf 7969822190145161576584) (lf 123159664394326) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12550840499) (lf 1585320401457250336) (lf 3424585)) (node (lf 106113677910173) (lf 106115691405487) (lf 7315742763) (lf 3473779)))) (node (node (node (node (lf 1335431) (lf 10200743943) (lf 1335431) (lf 1335431)) (lf 6644080675) (lf 106115624272048) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 1384489) (lf 5436448837) (lf 3252619)) (node (node (lf 3556941829) (lf 12885549120) (lf 3556941829) (lf 3556941829)) (lf 16040468655) (lf 136904298930391) (lf 3195179)) (node (lf 86322065875085) (lf 4228177943) (lf 1603340847750594628) (lf 3359063))) (node (node (node (lf 10000343173) (lf 1597575) (lf 10000343173) (lf 10000343173)) (lf 55528357404707) (lf 6778593349) (lf 7449976913)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 663631) (lf 3326217)) (node (node (lf 2080563219) (lf 15033983072) (lf 2080563219) (lf 2080563219)) (lf 3288703017) (lf 6376087579) (lf 3359031)) (node (lf 4228112407) (lf 864792845361676440) (lf 61029808136231) (lf 3342691))) (node (node (node (lf 1237127) (lf 1106044) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 127008023060679) (lf 1859763)) (node (node (lf 11879587985) (lf 11543740460) (lf 11879587985) (lf 11879587985)) (lf 102266259726498) (lf 123709085556881) (lf 3211543)) (node (node (lf 1261021641035644936) (lf 17047289928) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 797232803100295312) (lf 8389238813) (lf 3473729)) (node (lf 18143888220177) (lf 104466155389082) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 92919001325701) (lf 125354526933016) (lf 92919001325701) (lf 92919001325701)) (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 8389615707)) (node (node (lf 1220629) (lf 105565599039546) (lf 1220629) (lf 1220629)) (lf 1062944631225090188) (lf 5570600981) (lf 3244321)) (node (node (lf 50031738707987) (lf 14362312790) (lf 50031738707987) (lf 50031738707987)) (lf 12550824083) (lf 123709555343520) (lf 3162443)) (node (lf 123708011454623) (lf 140200686117023) (lf 7181459499) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 11274616839) (lf 873787397950718084) (lf 873787397950718084)) (lf 11208532131) (lf 106115221553312) (lf 130307497500845)) (node (node (lf 385055) (lf 94569274638376) (lf 385055) (lf 385055)) (lf 26940786647049) (lf 7315497029) (lf 3326211)) (node (node (lf 86321931657349) (lf 125357211287616) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 136903762043033) (lf 3326251)) (node (lf 87971467575444) (lf 170427658059798) (lf 1603340847750348836) (lf 3539287))) (node (node (node (lf 11074117765) (lf 1105999) (lf 11074117765) (lf 11074117765)) (lf 55528357437477) (lf 97926681079912863791333380) (lf 1657385143260282928)) (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 1712335) (lf 3162383)) (node (node (lf 87421443301523) (lf 16643981379) (lf 87421443301523) (lf 87421443301523)) (lf 35737416572945) (lf 8389402715) (lf 3506487)) (node (lf 10805829783) (lf 1116998273120665752) (lf 1612349146650951718) (lf 3457381))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436579) (lf 1646665) (lf 3080313)) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (lf 11068532859376786292772) (lf 1728595) (lf 3375385)) (node (node (lf 119307280507017) (lf 15301640271) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 105784551419033653416149022) (lf 3178821)) (node (lf 53330676293661) (lf 4362592315) (lf 136904835670185) (lf 3441009))) (node (node (node (lf 110511187435657) (lf 92369446043676) (lf 110511187435657) (lf 110511187435657)) (lf 56627600613411) (lf 8560262142083443753096) (lf 8389615725)) (node (node (lf 29139004465171) (lf 12482895930) (lf 29139004465171) (lf 29139004465171)) (lf 3288719399) (lf 52232641372183) (lf 3391779)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 1387137825643986964) (lf 6778806307) (lf 3293515)) (node (lf 106113677893777) (lf 1144019871287591070) (lf 8389501035) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c4cbc33b080d 0x140c328839c9333 0x266e09d855d07ce 0x2676143862b0b75) (w 0x2d24cfc1350a09 0xbd24d0c20103e2 0x201439449a387a2 0x203439647298d7e)) (q (w 0xe724d3c7f9134b 0x20343fc49a98e6e 0x26b6330880b1357 0x4ec1ce49af8d02) (w 0x26ce33c86809363 0x1dea353c6a70e5d 0x2c24686950fea 0x26de07b838e936b))) (q (q (w 0x26e605480ab07f9 0x1d6a4ddc80d0f19 0xd741be49bd8d5a 0x27062758512937f) (w 0x1efa4e1c35f06f5 0x271e39889c58fc6 0x1a5c34a49c98b32 0x1b024e5c00b0d2f)) (q (w 0x2c0528691100e 0x273e3fe8754939b 0x199420489d18ff6 0x3c00c827493a7) (w 0x275640a8736801f 0x20543e249d78ea2 0x19b24edc7b913b3 0xe8c20b49dd8756)))) (q (q (q (w 0x27864ea87f693bf 0x1d4c4f1c80d1015 0xb5a4f3c40913cb 0x27a617c82f50442) (w 0xdf24f5c05d01b9 0x1aac3c949ed86be 0x1e4e353880e8d57 0xe2a4f7c24306f5)) (q (w 0x10cc27d49f181ee 0x1994356880293e7 0x2d24fbc73513eb 0xdea4fcc1f70416) (w 0x8ec1bd49fb8492 0x29435086c893fb 0xbe24ffc7690d93 0x193c1cf4a018126))) (q (q (w 0x20143584a038b76 0x281605280710d7e 0x1cca503c7e90ca5 0x20544044a098d56) (w 0x283640686e09417 0x283e0ab872d8e5a 0x16ea508c6ad0e69 0x1ff439d4a13850a)) (q (w 0x70c07881448e77 0x285e4ec87f6942b 0x28662c385d10b89 0x169a50dc7fd0ff5) (w 0x1ab43a04a1d8bb6 0x287e4f187dc8e83 0x10323d8c7b30f61 0x17343364a2193ca))))) (q (q (q (q (w 0x28961ee86869447 0xe72513c5890cb5 0x201c3bc4a2993ae 0x28ae052848d0d82) (w 0x28b639b88150dbd 0x196a517c8150fb5 0x1c2a518c389044a 0x176c3394a3393aa)) (q (w 0x28de2e6866a946b 0x17741d482690571 0xeb41d488b89473 0xe941d488a49477) (w 0x1bbc3ea871a947b 0x28fe2ec86728e37 0x23ee47d882d003d 0x248a3dec7fd0f79))) (q (q (w 0x23c2520c3b5075e 0x19ca521c3b50752 0x9844684a458a4e 0x29264dd87f8948f) (w 0x1d4a38bc8070e2d 0x177415b4a4b934a 0x1fe433242b784ca 0x293e3dd86a5149b)) (q (w 0x1eec35287530809 0x9841d182b28d4b 0x29243324a51869e 0x294e3fe87229493) (w 0xdcc52ac11b0715 0x29662ef8a4494af 0x1c82397ca530e5d 0x201c3754721901a)))) (q (q (q (w 0x1d6e4fa875a8dd7 0x149c51f49f58816 0x294e27084fa947f 0x11f423d84a70895) (w 0x29761d48a5894b7 0xe2252fc3f30d0d 0xfcc1ea4a6186e2 0x299612b838894c7)) (q (w 0x1f74533c80d0f75 0x29ae322859f14d3 0x1eea536c34d0169 0x1f8c39249ab9356) (w 0x12fc260847c8e4b 0x29c6354873094df 0x29ce18a81c10169 0x29d63df87e30f21))) (q (q (w 0xe6a1f8c3f10169 0x271c2cd4a7786ba 0x11ea53dc37f14f3 0x7c53ec42b085a) (w 0x1aa4398838094ff 0x14940b74a818f7e 0x15ec2cd4a838412 0x2a1e1ae837e950b)) (q (w 0x1032544c7e31021 0x276c2de4a8b8eb6 0x1ffc4e28a8493b7 0x2a3622b850e950b) (w 0x1ffa547c3df0809 0x292427d4a918d52 0x1d9e3ea87669493 0x11ec23e844109b9)))))) (q (q (q (q (q (w 0x1a1c4c144dd94de 0x2a4e2c385aa94df 0xe3a54ac25b0711 0x269c5434a9784b6) (w 0x161c2d24a998cc2 0x2a7618d80b49537 0x2a7e1bb8375003d 0x1f12550ca0909f5)) (q (w 0x87c15e47c5945e 0xfdc05a4a2f8576 0x2a9620c8aa387ea 0xb32553c4d50aed) (w 0x2aa616e82e30bde 0x2d2555c3b514b1 0x70454e4aad8692 0x6f454ec3d507b2))) (q (q (w 0x2ac61a68416955f 0x1e021f8c3ef07e1 0xd2417846a18d42 0x2ad60fe81689567) (w 0xf6255bc2d307b1 0x9541594ab982fa 0x2af60be80b49577 0x5f40cb8ab30169)) (q (w 0xfe41fd80b49567 0x2b061f9896c957f 0x29ba561c17d0391 0x27720fac1f50382) (w 0xf7c1e34a6f8bbe 0x1de42464ac586ca 0x2b1e53486448ef3 0x144a564c5890b4d)))) (q (q (q (w 0xb4455e4acb88ae 0x2b361d9866e957b 0x2ad2567c2d307a5 0xd3c55d4ab58a46) (w 0x1e3e3fe878e9577 0x2b460fd81fd1239 0x166c569c9c706f5 0x2b5e323864b15ab)) (q (w 0x43c1be865109f5 0x11ac061846695b3 0x2b76270850295b7 0x115c54686550b8d) (w 0xc8c18e83d295bf 0x175c22c4ae18c6a 0x13443224ae388ba 0x1662573c34515cb))) (q (q (w 0x1ddc2464ae98af6 0xc5c05a47778d1e 0x282c3a14aeb81ae 0x2bb606b80b49417) (w 0x176c577c26b0571 0x2bce30489ae95e3 0x1d3636287d50e99 0x1e0c0f4806b09a5)) (q (w 0x29435f868f0de6 0x31c15182a90616 0x2bd61b783888d1f 0xe0a3cbc8150f2d) (w 0x269c1bd4af7821e 0x28843404af98cce 0xa141524a2183ca 0x2bf614282a295f7))))) (q (q (q (q (w 0x2bfe2cc86470d01 0xe7a3ddc7bb1016 0x101a405c04f00a2 0x19e41ef868113ca) (w 0x2c062e882b493cb 0x269e32f89a706f9 0x175444f4b0386ba 0x15ec124824311a6)) (q (w 0x2792582c5970b3e 0xe6a583c33b0c22 0x174c56f4b09850a 0x115c2e785c695bf) (w 0x132c2364b0b8b0e 0x12b401d8446961b 0x9ac15c85a70b56 0x189422685ca8077))) (q (q (w 0x28da587c64308ce 0x273c3714b118a3e 0x2c5622185aa9627 0x200458bc7b30dcd) (w 0x2c6e33381551633 0x1ac3338b1902ad 0xc6411382d6963b 0xa041f4839a963f)) (q (w 0x1a4c36080a51643 0x4b4098800b0d22 0x25c17c469386ca 0x123434d877c9647) (w 0x1df611e82a88d37 0xbdc0b982bf0795 0x2c9e08784fa964b 0x19ba594c5d10b4d)))) (q (q (q (w 0x1ac0ad4b2b8a4a 0x2cbe2ec866a965b 0x19ba598c1db1659 0x294a599c3b30a3e) (w 0xd042064b35886e 0x166c32684fa966f 0x15ec30685989673 0x2cf60f281549677)) (q (w 0x55259fc4370b3d 0x15ec2cb45698ad2 0x2d0e533870c9683 0x1b923c6ca0d0f19) (w 0x1022506c7110fc6 0x1dec2464b4583b2 0x102c4e7876e8ef7 0x2d1e26581e508de))) (q (q (w 0x273e20589cf0e1d 0xa145848a33054d 0x2cc25a4c36507be 0x12bc2d64b318212) (w 0x2d36137838e9697 0x2d3e13483a30711 0x19b2387c7fd0e1d 0x1943494b51874e)) (q (w 0x2ba25a9c15b02aa 0x27843324b559356 0x1e0c40286be96af 0x1aa43884b59814a) (w 0xd045adcafd0d53 0x2d7e293866e96bb 0x199c548ca910e21 0x2d8e04b82f696c3))))))) (q (q (q (q (q (q (w 0x2c225b2c5d30cd5 0x26a25b3c7550e76 0x1db2357c6af026a 0x1b0405249a9934a) (w 0x2da619d8a8a8d83 0x1b8a356c6ad0dd1 0x182434046e38ffa 0x1efe54487be96d7)) (q (w 0xd1e1a387290149 0x2d2394c6090b2d 0x16f2544c3530696 0x4d41ce4b6d889e) (w 0x1a0450f864496df 0x2dce28b866e96e3 0x16b2388ca710e21 0x11ba538c4330bf6))) (q (q (w 0x2dde0358b758996 0xa9a5a0c4371681 0x90c5434b79850a 0x4c409689cc96f7) (w 0x2c07c81ea96fb 0x1fd440286950de6 0x2dfe05286c30d7e 0x2dba5c0c35d06f5)) (q (w 0xf7c1b2840513ae 0x16042c189b49707 0x11ee041847a970b 0x10dc27d8a750b2d) (w 0x1efc2cc4b8789c2 0x17411682b28f7f 0x56a5c4c15b06fe 0xd045454b8b821e)))) (q (q (q (w 0x2e3e27680f4971b 0x11b25c8c67915e5 0x20043334b93899a 0xdf25cac6e70f66) (w 0x1b9e37387b30e66 0x56a5cbc35d073d 0x20343dd46e78dce 0x2bf45a185988f77)) (q (w 0x2c4c2064b998af6 0x90c1544b9b82b2 0x2e7e1b7838e973b 0x1232373c10f0dcd) (w 0xe8c1c84ba18f02 0x16f44ec870a9747 0x2e9e2ea866c974b 0x1daa5d4c3ab0721))) (q (q (w 0x2eae23385010f2e 0x162c32d4bad889e 0x1ad63fa86b4975f 0x1f7a5d8c12d02ad) (w 0xaea5d9c7fb0ffa 0x4d40ab42bb8106 0x2ede17f839a976b 0x2a3b0c7f50ec1)) (q (w 0x6925dcc8050d1a 0x67a5ddc09303f2 0xb4c1154bbd8302 0x2f0616982f0977f) (w 0x19444d34bc384aa 0x2bbe03d8aee978b 0x17125e3c9f71701 0x19125e4c28d0c5e))))) (q (q (q (q (w 0x13842824bcb8996 0x2f3e03e80dc979b 0x1fda5e8c0f71605 0x2a8c3434bd38f2e) (w 0x29b61aa8a6c97ab 0x27f25ebc23b178d 0x8ec45a4bd986ba 0xf745844bdb8492)) (q (w 0x27f25efc68917bb 0x71c05a4be193ee 0x9942c385a897c7 0x2f961328a928b53) (w 0x166a5f3c1410a19 0xa8a27bc64d09ee 0x142a5f4c37f0e22 0x90c57c4beb88ae))) (q (q (w 0xebc20f4bed86ba 0x2fc61f9841a97df 0x112a5f9c3dd0835 0x24c0cd444b8856) (w 0x2fde1ae8b0897eb 0x292362c7d50d89 0xd0c3a6c3ed0e9a 0x2a8c4874bf9865e)) (q (w 0xd3c1de841897f7 0x2ffe095816a97fb 0x30061f9896d07e1 0x1c0a601c4570a21) (w 0x21042494703900e 0x4544d34837906e 0x50c2884841913a 0x13143128642980b)))) (q (q (q (w 0x21061ae8840980f 0x16ba604c3bd083d 0x20143794c0b84ca 0x1a244934c0d8d7e) (w 0x303660680a4981f 0x190c608c6250d15 0x227260ac4cb1827 0xfcc3444c1794be)) (q (w 0x306e08a8b029833 0x5c260ec10f134d 0x2afc4934c1f8106 0x61404b84929843) (w 0x1c7a611c19f034a 0x17bc165848d0d42 0xdec3408215060a 0xbc2350c679078a))) (q (q (w 0x3082612c1a107a2 0x2a1a613cc250126 0x2eec61280f7045a 0x1cd46108c298126) (w 0x246433188030eba 0x30862a48ad11062 0x203c39a86a10735 0x1ff43ae87370e86)) (q (w 0x1fec40188f7102a 0x15443318c210fee 0x245c48882d90a82 0x1bb2350c3dd06ba) (w 0x1a5e0bc800b0d2e 0x85407281b1022e 0xf141e389ed06f6 0x1cdc3a18735073a)))))) (q (q (q (q (q (w 0x1fdc40188150eba 0xf62610c67906ba 0x6841738095153e 0x124a615c1c1038a) (w 0xbdc48f8c2d8c3e 0x2a641168c2f8486 0x229407b818507a2 0x35c1a88bbb0342)) (q (w 0x244c61580b50126 0x30c618a88311232 0x23dc33185411841 0x62c488882f1862) (w 0x3d2350c6a107ba 0x5f408c813f09de 0x2a7c05a801f0926 0x2c8c04a82d105a6))) (q (q (w 0x308a618c2f905e6 0x24c6184c2381ee 0x8b45e04c3185f2 0x46408f8a87003e) (w 0x2f060498bbb01ee 0x2af60d08abd05e1 0xbac619ca9f07a5 0x30c455e8c35812a)) (q (w 0x244c4fb8bc09863 0x308c1bf4bc19062 0x1984401875d0e6a 0x244c5e08c31045a) (w 0x2f061ae88311232 0x47c00f8a9f159d 0x15245684c238232 0x27b25e0cbc11863)))) (q (q (q (w 0x1d3c3db4c3793ee 0x17fc00585850d3e 0x1a041bd8217170a 0x1fa440787350ca6) (w 0x13d440a87fd0eba 0x15042a881170206 0x2bcc3fb87fb1006 0x19e41ae8663134e)) (q (w 0x1ede4178911122e 0x23da3f4c279073d 0xf2a3dbcbc10f6e 0xfac2fb87fb82f2) (w 0x15042a88c21091a 0x19e43fb88150e86 0x1bb434f874f0f02 0x85c00586950fea))) (q (q (w 0x40c08b835d06f6 0x200c3ae873513da 0x244c61181a48d2b 0x25461946ed9062) (w 0x30c4376478185ce 0x244c41887b70f02 0x1ede40a8a068ddb 0x269c3fb84f50d2a)) (q (w 0x1a5633c835d0cc6 0x23dc48b8911105e 0x1a860c586a10dda 0x1cd4543822d184d) (w 0x246433188030eba 0x1bb6433810f1062 0x9e414d8b891149 0x1cd41cd8b8b150e))))) (q (q (q (q (w 0x20543ae87370dd2 0x43c1ae87f71006 0x219c37681cb0cc6 0x10c61746e987ba) (w 0xf440c081291532 0x6940d088a5030a 0x2d404980d706a2 0xde437483151856)) (q (w 0x43c41889191226 0x6041ea46e990ce 0x25400f8a9f0ddb 0x281e17982f905a6) (w 0x124c01b84a901b9 0x6840c281810252 0x247254fcabd034a 0xb444d08abd8a92))) (q (q (w 0x30d41788a9f1713 0x1cd4543822d140e 0xde433188030eba 0x43c41889191226) (w 0xd445594a0790ce 0x30b448f8243114a 0x20c448c891305d2 0x36c2594a9f830a)) (q (w 0xbdc16880b50926 0x1d7439a8a87153e 0x10c02286631006 0x5f40c281810252) (w 0x244c1bc81a50342 0x229254fc8311232 0x30b41a4891f0486 0xf5c0de8185016a)))) (q (q (q (w 0x20c448c891305d2 0x2e2417b42e981ae 0x1cd4543822d05d2 0x43c33188030eba) (w 0x244c48c88310f02 0x1ba45038781153e 0x219c08788311226 0xba434a88f685d3)) (q (w 0xde40c586a10776 0x245c488882f0cba 0xba460d888685d3 0x1a34402870085d3) (w 0x4a21ddc00b04a2 0x6940d080430302 0x1662346c093184a 0x162411546a18c9e))) (q (q (w 0x1e0659281a08dd3 0x29ca156c2ad02cd 0x1cd46144a0781ae 0xfc433088030eba) (w 0x1d0e40a87428e6b 0x19e44f683c70e56 0x15ca539c90506ba 0x1524539841f02ca)) (q (w 0x2eec0d080f702e6 0x29ce39a83dd0126 0x1d224f0c9e10735 0x2a7e1e387498eba) (w 0x2ace3ff89c50b3d 0x198c0b98a9f1005 0x2fea54fc0f7033e 0x30da39ac73514e6)))))))) (q (q (q (q (q (q (q (w 0x1cd41af8679153e 0x37239ac2e907ba 0x1a544874a7382c6 0x106a54fc96b128e) (w 0x2aea39ac2e90e6a 0x2b0420d4abb80fa 0x2c9621b846a9583 0x62c56086951201)) (q (w 0x1cd4496883d096a 0x1a341f844b585d2 0x1d603a82b28d1b 0x106a39ac2d705e1) (w 0x12d417483790d1a 0x1cdc4058a9e8d1b 0xd7433187f7102a 0x98c39a47378316))) (q (q (w 0x69407581290022 0x2a8c1fa80930342 0x2a39bc3790e6e 0x1cdc20d46918d22) (w 0x302434684b505d2 0x12d4174865d06f2 0x15242ba895c896b 0x272a25ac4b5097e)) (q (w 0x1a361b183610482 0xba425a8bf11081 0x1b1636280a485d3 0x140a23dc45708f5) (w 0x170a39bc4e1026a 0x1a54442483d88ae 0x155440d8889111e 0x21062bd85ba8d2b)))) (q (q (q (w 0xba625a82e90d29 0x12d63448c070ae9 0x15c50a46959546 0x257618e82d4925b) (w 0x116a0a3c057028d 0x10b422c445b885a 0x1176216845c88b3 0x18d22c6c4310b19)) (q (w 0x130c31846358986 0x112621584488c63 0xa52278c42f09e1 0x164148429580b2) (w 0x18ce26186328523 0x512149c0590525 0x15c0a4414580ae 0x12fe25f84da8293))) (q (q (w 0x111a042c0550109 0xdc454a44478856 0x28562618aea89b7 0x134a09ec04f0279) (w 0x14c22844d3896e 0x114e029845288a3 0x1b222ac05308a9 0x134037406d809a)) (q (w 0x1c6026807080df 0x157a2b0c4bb0ac1 0x12ec2b1455f8976 0x18b625e862c8ac7) (w 0x161221fc423087d 0x14414445858852 0x28e60418a388513 0x2a5a541c3b31505))))) (q (q (q (q (w 0x10b45714a9586e2 0x2a7e28d8ade952f 0x29122d4c5d10b51 0xebc55d4ac18766) (w 0x28160268a049577 0x2aba52dca7d14b5 0x130c57040b38166 0x2abe2148b8494fb)) (q (w 0x2df201dc0130075 0xd045fc4adf809e 0x1a3e25b868e95c3 0x2a34fc69f0015) (w 0x1a7400546998d32 0xd635180348017 0x29234ec6c30149 0x1b1c05246a38d7e))) (q (q (w 0x32636580c8814b 0x39a35fc6cf01cd 0x1b4407346c38da6 0x1b2e36680e68d8f) (w 0x872073c6d501cd 0x1bf410e46cd8dfe 0x12363bf848c843b 0x17e22c2c7b50b09)) (q (w 0x1fac32945f98f9a 0x1b463f686528d9f 0x194a369c7f30ca5 0x1fbc32946d58fe2) (w 0x1b2e40a86ca8ca7 0x1dc210ec8150439 0x1f8c3e446fd8fc6 0x1dc63f187e08dff)))) (q (q (q (w 0x1e723b9c7b30ee5 0x1ecc064477f8f66 0x1b0e3d986c28193 0xd23a2c80d0e89) (w 0x203435f4035901a 0x1b3640686cc8d7f 0x1dba367c80d0d9d 0x1ff4363476f8ffa)) (q (w 0x1b463fe86d08d8f 0x1c52393c75d0e4d 0x1d7407347158eba 0x1d7640287a481cf) (w 0x1aea351c8050d45 0x201c3e846bb900e 0x1a4640386908f3b 0x1d923bcc8070ef1))) (q (q (w 0x1fd436c47658fea 0x1c163fa87048db3 0x1a622c2c7f50b09 0x1eb400546998faa) (w 0x2963d680a48017 0x1ada246c7ad0919 0x1d3c35e46b78e9e 0x1b763a786dc8d7b)) (q (w 0x1bea378c74f0de1 0x1d3c38f46fb8e9e 0x1a7e3a7869e8e3f 0x7a218c431003d) (w 0x10bc00f442b8856 0x1086210801e885f 0x7a216c42d003d 0x20cc00f44918922)))))) (q (q (q (q (q (w 0x1e96497801e8e9f 0x7a3d6c92b003d 0x22a400f47b3918e 0x1f264a4801e8f6b) (w 0x7a3e6c93b003d 0x24f400f47d19116 0x1f86499801e8fab 0x7a3f1c8e1003d)) (q (w 0x250400f47eb9226 0x1fbe435801e8fdb 0x7a3f8c945003d 0x6c249401f926e) (w 0x4e00984928037 0x114200ec01d0925 0x10942294451884a 0x1156212845488a7))) (q (q (w 0x114a228c4b908a1 0x12e422a44538972 0x116e260845a88ab 0x117222cc4c108b1) (w 0x20d4210445d8982 0x10b602d842c8843 0x1e92249c04b0e9d 0x130454b474f907e)) (q (w 0x1e9641d87ac8983 0x1ed23d6c8250f65 0x216c3e447b39042 0x1f2642687cc8f6b) (w 0x1f523e6c81d0fa1 0x21143f047d1909e 0x1f8641487e28fab 0x1fb23f1c8310fd5)))) (q (q (q (w 0x20643f747eb90a6 0x1fbe42b87f08fdb 0x2ca00fc849003d 0x137452d40b3815a) (w 0x1a4e027869289bb 0xe72347c1ad0d1d 0x90c44a47f186ba 0x19d43bd47f390fe)) (q (w 0x1fd634085450aae 0xfc405a817d07ad 0x201630488b48ffb 0x1ff2403c57d0f6d) (w 0x272a406c34b06a6 0x12421b0c36106c6 0x1ce240ac37706ea 0x1fc41be881d934a))) (q (q (w 0xebc20a483386ba 0x1b243d7486b869e 0x5a4157816a9117 0xabe13c839f0256) (w 0x22a619885ff1455 0x70e0e180f10291 0x231e1b282810735 0x238613e822f0541)) (q (w 0xd5a489c23f0551 0x12b4223492b8152 0x24ce2d585a7125f 0x191249bc5cd0b0e) (w 0x27fc22a493b8676 0x8bc152493d8972 0xca4153494184fa 0x19124a2cadf0502))))) (q (q (q (q (w 0xe9c4934949866e 0x1cfc3bf8504952f 0x2bae1d3866e95c7 0x8fc5cc4b7d91e6) (w 0x2e2613e8ade970b 0x2f0600e801b0fd5 0x158e2b7853d0ac5 0x272c26687a98f52)) (q (w 0x434470813115be 0xfa446344cd81fa 0x2fc65128b6e91c3 0x15d431780db06ad) (w 0xa14344841d131a 0x27545b7839f07ba 0x4d40ab89950dbe 0x152c4c0851712ee))) (q (q (w 0x2494479806b074e 0x2fe61b2810912aa 0x26025fdc68711e9 0x2fe42908c078a96) (w 0x2e225fcc90d1136 0x8f401a4b898502 0x44c044843900c6 0x2260358b0c806b)) (q (w 0x19ac4c685d312a9 0x302622b84768227 0x26da610c333080d 0x13e423749b7845a) (w 0x308e03584cb165a 0x115c2e186550a15 0x309e0f28c22984b 0xb2a614c76f1845)))) (q (q (q (w 0x30ae2fa800b0e3a 0xe2a616c44d0a21 0x7c617c373023a 0x30ce032815a9863) (w 0x69261ac43908dd 0x1bf43724c37824a 0x30ee1b887ee9873 0x30f60f283410815)) (q (w 0x30f461fc5731301 0xf7c43d89d50ea2 0xd045a38c3e9883 0x1ac51b8989086e) (w 0x31045848113131a 0x44e1ef836510f6 0x1d441ef8c3d10f5 0x25c25f4c3d93aa))) (q (q (w 0x3dc2ba81a50126 0x255409a806b02ae 0x260428b852112ee 0x21ec39f8b17187a) (w 0x17341378a92987b 0x2a4e21984371312 0x2d1e0358341168d 0x145c4aa89811526)) (q (w 0x2c244bb898d0a36 0x21ec0898c3d16de 0x19aa089c3df06ca 0x30f62e98a938a36) (w 0x30fe4bb898d12aa 0x1b8c5b78b09165a 0x2d143a8875513aa 0x44c44d81d90212))))))) (q (q (q (q (q (q (w 0x44e1ef836510f6 0x25545a2c60d167d 0x19ac4c485d3047e 0x26343a98a67146e) (w 0x30843a889d51612 0x56a620c3df06ca 0x1ac0f28159099a 0x146c28b89551302)) (q (w 0x259c4a188551882 0x1d5438786e30666 0x25dc46387590f62 0x30843a889d516de) (w 0x235c43d83df06ca 0x44e48688f30226 0x1d4c266c341080d 0x1c6c1654759934a))) (q (q (w 0x43c1be471b82f2 0xf7c3ac89ec918f 0x44c43d890d021e 0x49408e87ea8227) (w 0x310609585108eb3 0x2732089c1131321 0x30e40ad4c4380d2 0x6c00987e29873)) (q (w 0x26a42374c45803a 0x26a6121843706fe 0x1902623c5170ae5 0x4b43654c498c5a) (w 0x17c1524c4b89ca 0x5540328ade989b 0x1ac1544c4f82b6 0x1940f1815a98a3)))) (q (q (q (w 0xb2c0bc83cc98a7 0x315e40e837e98ab 0x2a925e0c0131781 0xef462cc41f06a6) (w 0xdc429c8a3098b7 0x49408e87ef0312 0x3345fc81a50342 0x106455183f706a6)) (q (w 0x19bc42b8969083e 0x249447983a7132a 0x2fe621b8b389463 0x16ac4aa843316ed) (w 0x173451b85870a36 0xa9c1978ade96ef 0x2cba62ec28502ae 0x1ac4aa8c5f8a36))) (q (q (w 0x250c5bb898d18ba 0x1cda62ecc5312ce 0x25dc09a85698ad2 0x904121898918ba) (w 0x1dfc1bf822d0462 0x269435486fd162e 0x43c39c873d0e7e 0x74c140893c98bb)) (q (w 0x1ac59682a5161a 0x2c5c3b986a918a6 0x43c1bf87330e62 0x55c1818ade961b) (w 0x1f9431d864518a6 0x1dd43b985fb0d5a 0x8c41208b770b4e 0x17342c38b0d045a))))) (q (q (q (q (w 0x1ac26589a91312 0x25dc4c68c3d12aa 0x250c42a8b6f1612 0x1f9662e810f12ce) (w 0x1aa40358afb1619 0x26a6087837f0e62 0x16f2586c2790549 0x1dbc3ef4b778af6)) (q (w 0x1f9651287e498bb 0x1ccc3cb8b170ad1 0x1f922b4c1350e56 0x2dda3f2c87b06ca) (w 0x1f944864b77850a 0x1a743b284528fcb 0xa14035806518c3 0x14140ab83eb07d2))) (q (q (w 0x1e5c58b8b6f073e 0xd94395873313aa 0x1d743794c63826a 0x1940d781eb0ac2) (w 0x55c0aa87370a62 0x4d439f8b170efe 0x138463188c68de7 0x1f944c08c4712ee)) (q (w 0xd94518810f132a 0x259c43d890d1322 0x19c2089c11310aa 0x13142ba475d8ba6) (w 0x28c6312863c8fcb 0x151c5d04c658bf6 0x10dc2cd4c678a7a 0x31ae18b863298d3)))) (q (q (q (w 0xcdc30684cb14d5 0x31b63b88a3094d7 0x40c637c1171369 0x18d6190863498e3) (w 0x115c2c38b0b0b86 0x170c31a85c698e7 0x1dbc3718c268c6b 0x9cc58a4c278eaa)) (q (w 0x161c2e685a698eb 0x31e6534863c98ef 0x1f9c3ef86ad1851 0x1b7a614c4cb0c86) (w 0x309c2054c7b8f2e 0x1a0a63ec34103ca 0x8fc2cc4c7f8c4a 0x320e3f2846c9903))) (q (q (w 0x321622787df0ede 0x1db2643c9c50b31 0x1bfc3984c8994ce 0x323652584089917) (w 0x2c9c01684a10119 0x28c65188684805b 0x323e027804d02ad 0x324648a85d31241)) (q (w 0x24e248cc9191889 0x15ec4844c458b32 0x19445934c938ba6 0x1f0450886ab06fe) (w 0x304264ac59b0f86 0x292c1bd4c1187ba 0x32660548358992f 0x9e42e24c9b8162)))))) (q (q (q (q (q (w 0x32762cc82a30af2 0x327e22085cf0b49 0x32862fe857d0b31 0x172a651c0eb0251) (w 0xd7c4634ca588ae 0x32a62908b2e994f 0x10323aec5210eb9 0x309e1a081e5184e)) (q (w 0x4c00e801b0f65 0x32b6305877a9957 0xe42657c26f0b5d 0x22bc6554cb184da) (w 0x32ae2198048915f 0x1de2089c1131175 0x32842cf8cb38876 0x1edc2c984fa996b))) (q (q (w 0x8cc122869109ca 0x32846598b38996f 0x10f43484cb3996e 0x19441b5836d09f6) (w 0x13dc3db4cb39966 0x13de1b582330afe 0x1941a184d10191 0x109c21487b68193)) (q (w 0x32ee2c087789973 0x10fa65ecc0d03d5 0x1a4427284fb093a 0x32fe35186c10ebe) (w 0x33061b582150795 0x32ca064c1e30191 0x13dc3484cc38a7a 0x331666180fd021a)))) (q (q (q (w 0x331e19f81e10815 0x10d422a8cbb0f6d 0x11bc23684e5025e 0x1d940358b1d0996) (w 0x1b0434e8cbf0d22 0x1ab464788010ee6 0x14f43fb8cb91006 0x32ee33187f91376)) (q (w 0x32fe19683e1080d 0x33260e883e30811 0x31ca665c3270545 0x108c27d4c738b9e) (w 0x12742ac4ccd884e 0x1e843d5855f14a6 0x157e29886a30d8a 0x32ea3d0c49d09f5))) (q (q (w 0x32ee003800106da 0x5e43bc85f70795 0x33342a587b70f42 0x333e37587430a7a) (w 0x5e4660827d0d99 0x152c3fb87430ff2 0x14f466686910592 0x1bac40186ad191e)) (q (w 0x1fdc3a183ca8593 0x17d42b6863a99a3 0x76c0bc8cd10bde 0x1de4164805f02b6) (w 0x14f4667864d0a8e 0x333437587ff0ee2 0x198c3fb88030d5a 0x33346618cbb06ca))))) (q (q (q (q (w 0x1b043fc8a670fee 0x198c40186ad191e 0x32ee3d087788593 0x1b0416486490cf6) (w 0x1ab4647853d199a 0xa8a164c6631006 0x18ac18685850b26 0x164421f4585865e)) (q (w 0x1614321863d0996 0x1c543bb877b0ebe 0xcbc3ff87711006 0x17c42f5863c8b0b) (w 0xdb43db85858b0a 0x1dc43fb80070002 0xa8a003c32f0ffe 0xaa22c8c27b042e))) (q (q (w 0x16122c9c05f0066 0x1dc440187150b22 0x10fa2c2c32f0ffe 0x190c31e84cb0bfa) (w 0x2ee43bd875f0c52 0x16143db836b1396 0x13ec3d080070b26 0x1c543fb853d199a)) (q (w 0x1ab464787ff0ee2 0x3302003c32f1006 0x9ec151854b02f2 0x1bc429e8ccd0d3e) (w 0x164614082a68b0b 0x16145d04cc18e2a 0x151c02f853d199a 0x1d0c00384e51982)))) (q (q (q (w 0x1ab464787150fee 0x161619786631006 0xc3c660c30d0735 0x330e33187f713aa) (w 0x394182830b0785 0x15b42ca81550546 0x10fc66186430c7a 0x1dc435687f70e86)) (q (w 0xcbc27d85930ffe 0x1d7c33188030e2a 0x14f466687a10eee 0x33461868642999f) (w 0x1c5403584cb054e 0xcbc3ff87711006 0xb1c13d86cc99a7 0x333c31e869f0b2a))) (q (q (w 0x1ddc3af843f1986 0x13ec3d085931742 0x161432586470c92 0x1c543fc853d199a) (w 0x1ab464787ff0ee2 0x198c669832f1006 0x12dc25d856e858f 0x1b361f0840a8b0b)) (q (w 0x191418685950545 0x196a661c32f0c86 0x199a667c42f0862 0xd044fa4cd59436) (w 0x1b14314869a99af 0x101a2acc5590f46 0x33661a087a387be 0x335a66dc4990c89))))))))) (q (q (q (q (q (q (q (q (w 0x190a66bc3e303a2 0xe4266ec4b7097a 0x1340ac4cdf877e 0x160c2de4ce1809e) (w 0x32e61b28cb899c7 0x339615481530815 0x339e467826f12f5 0x272c36086290ef5)) (q (w 0x4943f64ce98d22 0x9c1534ceb823a 0x2c8c00e4ced8546 0x77c2044cef84b6) (w 0x1940f0815a83bf 0x33ce0db8b1a99e3 0x33d608e812511f5 0x1dea67bc2330b31))) (q (q (w 0x53c1534cf986c2 0x33ee13e8367073e 0x33f619b83411185 0x2a2a67fc3dd0d09) (w 0x1912680c34103ca 0x341619b8d038fca 0x25aa683c3270835 0x56a684c3dd0d0e)) (q (w 0xaa2685c06503ae 0x7645454d0d866a 0x34460498aa29a1f 0x74009801b0fdd) (w 0x12642ac4d1392d2 0x1b022acc63d0c8a 0x345631e8cb5061a 0x1e1436084d319a1)))) (q (q (q (w 0x334668a860b0ef2 0x19141868b5909a5 0xdb44e54b598c7a 0x16cc13f87b71a2f) (w 0x29434e87d70c5a 0x5dc35f45b3861a 0x33944e5815106da 0x1a8c1f0827b0816)) (q (w 0x190c26987870f06 0xaa402f80650b66 0x120c1a08c510546 0x62213dc67d0916) (w 0x2d8c0d083111932 0x13ea2d9c0971646 0x2e8434f84e501fa 0x1afe30585fd0b2a))) (q (q (w 0x5dc1f083090799 0x1e0c4e586a306da 0x1ac03284d30f0e 0x9ea0bbc67d0906) (w 0x2d8e66883cd89c6 0x10cc2d685fb0ab1 0x14bc32d84df09f6 0x344c30f85b28a5f)) (q (w 0x1fbc1b885890a5e 0x3f42b68b528a5f 0x18f432284c919d2 0x27544b3894310aa) (w 0x1dc440186ad0fee 0x191426886670ffe 0x215412282330d7e 0x1fe44dd89671286))))) (q (q (q (q (w 0x15b633387ff0ee2 0x182c3bc82810d81 0xa8c15480651a2a 0x250c42a856d1942) (w 0x299c401871512ce 0x199c3ff87710ff2 0x16ce3e9862c8adb 0x1de264cc0fd1369)) (q (w 0x32d66508cb50c16 0x272a668c3eb0739 0x32cc07e810d09ee 0xb22659c69d0d82) (w 0x1ab462987f91376 0x280405a4c539006 0x17ec29d817f1512 0x18a4003863d09be))) (q (q (w 0x215c4b489670cf6 0x1ffc3b887f91376 0x152c44d4ce585f6 0x33963338ce51a2b) (w 0x161c4c682830b75 0x19342fd84410b5a 0x3394003863d1a26 0x2554163867b0c52)) (q (w 0x27644b38c5319a6 0x1dc43fc89bb0fee 0x262449286670ffe 0xa0e3098cda800f) (w 0x54c66f822d0551 0x33145ac4cd381ee 0x194323843b0d82 0xaa42cc859f061a)))) (q (q (q (w 0x8fc31e8c510546 0xe7a662c3370c1a 0xd9434e86930502 0x8cc68b8cb68d27) (w 0x32de3fc89bb0fee 0x19ec33e843b1741 0x15fc11984f70b36 0x13de364869d1396)) (q (w 0xa9a366c1e50d99 0x12266dc2a90426 0x32dc1e64ce5812a 0x1c544de87f71966) (w 0x1dc43fc8a671376 0x1b0434e8d010ffe 0x200c3568cf119ae 0x1e845d043cd8cce))) (q (q (w 0x19f6324867b0cfa 0xf34271824504f5 0x1fdc364867d1966 0x299c4dd8715137a) (w 0x335c3ff87710ff2 0x199c40186ad19e2 0x1afc2ac427b9a02 0x2d640bb82a6879b)) (q (w 0x13ec66185950c7a 0x8cc1e6848309c6 0x2d8c15141778682 0x1fdc3a181771942) (w 0x299c4dd8715137a 0x335c3ff87710ff2 0x1ab467883411a1e 0x16420bbc6671006)))))) (q (q (q (q (q (w 0x200c38a817700d6 0xaa20bbc3410cce 0x5dc1e6c05f048a 0x199c401871504f6) (w 0x30820bbcd010682 0x199c40189bd07be 0x49408e852e84f7 0x9ec46b826f19be)) (q (w 0x197468081771312 0x26ec4b3894310aa 0x10043ff87710ff2 0x335c5088ca711e6) (w 0x24341a08d0f1136 0x199c40186ad19e2 0x54c5b4417790f6 0x8b413782a911ae))) (q (q (w 0x100443d865d19be 0x13da13dc0f70682 0x3f41a080c90d9a 0x71425a4483821a) (w 0x13dc1ef8cc6896b 0x215425a80b505f6 0x215c4b489671286 0x21ec08680fd0682)) (q (w 0x24c2418981132a 0x9ec4c48cc511ae 0x3dc0cf81a5010e 0x259c4a1885502ee) (w 0x1c544de87f71002 0x1dc43fc8a671376 0x284465388f30ffe 0x226c66b86671006)))) (q (q (q (w 0x21ec48683411a1e 0x9ee2c485ac82ef 0x1a72241c5890861 0x5dc08944b583c2) (w 0x13de65388f282ef 0x180446b826f000d 0x262416386290c7a 0x1dc44b3856d18a6)) (q (w 0x1fe44dd853d0ffe 0x200c50884f70cce 0xf345c440078cce 0xf741b2839d0736) (w 0x1a5405b83530836 0x250c42a8cc511ae 0x275442b896912ce 0x164c2358954858f))) (q (q (w 0x2e24585893d00be 0x25dc4c682790502 0x2dbc584839d0736 0xd4c20d83dd06ca) (w 0x250c42a8695016e 0x13de42b896912ce 0x180427d84e30ef1 0x134c02f8645087e)) (q (w 0x14be1418b2d02b6 0x150c3bc86011a05 0x1d843c1852f197a 0xa0c34e86c10d46) (w 0x25a405b86948507 0x2c84141452f90ae 0x13dc46b83650a5e 0x21ec4b3894310aa))))) (q (q (q (q (w 0x26244c0892513aa 0x2604492887b058e 0x1ab438a87f7000e 0x1fe453389bb1006) (w 0x1ffc3b888010ee6 0x1e43d89950cce 0x15d44aa84c51869 0x25dc5c485730a2a)) (q (w 0xe6c5b7839d053a 0x106c4c083dd06ca 0x27544b389430592 0x1dcc3fc89bb0fee) (w 0xc9c49286671002 0x21ec0038343065e 0x6b41b2839c800f 0x1fdc4ea81311636))) (q (q (w 0x1e43d80070cce 0x2dc06486951301 0x215467d89cb0d26 0x215c4b489671286) (w 0x1c543fb89d51002 0x199c3ff87711006 0x694043810d01fa 0x21e084889b01ee)) (q (w 0xcdc20d8d1111ad 0x32642b8969064e 0x21c141c13119a1 0x226c0d283650192) (w 0x265400380f70212 0x21ec33387f713aa 0x1c041294007924a 0xe6c5c4839c810f)))) (q (q (q (w 0x8bc13e82a28193 0xb1e02f877c853b 0x1a164c29d1396 0x1e089890d02ee) (w 0x101a089c4eb0cb5 0x1c45d417793a2 0x24e44258a2a800f 0x3dc4f944f792be)) (q (w 0x156666f85ad0a5f 0x232c41188c51455 0x323c6668a2a8adb 0x1a7438282528c53) (w 0xa9c15480510426 0x3374314810d02a6 0x184430785ff0a82 0x278c3b88cbf0d02))) (q (q (w 0x26f438a86ad1376 0x200c3fc87ff03c2 0x199c5798cd71516 0x169a349c3410cf2) (w 0x33da366c5870b9e 0x12f431d47618afe 0x164c21f477d896e 0xd0c0db8a2a8f07)) (q (w 0x33ec1cd839f065e 0x200c38a87f713aa 0x27465d0869f04fa 0x16242ac84df0cb5) (w 0x49400f49f386e2 0x28aa590c893023a 0x17c06483eb07d2 0x6c41e34b5980ca))))))) (q (q (q (q (q (q (w 0x13ec3288b588363 0x33343bb875f087e 0xcbc2c84b5980be 0x74c09881588b23) (w 0x30d60f0840c96c7 0x24d45154c53867e 0x251c5154cb3908e 0x9bc66f4cb790b2)) (q (w 0x33161b28b089987 0x2844653869311b9 0x1a42663c6671006 0xe3a668c6c10462) (w 0x335e32b858919d6 0x2541b983710fd9 0xf1267bc1a5071e 0x2ce267dc2110596))) (q (q (w 0x299c4dd843d048a 0x340e13783889a03 0x15440e8830f1455 0x103420386750cee) (w 0xa9a687cc530d02 0x17fc3bd4d11872e 0x15042a886811a2f 0x231c120864b06c2)) (q (w 0x26cc0034d198706 0x346e33387f913c6 0x47409289f30fc5 0x19742aa888719be) (w 0x17ec33387f91376 0x230c304891f04de 0x1a4e1bc86930c22 0x1fee32884e50ff5)))) (q (q (q (w 0x27ce40d88891455 0x34763bd857f1395 0x15e42c385b912c1 0x2d624b0c4bd0972) (w 0x346a5acc15b165a 0x21a349c0070d26 0x2742043c2a91772 0x27465d0869f06d6)) (q (w 0x346e58e81ab1659 0x165a141c3650505 0xc9c5f94d1f8afa 0x1fe44f189b29a43) (w 0x346c21f4d238cce 0x2d6437a875f03d6 0x333464787790eee 0x34960d581569a37))) (q (q (w 0x2d6468d805f03d6 0x33343bc86f5191e 0x349e31686429a37 0x6b4694c1a9078d) (w 0x1bd427d81eb0ca2 0x323c3bc8b591a36 0x11cc2b946f5999a 0x1e045918041088e)) (q (w 0x9bc2d685a706ca 0x232c4af8961064e 0x11ce4ad888f19ba 0x94c3fd859309f5) (w 0xd0c66d82a90596 0x1bbc04d809900ca 0x1a6c37a871d0e0e 0x15242a08473091a))))) (q (q (q (q (w 0x27541bc86790aaa 0x1c543fb89d90e86 0x1ffc3b888030d5a 0x18242ff85fb0802) (w 0x26ec666860f0c22 0x16b204cc6670ff2 0x32e44e846f584de 0x94c15247818fee)) (q (w 0x134028800513a3 0xde424687070f02 0x1fdc65c88030e2a 0x1d0c2a4854108e6) (w 0x17ec3ff877113b2 0x3f430786090bfe 0x2643088109021a 0x1633c86670fee))) (q (q (w 0x26618683030545 0xdb61b684e50d9d 0x1c34980051a45 0xdac2bf86ce800b) (w 0x336c16587fa88e7 0x1b2466b80bf0ab2 0xf8c13786f10e3e 0x101c43b8ba110c2)) (q (w 0x2bcc2ff8611081a 0x21a433c865d0682 0x219c65f886f102e 0x1022165c5fb10ba) (w 0xb2a2acc3e31a52 0x1c544de87f70e86 0x155434089bb1006 0x1fe44f185510a82)))) (q (q (q (w 0x1a52165c6790cce 0x106c43e832706a6 0x1a4e438881907ba 0x33ac349871d19f5) (w 0x150467b8875091a 0x23842aa885d0a92 0x1ffc4ea87430ee2 0x9bc1b286610fee)) (q (w 0x1824308887710c2 0x19e44d7860f0bfe 0x14165886f10d2 0x94c1514005800e) (w 0x22fc62d88f48597 0x20a4340865d0c22 0x1fe44f1867911ce 0x199c4018a11194e))) (q (q (w 0x1a4e0038005198e 0x15042a889cb1a2d 0x1a0408181170462 0x28444f189ed06f6) (w 0xd7c33388030ff2 0x21a440b886f10c6 0x1c33c80050d26 0x1a4e22a846c800b)) (q (w 0xb2a38fc57d1901 0x33d4185821119da 0x241c0e88cc31456 0xd045798a8b080e) (w 0xb642ff87770e02 0x23fc47c882b0cba 0x23dc62983790e2a 0x15043408803137a)))))) (q (q (q (q (q (w 0x278c2aa88850aa2 0x1c43286670ff2 0x139427d42cb800a 0x8bc3c1869f0f03) (w 0xc2c15382a300d6 0x7443af8a2b19a6 0x101c16387771742 0xccc30386171516)) (q (w 0x20ac32e82cb1182 0x26ec38a88ff11f2 0x200c4de88f718a6 0x278c2a885410d02) (w 0x1c43286670ff2 0x343c31e42cb800a 0x23e441587838682 0x1dc43fc89e311fe))) (q (q (w 0x200c4de88f70ffe 0x1400388650cce 0x21c630489068ff7 0x1c165867f0ff5) (w 0x1a245ee862c8597 0x18ec3228625065e 0x12343eb8575098a 0x243c2a48551120a)) (q (w 0x1a0432586750cee 0x28023fdc8ff11f2 0x341c34a48e786a6 0x9bc473890f1546) (w 0x1fec2fd8af3120e 0x1fdc4ea87ff0ee2 0x15544428901105a 0x1fe44f18549120a)))) (q (q (q (w 0x1dc43fd867f0cce 0x27543fc89e30ffe 0x230234ac6670fee 0x27543fd86950c22) (w 0x1dc43fc89e30fee 0x1c16586670ffe 0x20ac68c42cb800a 0x236c08788ff11f2)) (q (w 0x1fe450889e30596 0x1443286671006 0x4743e84005800e 0x115c4b74007912e) (w 0x256c65942cb929e 0x13bc1b9865a8d2b 0xfac1f4869c8ff7 0x15d423a857291cf))) (q (q (w 0x13ec2a08c9896b3 0x109426382450c9a 0x347c2cb877d00a6 0x11ac23787610b3e) (w 0x1dbc3c787bd0ee2 0x10dc340880f1022 0x13ea5eec06b0c12 0x8b4326839101ee)) (q (w 0x1e3c3de859f0b2e 0x32661a9841e98b7 0x1faa2f8c5f10f6d 0xe3a659c37306e2) (w 0x4940034cbf823a 0x30bc3d64007912e 0x9cc3d64cc39102 0xdcc1b8826f198f))))) (q (q (q (q (w 0x16aa669c38b0722 0x4410f8c77125e 0x171c2e1862f0522 0x1dfc39f492f8b0e) (w 0x4d4571839e99af 0x24ba67ac4e1089e 0x7645964cf78b9a 0x1bc45d04cfb8212)) (q (w 0xf141e385ef02f2 0x343e1e380e50de3 0x1e3627d878d02ad 0xa4268bc5170cd5) (w 0x171c2e183218642 0x346e30b8c809a33 0xa9c11e833515bd 0xa1457d8941073e))) (q (q (w 0x1e4c1bd4d2980d6 0x18241218d2b8d02 0x271440886809a5b 0x34c63b886449a5f) (w 0x26f440887dd0f05 0x165c3e189c514ce 0x23f45ee84370c8e 0x23e4415860916b2)) (q (w 0xf94360478391fe 0x15042ff877907ce 0x1a042a88c53080e 0x1c3435489e30eae) (w 0x23e44158285054e 0x2f76035834111fe 0x4bc099827f19d1 0x16e421c8435099e)))) (q (q (q (w 0x11ac2368bcd0b7a 0x1ac3ba879f0f96 0x1c545bc427f889e 0x19dc623890304fe) (w 0x24240358bdd0c8e 0x241c2ec85cd11fa 0x23fc47c882b0f06 0x1f945b844358682)) (q (w 0x904097869e8f07 0x1ab46288cdb02ae 0x15825b8c06b0e2a 0x1e7c5e685010266) (w 0x1de45d087a716e2 0x17fc2a084e1021e 0x240c22787830c1e 0x23fc47c882b188e))) (q (q (w 0x287c31e4783920a 0x152421a8904943f 0x2dc61d38c58886b 0x16ec3128cff0735) (w 0x2d644824bdd850a 0x3345514d338a92 0xe9c0d2841f0832 0x43c08488db110a)) (q (w 0x20b409a878d01ee 0x1ac21b84e11202 0x2dc468288c09a6b 0x107a682c901105a) (w 0x341446d8783064e 0x311c481806b190a 0xd7467a4783920a 0x20b45b888db050a)))))))) (q (q (q (q (q (q (q (w 0x34a267ac9091202 0x18ac13f87410e2a 0x18f432586470cee 0x230430883370f06) (w 0x32142b9866919ea 0x34d448385cd1212 0x15244828c471206 0x1ac47f88f91056)) (q (w 0x10d447b8d3311fa 0x1a4213fc90f10ca 0x2e6221ac36706d2 0x1e0e11f83370c1a) (w 0x321627384e91369 0x56a38fc6050e3d 0x1cf267ac05f020a 0x2c242df8d058dfe))) (q (q (w 0x27fc2284d29850a 0x55468581350262 0x2764356899d0b7a 0x27fe142878b0f2a) (w 0x2dca64ac2431929 0x8cc35f4d33874e 0x34041518d358b2e 0x1f2c3e3871514ce)) (q (w 0x11443b2877a9a6f 0x34dc2dd85bd0c4e 0x27fc52985530a86 0xd042bd8109050a) (w 0x32545be892503b2 0x4244b3894310aa 0x31fc4ca49ff8af6 0x34e64ec8d378b76)))) (q (q (q (w 0x18944ca8cff0815 0x90c1ae8be89a77 0x1d5469d85ba9a7b 0x2bf4385870f13b2) (w 0x34ee1a082850af6 0x1f6c3c484d30c7d 0x18ac09689d90d3e 0x313c6858155133a)) (q (w 0x10d41f386c08c7f 0x19456f839f0742 0x2764354899d054e 0xa1436f86e513aa) (w 0x8cc2ca863f0682 0x21540ec83411a76 0x159408489671286 0x27fc21d843d0af6))) (q (q (w 0x23ca31fc52108be 0x72c2b949ff9a66 0x27fc4bb813502aa 0x1f2c50886ad16f6) (w 0x2dec31c89c89a67 0x16ec5be82431a7a 0xa1431f89251a66 0x16c42bd85e30a42)) (q (w 0x163c14b8c070212 0x18fe550837e8c73 0x90c64a864f0c9a 0x24944ff897696fb) (w 0x2c5c3558cfb14a6 0x91469a4c958212 0x13ec5fc85430c9a 0x2ed2699c4370212))))) (q (q (q (q (w 0x27fc4bb8d3580d6 0x1e543568cfb124a 0x2df464a87c11a66 0x26342e98955086e) (w 0x259c4a188550c72 0x34d231ccc070212 0x26242ec89550212 0x2f3264ac9770c72)) (q (w 0x1b7c3cb8d33826a 0x27fc4bb844f192a 0x25542e6898d180e 0x27fe31c89890bb2) (w 0x27fc492834116f1 0x255403585cd131a 0x1c4c31c89890bb2 0x32560358b7893ff))) (q (q (w 0x4c4096824119a1 0xa141ae839f15f6 0x215464a8343065e 0x325603589671286) (w 0x27fa668c5170a21 0x263439f8713192a 0x26242ec89550b9a 0x113c64149ff8c72)) (q (w 0x320c66889769907 0x2cb40ab81cb0256 0x2c5c3b9806b0212 0x26344aa845b13fe) (w 0x18e44c485cd0bb2 0x2b6231ccc0710ae 0x2bd24ffc9a51376 0x31e42cb4ad984c2)))) (q (q (q (w 0x16e431b846698f3 0x1e2c3c889d90dfa 0x15ec2278b8714a6 0x71c0a24637886e) (w 0x14442768c838d0e 0x34ee28b8c958a16 0x262431b8977132a 0x176c4aa898d08b6)) (q (w 0x18e445d85df0baa 0x52c42b8109180e 0x2dbc66b87368c6f 0x1bb61bb86ec8c73) (w 0x1fbc567c375159d 0xa431f4c078dda 0x9341bf463f804e 0x34f63b1845099af))) (q (q (w 0xeac56c4d3f8d22 0x350e3b887569a83 0xdf2373c1e50dcd 0x7542044d459412) (w 0x203a6a4c3e71a8f 0x9a45d146d18da2 0x35362c385c69a97 0x23ea6a7c34118a1)) (q (w 0x5626a8c26704ae 0x1ac6a9c2a9141a 0x2cae1d68b2a9aab 0xeac6abc5db0cd9) (w 0x2c244eb840a9ab3 0x76e0ed81549ab7 0x240a6aec99d15bd 0xe726afc9051a2e)))))) (q (q (q (q (q (w 0x27645ee4d61944a 0x14843354bdd93aa 0x2df60878b7c9ac7 0x35963e1871518a1) (w 0x23f26b3c2491701 0x271c59f85991926 0x1cc2649c2430706 0x2d6e11d8bd916b6)) (q (w 0x53c2b8852510c9 0x1414233846b098a 0x1ee43e087970ee6 0x15ec21b8b870b2e) (w 0x31426b4c44f09c2 0xccc5c24d6b8e22 0x35b60878832970b 0x1a1c34183230c65))) (q (q (w 0x35c621b8b7c9adf 0xcdc6284d73920e 0x35de2e68d169aeb 0x2fa26bcc77f0e65) (w 0x15a45bd4d7b850a 0x2d4446d4d7d821e 0xe7c51681569aff 0x348669082a6945b)) (q (w 0x26942c38b7b120d 0x55c13c86e10b8e 0x107a6c0c35d145a 0x36160ff8d8386aa) (w 0x1a1c34183f50c65 0x36262d885e29b0f 0x16e26c5caeb11b5 0x193c5b747c58f8a)))) (q (q (q (w 0x275453383dd0b32 0x72c385870d0832 0x363609a8d530552 0x27ba6c7c1e50815) (w 0x183431e49ef86ba 0x364e26586429b23 0x23f46cac527165d 0x1d4c4d289be9b2f)) (q (w 0x43c2b488c69b33 0x11c2234d9b86ba 0x14f42a38c70808f 0x367632880c898e3) (w 0x16e26cfc24315d1 0x4841c54da18c9a 0x32b62fe8cac9b47 0x119c2dc89d90ed5))) (q (q (w 0x369e27085009b4b 0x1a8c6d4c6b90119 0x11e02385a49b57 0x15ba6d6c23b0551) (w 0x8b41c74daf8996 0x11dc21985969b63 0x23f42ec8521120e 0x113402e84c508c6)) (q (w 0xa142e689089b67 0x36d65ce82a7120e 0x1734481845b0a21 0x55c483812b026a) (w 0x1c4c4d28b1716f6 0x117c087882d0e1a 0x8c456f4db780d6 0xa1457d8a2d0482))))) (q (q (q (q (w 0x35ca6dcc06b06ba 0xcbc6dc89090b9a 0x1ac6db8db50686 0x43c33588f911fe) (w 0x241c3048c929ae7 0x43c6b988fd165e 0xe9c451886511b6 0x19bc33583b10766)) (q (w 0xeb45224c93921a 0x98c04a8734948b 0xdc02182b88e6b 0x102458981589ae7) (w 0xe0c346837c9b6f 0x36e633a86808d1b 0x36ee19888a91456 0x34ba6dcc5ff1b71))) (q (q (w 0x90c56bc59f15ae 0x23f46b489089b7b 0x24126b4c5df0baa 0x240c6dfc5490a2e) (w 0x367a6e0c90d14a6 0x1a841bd4dc38c12 0x1c344d28a670d43 0x37163048243173a)) (q (w 0x1a441b080fb06f9 0x165a07dc6c10d3a 0x29d46e04dc78c8e 0x15742ad8a2a9b93) (w 0x37362a4890c9b97 0x37462928dcf920a 0x10dc5d54dd38cde 0xcfc0f3840c9757)))) (q (q (q (w 0x19ce2e686729bab 0x3464008821f1265 0x375e2e685870b8e 0x167a6ecc5491209) (w 0x79c5154ddb8c12 0x101c2068d4907ca 0x377e6e988649bbb 0x271448684371bb5)) (q (w 0x378612189ef0e62 0xa146f1c3410545 0x2d765ae87309bcb 0xd741d988f706f6) (w 0x243a6f3c3ad11b6 0x2c442e68459125e 0x19aa6f4c45f105a 0x1dcc2364dd19ba2))) (q (q (w 0x4f42678713089e 0x17436d86c11b6a 0x3840b486990d22 0x20ac47c88ff01ee) (w 0x24246f382310482 0xf9433482971bd2 0x10340e5840707ce 0x37844838dd10682)) (q (w 0xecc47b83ad11b6 0x36d609588651bbe 0x272c09c85111205 0x1aa415380690d3a) (w 0x4ac6da837d0e62 0x116c41588f911fe 0x904142845f105a 0xd743348de70462))))))) (q (q (q (q (q (q (w 0xf9414b8de91212 0x37441a0840707ce 0xeb446d8de1120e 0x21946ef83b311ee) (w 0x3fc60a81e89b6b 0x1b1434e86f91396 0x1dc41be82a700d2 0x1ce439e89a50d52)) (q (w 0xf941f38db5073e 0x23fc203840d07ba 0x904142882b11f2 0x243c1a08de70462) (w 0x241c6f4890906ba 0x23dc1d688db1bc2 0x377c43282970766 0xf9c0708c42982b))) (q (q (w 0xe7c1be82a707ca 0x27544d2870f1612 0x30543a887530eaa 0x379c12082310682) (w 0x241c6f48909050a 0x20ac47c88ff1bc2 0xd741d988f7052e 0x21946ef83ad11b6)) (q (w 0xe6c14c837a982b 0x128c29f877a9887 0xed46ab4db58d02 0x374e1da8dd29ba3) (w 0x21c648685db10e1 0x119a6efc3b50cd9 0x228a644c5971912 0x30564328c151ba6)))) (q (q (q (w 0x219460a8aab11f9 0x37862938acc9ba7 0x379e4328c1511fa 0xeb460a8b5f11f9) (w 0x21945cc824311b6 0x228c6f388f70682 0x174c48389091ba6 0x2d7e60a88fd0bb2)) (q (w 0x365e4328c151b2d 0x34b43988647190d 0x365c483824313de 0x2d7c52288db06ba) (w 0x305447e8865121a 0x24325afcdd31146 0x241a5afcb5f0c12 0x149c5af8c87965e))) (q (q (w 0x2d7e4328c1511fa 0x28443a08c43080d 0x241260ac35d137a 0x16f43228db31442) (w 0x271437f8771054e 0xd041428b5f0d52 0x241c2bd890d0c12 0x311c4814a218bb2)) (q (w 0xe840e58905026a 0x1d5c39e840b1b1e 0xd041428b5f1442 0x16f46d986449887) (w 0x1bfc3b88905054e 0x1cf40f28a670d52 0x192c5848d5b0e72 0xd041428b5f1886))))) (q (q (q (q (w 0x241c2bd890d0c12 0x125c5154c438bb2 0x191433a867700ca 0x1dc451082a70b2e) (w 0x23e447f86a9138a 0xd041428b5f1056 0x241c2bd890d0c12 0x310c1f383e50bb2)) (q (w 0xa9c2288ba49443 0x2b7c34880650ec6 0x2e96142812d026a 0xe7c6adc64b0d01) (w 0x288439e8811174a 0x9141198c4307ca 0x241c304857b1732 0x23e447f845f0bb2))) (q (q (w 0xa145af890d1056 0xf742034a218682 0x16ec3128689174b 0x2764487870f0eaa) (w 0x23f403582a70e16 0x2d7c1a082851442 0x364c66889049887 0x4d448186890c4a)) (q (w 0x2c241cf83dd0256 0x1f7c4878c430c9e 0xa9c385870f13aa 0x288447e845b00d6) (w 0x16c45af882d0682 0x1d542034a21850a 0x9fa621c3410e1e 0x1ac0a581590396)))) (q (q (q (w 0x133c5c4890d16be 0x1d5c37187710c8a 0xa9c1e684cd0eaa 0x1ac47c88ff1886) (w 0x18245af85d311fa 0xd0448685cd120e 0x56213fca211212 0x310e35687151a22)) (q (w 0x31763228c5d08dd 0x1f0c68f85411455 0x3f40ab4d11886e 0xf341cb86911b1f) (w 0x1ab438a82a719b6 0x131c26786c11a22 0xf941f3843718ba 0x1ac304834104fe))) (q (q (w 0x174c2e688fd120e 0x23e447f8a211212 0x9fe5af890d1056 0x288607e810d0d21) (w 0xe5c3608d1182ae 0x310c1538cdb03c2 0xf9c1f286ad0e2a 0x14cc2aa817a9887)) (q (w 0x11344974d979896 0x9142c9890708d6 0x1aa46a78d970d22 0x28840ab86df0dca) (w 0x9f41cb83931212 0x117c14b890d050a 0x310c3ba890f07ce 0x23e44158b5f00d6)))))) (q (q (q (w 0x240a2c9c6eb11fe 0x4ac22684df0a1e 0x11ac27d8dc114a6 0x2d7c086843902ae) (w 0x36ce68b89049b2f 0x2cb409a81e51abd 0x357e5af806b02ae 0x5344818c231b65)) (q (w 0x357c1cf8b5f026a 0x275458b8d97086a 0x164c153870b0e26 0x310c3ca877504fe) (w 0x23e44158b5f00d6 0x133c609459391fe 0x310c3f385930d82 0xf741f283e7121e))) (q (q (w 0x1ac41588f911fe 0x28cc1d0459396be 0x182463c4c13854e 0x15e431284371847) (w 0x24bc2e385c9120e 0x304c13c82851212 0x145c4818459026a 0xa5c486882d0cd6)) (q (w 0x243c5af806b08be 0x9fc2c98c7d120a 0x113c5e6459396be 0x8cc4da492f826a) (w 0x19442824c438c06 0x164e1a0859298f3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6862945488128483205161),(3,8486317514509389709340),(5,14942159955973048942596),(7,1026915284316102803),(9,119860593524869),(13,119860593524883),(14,119860593524899),(15,1008895386771816544),(22,841880227769477501349567528973),(26,15384913344988327419909),(29,574473397570418527482049511557),(35,71335183677961895713243301),(54,9740061028098951421956),(55,9740205143287027277828),(56,9740205152083120300036),(58,55617081717386495296413829),(66,900812294115631236),(67,3300646413296486369713160960711797353442492420),(68,12101501001654193168409),(76,1333126515751460900),(82,14942214005766452543494),(89,842270997658984592),(100,6287740115727709995855576563843076),(115,130869245464505973024653331),(125,419240837358325359305714266051415610802180),(137,124259512541362),(158,10256777031044749778962),(162,86871620378770),(163,117657945956498),(164,117658348609682),(187,207262304419888),(216,94905178124557991190716439),(225,14362566807),(237,10330613546385800347668),(239,1441205211435089949),(250,88521357598816),(270,124825206662251983023669283),(317,1062975419295498403),(319,9187527989679477964841),(321,170428261982233),(324,10847144907794660253730),(328,95668787273890),(329,126455515512999),(330,126455515504802),(334,1333091881000968227),(342,455615435660289574526656888980),(343,767588112586946646435689562162),(347,69218419556783805007446152),(349,70125113957525223174881433),(355,10920688689159931633669),(356,8052849493102017217186781439606790),(357,8523404677778193956936),(372,435807185773713844141019365429),(400,131402915176610),(419,1582186420220897410657437207363590),(432,14647012061241271173124),(438,1878068121399943187),(477,2028404381750012634529708617285636),(486,10920927381589449711621),(504,7600927858112328761478),(528,89070240825411),(533,887298196832829572),(534,109412279795844),(535,950348591616016516),(536,1022406185653944452),(538,1769950940862922756),(543,11953940561512800755716),(547,112163609419908),(548,125357748953220),(549,125358017388676),(552,179226167279687),(553,179227241021511),(554,179227241136199),(556,117661167575174),(557,126457260597382),(558,126458200121478),(569,15385134052159145861155),(573,574474001664461016664517189785),(577,1031449119036588164),(582,14942340130748496445506),(584,986377388634980484),(585,89070240825351),(602,980472087565787576298069237766),(607,114912656949392),(608,1049456374277546118),(614,175926223028265),(617,12396644407632368042000),(621,101167217877155),(622,574471886044213639015920894084),(632,119861130453138),(635,564532698138107373520033136656),(663,186930198388818),(684,96725650673923516201844767),(687,462804623993757530639994776131239581712390),(688,1576312652513886238),(689,106398385283835412284178462),(692,1391665617010106388),(694,425883413369146834369548369936),(706,193520556695584),(710,126459139874978),(712,162730875363336),(713,9187316258374584582185),(724,8707903660212067082409),(729,1765472083938951214),(760,15237560105068705497138),(764,126941712560545388294848554),(788,462830544142487053136747127508755028279312),(790,1648378493627318318),(792,17047609574),(793,16040902830),(794,1144041864204927174),(795,1121524408641626137),(796,423386197889794073),(799,3025504746357750046725),(809,1909593318791725106),(825,1121523316177961144),(830,123322977940647937864851476),(838,119997251088368065889599494),(839,402910274813403923555219794054312712437766),(840,14499438098204019703812),(841,99143944944950097314652168),(842,554629177676250378731163729936),(843,1825580282690812405835944039596036),(844,14794586003383372529668),(845,14794766178158820032578),(846,14610172612439680614406),(847,15089733908562725355524),(848,13135468948546837192740),(849,14351918195407746891782),(850,1607820805260312608),(851,3449141),(852,3481897),(853,3514709),(854,3547417),(855,1860034479020982297),(858,3252489),(859,3350793),(861,3219725),(862,3350797),(863,462802131792665102541336481101433465257988),(864,14462598659850004201478),(865,129660319644891343849947155),(866,14794640053176776130566),(867,127242468005662085500534803),(868,15089787958356128956422),(869,124824616366432827151122451),(870,1062976521022021796),(871,1878068121400131634),(872,1715938534814793778),(873,1945622115810689074),(874,1927607717301207090),(876,3252503),(878,3350807),(881,3449113),(883,3578961113415845879816),(884,8449410519962276364451),(885,3219739),(886,104466155282579),(888,28683330126454147512456834814838538996538088325138),(889,770027721865199003830929530900),(890,8707894651363544965293),(893,3350817),(894,3481929),(895,3481959),(897,3219749),(898,3252517),(903,3449129),(904,2531625),(906,3547433),(907,3219755),(909,17614096474918247351157474233877225490),(911,1603340297994346537),(912,3416365),(914,3481901),(915,3547437),(916,1603350193599430724),(918,2531609),(919,2531629),(922,460566893770470659252225810565),(923,188022797295641),(925,3449143),(928,3547447),(929,3383611),(930,3416379),(932,3547451),(934,193137991266184144307630505990),(935,89070240825423),(940,9150400301163470823544),(941,2629753),(942,1121523315909402808),(944,1603340847750127651),(946,3252551),(947,3285319),(951,3449161),(952,3481969),(953,3514697),(955,14352044320389790793794),(956,14499618272979467206722),(957,14610298737421724516418),(958,24696946767),(959,3514711),(960,186921540288531),(961,56631627194409),(966,3025572286608399564808),(967,3449173),(969,3121461),(971,3383639),(974,3219821),(976,186922480279572),(977,175926223003696),(978,900808995714924616),(980,119696643086572628044152862),(982,774708206148550700),(984,3514721),(985,756693807639068712),(986,139648849559684),(987,1860053722890649650),(989,1878069771338817572),(990,3449189),(991,1715930838434856996),(994,1661888742552256582),(996,1026909785281298532),(998,729668911339962396),(1000,1035916984536039526),(1002,963859390498111574),(1008,810737003167514676),(1009,864780198695960640),(1010,15100805201),(1012,170435509895190),(1013,1116981777828708472),(1014,729666712316706840),(1015,89070240825468),(1016,170428463489046),(1017,8412471988114417819676),(1018,119697676230353639839383581),(1021,124259512262803),(1022,510089633756239082487679156358),(1026,1026913082406707240),(1027,15237560102869279588402),(1029,20804157447),(1030,510089633756252594936701231238),(1034,986391134744920196),(1038,2548021),(1049,34088417411092),(1051,14631403655),(1054,8781695141208057897161),(1056,1612349146651205670),(1077,7121298991500185829529),(1080,9187527989686457704506),(1093,12949965645805820968966),(1108,170159296017521807157260311221817112133638),(1111,119860459012136),(1123,169328347856921),(1136,170428262113321),(1139,14610172621787475607558),(1149,837758600931737658),(1161,10920927381589718278152),(1164,119860459208768),(1173,797232803100295327),(1174,10403119255),(1175,1540287703248609305),(1177,8560320698774136848516),(1179,9187519006128783786116),(1181,1657384041869484077),(1182,30830781559934586322026502),(1184,1333090231465041928),(1186,402907283746100504507686421772908233818116),(1188,1657384041869320233),(1198,131403183644834),(1200,196827951161423),(1227,175926223028269),(1228,175926223003693),(1229,12618969115633971109919),(1230,196819494387759),(1231,1540278906820018201),(1232,8301962670360853979270),(1233,71333670855769177309012108),(1234,3416373),(1235,66524010659860),(1236,1967606679305820904571485447987206),(1237,3088741),(1238,3121273),(1239,68727665008748),(1240,1396163717401821215),(1241,208915598770235),(1242,2150158270771006118228631549427716),(1243,99517747994645),(1244,105565935583377),(1245,3416405),(1246,3547457),(1247,20669964308),(1248,120410953269398),(1249,169328750534692),(1250,3481957),(1251,2924853),(1252,1391671665264181284),(1253,14647012050793696116740),(1254,1582191371073917402547305542893572),(1255,1337604827618082848),(1256,49187358555249879101433845951009718276),(1257,66524816064544),(1258,3383607),(1259,2629943),(1260,3383655),(1261,1607841698397339686),(1262,136904768397481),(1263,869299193835290793),(1264,207262102994982),(1265,3416445),(1266,563009331411771440),(1267,209461327675424),(1268,8707700969090300878988),(1269,7674638256168252833801),(1270,169328750534676),(1271,169331569106985),(1272,101167217917973),(1273,3164318368661698062457567396986896),(1274,544971293200875552),(1275,2531449),(1276,8301962680807086891142),(1277,1387164214124494893),(1278,1387137825644060713),(1279,229252738228249),(1280,8707655931444088512657),(1281,13209264933140575862806),(1282,193140408490553001469529890820),(1283,927846538478362758),(1284,2793781),(1285,3121467),(1286,2433305),(1287,1391626030229389320),(1288,3547445),(1289,1612349146651181097),(1290,1076457628526428294),(1291,3088743),(1292,1071983720276500646),(1293,3449209),(1294,9187541524128665510052),(1295,209464347951152),(1296,14499438098204489588742),(1297,136904701681848),(1298,2089023),(1299,125908175700131),(1300,176475777417238),(1301,2150158270771006118235229424582662),(1302,1844845557902167146504),(1303,8560118009301034098824),(1304,1657464863356452912),(1305,2548009),(1306,1121522215793655977),(1307,136904701681880),(1308,8449514108801221181593),(1309,833265447134494760),(1310,833265447134036008),(1311,1121522214787023001),(1312,833258850064728128),(1313,833258850064728116),(1314,1121523864054440089),(1315,8412530542063915925548),(1316,66525956964372),(1317,2629941),(1318,3407993),(1319,2924665),(1320,7121258459103539544200),(1321,186922815750164),(1322,828761849185116307),(1323,101167217713299),(1324,1121506820483260569),(1325,70126110225834137407783044),(1326,1121506820281933977),(1327,17114341563),(1328,101167217803427),(1329,1148524020402372762),(1330,828761849185247395),(1331,3416421),(1332,3023205),(1333,30528955942419845527969828),(1334,7600927850414539522182),(1335,136902688022697),(1336,1031448570488528965),(1337,515038975655849944966147219596),(1338,2924885),(1339,170428463489062),(1340,1391667816771911716),(1341,30528992813381748808515604),(1342,139654017278130),(1343,574469467638996418572978274436),(1344,1607814207385141268),(1345,9187491964736656031880),(1346,1697913691146059812),(1347,169328347742228),(1348,7600927850414807957638),(1349,66524815949856),(1350,8523368657784919367830),(1351,1441187618846277664),(1352,3088681),(1353,136904768676041),(1354,99517413482644),(1355,1144051206966386752),(1356,66524010545172),(1357,1062977070912282820),(1358,62266579594166224563601542),(1359,9187518998432269516950),(1360,169880049975316),(1361,9408767325230800699526),(1362,77076621928286872113643654),(1363,1013428677173125280),(1364,6085460710890110692861538700902412),(1365,136902687924377),(1366,62266210636771150550663302),(1367,255045572327589054522597621764),(1368,869299194036609193),(1369,1697916439925129252),(1370,68009493651589786521206920),(1371,842270998464323738),(1372,842270998262964381),(1373,58337054131054968615149713),(1374,123158188236864),(1375,9408767324131020636294),(1376,1121523864054538393),(1377,7010605009111549714582),(1378,1414197357566189594),(1379,196270073970736),(1380,1062977070777532579),(1381,1040449725517078678),(1382,136903694753945),(1383,104466155413667),(1384,725165861937872960),(1385,196266382737444),(1386,3726683693039764258852),(1387,4612172462717044957220),(1388,842274297536159913),(1389,1477220814650114065),(1390,188022797295638),(1391,193138595101796555179694358532),(1392,23576378033474275484352518),(1393,1400667318371532822),(1394,1657384043010195473),(1395,1657384043010334737),(1396,1603340847884836900),(1397,136903694753973),(1398,7600855791170697281670),(1399,70126147051758942621581445),(1400,75264081708551676410003589),(1401,68727665008741),(1402,102816686710948),(1403,169328347742233),(1404,66524010659876),(1405,1333122117302255624),(1406,1333122117772058660),(1407,14021128846213328445476),(1408,69823915520289693616095396),(1409,8120606740),(1410,881488572200419183259267137589),(1411,68723839295533),(1412,1396172513494843433),(1413,1040457422434017446),(1414,1333157301674344456),(1415,7464738892633390684180597363474480),(1416,1121523316177952921),(1417,2629913),(1418,8560320698774203957381),(1419,3514649),(1420,3088665),(1421,544953148775776276),(1422,4464440851152175808532),(1423,12483649703),(1424,8264956585624875040796),(1425,8707786537483153735837),(1426,1477236208014245896),(1427,1531268957846544409),(1428,8707903660214080315556),(1429,136904298635417),(1430,10330505466592283009044),(1431,136904567357641),(1432,10330613570576129957913),(1433,136903627645081),(1434,1531279404482240532),(1435,175926222856224),(1436,13135613059884407619604),(1437,1603338098971090980),(1438,10330613566177009647636),(1439,1603340847750389796),(1440,1603340847884836937),(1441,2924841),(1442,1603336997580415012),(1443,29319144656570032031342617),(1444,3800322045598761295880),(1445,8707894651364148805773),(1446,1031423832416952468),(1447,1031430429688086697),(1448,136904768495797),(1449,3456996634984509782043203462729567302842368004),(1450,1697916440059617316),(1451,2547833),(1452,128108205777056),(1453,463899901898891305),(1454,1391668914068725796),(1455,136901680381976),(1456,2433145),(1457,1261061224058265608),(1458,136904701575369),(1459,1445712109395918889),(1460,66524815925280),(1461,208915598884965),(1462,13208332681419566948390),(1463,1396163717401821209),(1464,631424683268742803478510043270),(1465,136904298913976),(1466,1477234008990973960),(1467,1612345298226036777),(1468,1333122117772058632),(1469,1387164214124421140),(1470,454900949316870169),(1471,8769879642893339827693694236017632649419973246980),(1472,20669964324),(1473,3210026235240055570457),(1474,3984960646212581957673),(1475,3984951637365536399380),(1476,193138594917351632440735694852),(1477,1261037034869563400),(1478,66524815892512),(1479,7932901677101242024083),(1480,68727597735995),(1481,12101501001654192971784),(1482,2302073),(1483,170427859386390),(1484,3984960646211441074212),(1485,2398292919958219440136),(1486,10920927384338698674184),(1487,102816485245076),(1488,15053020595190753755202),(1489,869294245227561108),(1490,175934678769712),(1491,136904701313193),(1492,1121495824360308884),(1493,30528845325013496984313926),(1494,31133308234820811571667012),(1495,127007687327907),(1496,1261021640901419016),(1497,3088753),(1498,1261055726097432584),(1499,1396149972701159471),(1500,14351864145614343290884),(1501,779209057466744977),(1502,842261101785809043),(1503,68311208692245968312369315),(1504,1117012568181407864),(1505,6899875012220888047756),(1506,66526023950356),(1507,8120606756),(1508,9408884439714182324393),(1509,1657384043010400304),(1510,188022327394326),(1511,62870636635070971071570060),(1512,10000212021),(1513,3088727),(1514,1148531167630327942),(1515,66524010618921),(1516,169328347815977),(1517,1026913077574344741),(1518,15238159079420495020073),(1519,11438129874453697806377),(1520,544964695325777961),(1521,7600918841564809265286),(1522,8560329707622390669481),(1523,972895731106128019),(1524,16020112000496532172603412),(1525,1040450275608510665),(1526,66527231909929),(1527,869291496448458905),(1528,1396256078056275993),(1529,106114684551231),(1530,6383294111765882896529),(1531,1396172513494868009),(1532,13135613059884743163924),(1533,12752158772),(1534,614076597166918515468591693976),(1535,7969822190145161560087),(1536,869299743993495686),(1537,1040450275608436886),(1538,972895730300870809),(1539,7010605016258240872572),(1540,69823436044572959950012552),(1541,8707908163811694452905),(1542,10662569380665836568582),(1543,130854770163776),(1544,17113669695),(1545,2287612460464636870664),(1546,1950094376940511273),(1547,106115422715932),(1548,140203706032315),(1549,8120606749),(1550,66524010659865),(1551,65289410679062857581273236),(1552,1441187619047579689),(1553,4612181469918313087024),(1554,8781695141207386808521),(1555,436889300391763993),(1556,33249039036541765786271769),(1557,2251510887994791519974630409420804),(1558,118761685434439),(1559,101167217746067),(1560,67706635115478962431623264),(1561,10330361346455935025169),(1562,1441187618107891729),(1563,815239504021520517),(1564,1481701871268823048),(1565,815249948643721340),(1566,136904701567177),(1567,1121464483781984328),(1568,118761685827607),(1569,1393944954803470532306562123364968728857985028),(1570,13135108660576446341156),(1571,136904298913952),(1572,911234489611508778457467584558),(1573,15237235799160787206163),(1574,10920657160113913798661),(1575,46524562043843129727308233542983647236),(1576,10920801280799883427865),(1577,1441187617638129681),(1578,1925037415161700653650684659955379986012549484902787285010),(1579,1400648624526098452),(1580,77076621928286872986189958),(1581,15532987271907929530436),(1582,3984857048028190998536),(1583,136904567349449),(1584,252563344724350988826827685894),(1585,6267479993881059077077849547636742),(1586,202326180470832),(1587,1837526928593633346),(1588,1603336999258365988),(1589,16040902833),(1590,233662260805680),(1591,17614096554156082120614526842931658758),(1592,262472607657615615249537474566),(1593,1144041314314805449),(1594,8560320698774204096645),(1595,1121526065091354788),(1596,1540278906014556182),(1597,2810137),(1598,3578997148810740047897),(1599,2089071),(1600,13134568224772871004201),(1601,140197934325906),(1602,2150150844642001512495152994762756),(1603,9187451436740270391354),(1604,32644723813294625893433412),(1605,2941237),(1606,169878909075488),(1607,153933305774087),(1608,9187527992980495990848),(1609,1121515067424587834),(1610,1148536666665304216),(1611,176475173437476),(1612,869295894763405457),(1613,105564995911839),(1614,59156649995001022158925768255099707428),(1615,8707903660214080610505),(1616,195720251220004),(1617,810733155279609988),(1618,8781690634858913144998),(1619,169328750534681),(1620,136904567431369),(1621,6051198665896525602885),(1622,14610312254268725903426),(1623,8707908163811694518445),(1624,828761848849531013),(1625,1116992225403764856),(1626,118790096313830843238334500),(1627,628905579811958223145068118032),(1628,227057338966075),(1629,973123633484091252228661723156),(1630,1947304459941199242945950717706246),(1631,815249400096071827),(1632,1396176911541354543),(1633,55617266198335830102474780),(1634,1396172513494917161),(1635,69217681669002059599462444),(1636,1441187618846138393),(1637,1333162799232499748),(1638,22817562644),(1639,801729803912790148),(1640,1121520016703406230),(1641,1031425481885515820),(1642,3448953),(1643,11363649242107861958661),(1644,175926223003689),(1645,1333091880732483592),(1646,24696709168),(1647,74960485181075215837495444),(1648,153933775577095),(1649,1612345296145399843),(1650,59243748473242993550229637),(1651,8264956587270854148140),(1652,151100326310065394000640701755082638671876),(1653,6678451024144356253720),(1654,1333091880732508165),(1655,584373592600742293711931859101),(1656,10330469437794794242065),(1657,4464395810208502456340),(1658,10330361346456203501573),(1659,77078208519438738671583400),(1660,2150158270771006118239079124484100),(1661,10330505479787026554905),(1662,105564659392553),(1663,17114710079),(1664,1878056572702326789),(1665,1031425481885761709),(1666,2941239),(1667,106115624075313),(1668,647231),(1669,10330361344806667583505),(1670,10920675176161690656776),(1671,28683330126454147512456834814838538996538088325143),(1672,973105498120805273975304290310),(1673,14631403644),(1674,10469998689),(1675,136904768757975),(1676,8560329705973257404578),(1677,13134644785966536302633),(1678,17614319712659435622169271163013873668),(1679,1603340848153272388),(1680,89467631815305588562509832),(1681,68727597793339),(1682,10330325317109160247304),(1683,111234678898645480428142638),(1684,4058747605464788647977),(1685,4612235516959112183844),(1686,4612235513110821486633),(1687,196271215165548),(1688,233653469315120),(1689,188022327394329),(1690,10330568534579856220180),(1691,1612356843232575526),(1692,1860054822737952806),(1693,9408960997608574730392),(1694,215510050996295),(1695,212947450041573385342862540804),(1696,1121499123700572329),(1697,3023169),(1698,187470289715220),(1699,1441205211435089951),(1700,175928370536479),(1701,1031430429688012948),(1702,1044962122512515238),(1703,10920801290145732263961),(1704,6863004039872313966650),(1705,14508622630536774728990728),(1706,22064667280065436634521622),(1707,136904567095465),(1708,136904567070889),(1709,208915598770227),(1710,59485042142223985623039405525993390084),(1712,170441415475222),(1713,136904768757961),(1714,13171304057792448725017),(1715,169331569106989),(1716,5050896939376513226056997024751674),(1717,11400416626716331769881),(1718,34088417435670),(1719,2089190),(1720,454903698095939609),(1721,8560118005452541960325),(1722,10920801279150615986201),(1723,1121523316178034903),(1724,2810165),(1725,31131795435154886860505108),(1726,3726679199885497278489),(1727,9187523489936261464116),(1728,315820421977386816288866562474631063830536),(1729,869295894494970001),(1730,869295894494945425),(1731,17114644673),(1732,1049464070926041191),(1733,9187451432342223536180),(1734,32071357629103744413699424538352361480),(1735,1261021641035636744),(1736,1657385142790258733),(1737,1657385142522028080),(1738,136904567234713),(1740,21542379540),(1741,53332152852505),(1742,6287752498755027936497998284062724),(1743,13134568225872584024105),(1744,1612349146651058246),(1745,828761849185149081),(1746,33249260510078235318992964),(1747,188022797295686),(1748,14315015690164528848900),(1749,1582216129874555527191914881269764),(1750,10920711208807604494344),(1751,1585320401457192992),(1752,99517748903973),(1754,980563363679120083354257047618),(1755,2398355970353002627080),(1756,25502392427),(1757,517249968732870609721648218416341248507910),(1758,4612172462717044957225),(1759,9187455948036479361082),(1761,13134644787066249322537),(1762,4612140911130032021512),(1763,1603349094557589572),(1764,107905816856537739483889684),(1765,17614238573116594006839822204813836294),(1766,12483043386),(1767,15033909306),(1768,136904566972569),(1770,1441205211434917905),(1771,9187519006128784064680),(1772,123157785583674),(1773,1603350193599184932),(1774,53171270007002193323556708665327484934),(1775,136904768299161),(1776,136902688120985),(1777,1333101226581344292),(1778,1333122118912909348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f413f8d631b9d 0xdcc47d427f8b26 0x193c2de459386e2 0x1e6c3a086ff073e) (w 0x34142de4d5f8f3e 0x1414328864d073e 0x357e09a844f1abe 0x357c4818dbf1219)) (q (w 0x23da6cbcb5f050a 0x365c649c27f1926 0x36fc6494d9791fa 0x321a649c903121a) (w 0xe7c39c8a671b86 0x2d7c4868903026a 0x321e1ae8d97050a 0x36ce5bd89c71b85))) (q (q (w 0x43c6d98c5f120d 0x321c6cb8b5f121a 0x321e13f88f71b16 0x365c64385211bb1) (w 0x174c2954c87921a 0x24240a5866d15d6 0xd7446d83a7190e 0x2d7c27e827f11ee)) (q (w 0x10dc4f8878c9b17 0x288c47e890700d6 0x2d7c09a8d8b0eba 0x19441ad8c871212) (w 0x23dc1ae88db074e 0x2dcc6e7475d84fe 0x23dc1d3875d1206 0x1d761ae88db04fe)))) (q (q (q (w 0x19ac6b8852111f9 0x324c5af8d7d120a 0x362e14d815693e3 0x23f422c806b1b01) (w 0x241c2a489051952 0x2434416810f13e2 0x4d427e8c871212 0x141a4f8cb5f1926)) (q (w 0x9f44e645078f2e 0x27c46bf4d818502 0x32f24f8c27f11ee 0xa0413e8b7f020a) (w 0x2dfe1cf815702b2 0x11ba6bfc73d0dca 0x35fc37e8d97886e 0x1d7441588f911fe))) (q (q (w 0x2d7c649806b026a 0x173448385d311fa 0x3734643890913e2 0x10dc62e4d7f84fe) (w 0x174c47e8b5f00d6 0x27c42e689070c12 0x31764868c871212 0x36ce0ac81ad16dd)) (q (w 0x36fe09a86ad0e82 0x35fc6df87751b2d 0x1ac3ae8c5d0686 0x174c47e8b5f1926) (w 0x24244f885cd120e 0x10dc47e4c5d990e 0x27c42e689070ba6 0x27e26bfcc871212))))) (q (q (q (q (w 0x107c48789f987ea 0x236c54483a7082e 0x167c11f82431182 0x240441681a71afe) (w 0x27c42e689070c12 0x24144868c871212 0x1f0c13f88f71b9a 0x365e3d385609203)) (q (w 0x140c2988dc18ef2 0x18242cb8d1f0c9a 0x1e7c3e189011afe 0x324c09a88f911fe) (w 0x24342e6890716be 0x23f462e84c71b9a 0x321c48489f10ba6 0x1d046df8b7e9203))) (q (q (w 0x317426789010d5a 0x9fc41588f911fe 0x23f403581350eba 0x321c48489f10ba6) (w 0x9fe6e68b5f1926 0x1c4c4ea8b171b65 0x5623aec1350e16 0x22a2480c131035a)) (q (w 0x241a454c3450c1e 0x27742ed88711ad2 0x231a4f8c27f1146 0x4d41ae810f141e) (w 0xe2c1b98d50941f 0x228c1d880f70722 0x80c20f4b7f84fe 0x24245a088fc98bb)))) (q (q (q (w 0x228c2ea88710bbe 0x176c483887184fe 0x2f561aa8bd49213 0x2d7c50789f111b5) (w 0x177c22d4c879b9e 0x145c69d866b0baa 0x321c481890f1927 0x2d7c0a5882d1b9e)) (q (w 0x2812643c27f1146 0x55459381e108c2 0x1e5c58b86ab179a 0xf941f3872b0e66) (w 0x43c6b688c70c7e 0x13844f888db06ba 0x23fc6498903026a 0x228c5af814b105a))) (q (q (w 0x103231fcc8704fe 0x18fc6ec482d83ca 0x181c340463f921a 0x242445149f18cea) (w 0x1cc44e2866d04fe 0x228c1d88b5f118e 0xd7431f88f704fe 0x21c421b8dc89213)) (q (w 0x177c48388fd16fe 0x236c57589dd0bb6 0x228c31f88f71212 0xdf213fc90f04fe) (w 0x53e0a78151191a 0x16ea31fca170b7d 0x21c658482850c9e 0x242606180bf0add)))))) (q (q (q (q (q (w 0x2fba5afcdc70d01 0x30c3224b7f83f6 0xd745f84c878182 0x2c2c190883c97e3) (w 0x7bc05a4c8d8b0e 0x35a609f81669aa3 0x167a6a8c1ff1aa1 0x92457c4d7f8486)) (q (w 0x36fe11c89ca9b67 0x1a446e4c0ff06f9 0x373e11c824d06c2 0x16ea6e9c43709f5) (w 0x242a181c30305fe 0x10326ecc27f13ee 0x37a60ee8de7868a 0x4541ae8dd906f9))) (q (q (w 0x18bc1fa86849bb3 0x37b64d585989bd7 0xe0a6f7cb610545 0x4541be4df1822a) (w 0x15f468e4df386ba 0xace13c82b29a3b 0x19926d9c35d1b65 0x37de3278df59bda)) (q (w 0x165435f84e309f5 0x13ec32685968b2b 0x9246fb8af89bf3 0x180c3404af98c2e) (w 0x362c1cf46038cea 0x357e1428d5e9b17 0x144c28585190289 0x74217842d0faa)))) (q (q (q (w 0x27026fdc8370036 0x12443ea842d00ae 0xdcc1d28a549383 0x298612f8a6094ab) (w 0x8aa5a5c4b11695 0x2bb218fc31b063e 0x10b42e341bd837a 0x2bb62c3826b04b2)) (q (w 0x28ac0bc867b078d 0x2ba26fec6c50dde 0x182443b4dff8c12 0x10541928d509c03) (w 0x112e256844a9c07 0x381609282671751 0x1f54532c37114c9 0x1ed2703cc2f1c0a))) (q (q (w 0xaf2704c25704ce 0x17ec3204e0b84d6 0x383e11a89ca9c1b 0x38463048d2f1bfd) (w 0x384e1b9811d0719 0x107a3e2c7c50c75 0x27e65ea841713f2 0x1a0a047c08f0335)) (q (w 0x9241c04bd58b82 0x9245408ae89c2b 0x18cc3414a818c1a 0x38663bf87c09c2f) (w 0x107c20b83f51aa1 0x189c16285f89c37 0x1b563bf86d48bf3 0x38642cd4e1d8a0a))))) (q (q (q (q (w 0x387e2bd8437125e 0x68a710c57b16d9 0x161c14a4e238302 0x11415e85ab0626) (w 0x35ce00880371ae6 0x105c20c834d1aa1 0x2cee1248b3a9c4b 0x1162713c6590a15)) (q (w 0x161c31a445980b6 0x165611c85949c53 0x27a26a6c5d11a99 0x177457749e9812e) (w 0x1d6131807495df 0x1e5c4ec8da10a09 0x31c06286409b43 0x36862278da09c57))) (q (q (w 0x1ed26dec6091b79 0xeac6178a651c0a 0x7400d87b49c5b 0x5240b74e2f92da) (w 0x119a718c0a900fa 0x4d40ed4e338996 0x20ce1ef883283b7 0x2b561ae824315a9)) (q (w 0x189c23384c71909 0x1e5c6d087730a0a 0x321622787b90f82 0x368609182670719) (w 0x2bc415e83130529 0x3dc0b6429580ee 0x11ac27d812b00ba 0x1e5c3b986ab0a0a)))) (q (q (q (w 0x10dc2cd87b90f82 0x2bc622784e10af6 0x1b4a388c71106f5 0x38de5b78e358e82) (w 0xd740878c57073d 0x25b40098e2e98af 0xf840f3869c9c5f 0x1ed271cc407081a)) (q (w 0x6940cf80950302 0x242e13f890a9c77 0x117222dc05b08b5 0x16c260445d80b6) (w 0x164e1b785928983 0x33aa4b2c9651781 0x2a40594bc18242 0x24f6029893c8167))) (q (q (w 0x32fa64fc587193d 0xd4403a4cbf86e6 0x312e1b48c4a80eb 0x2bb2646c5cf1919) (w 0x2bbc01d4aed8ba2 0x27ce44789f28077 0x1cd2577c96b196d 0x109c6ce47358022)) (q (w 0x33ae0288d80996f 0x26a26c0c4bb1b95 0x12f467449a986ba 0x157e25d855e99d3) (w 0x17226cec3451b75 0x312a6ddc05900b6 0x8fc5354c4b81fa 0x372e055863294d7))))))) (q (q (q (q (q (q (w 0x14ea71ec6550b49 0x26dc2cd4e3f830a 0x26de3ca87c309f6 0xa145bd8c8b0b79) (w 0x1d043e14c8b8af6 0x273e4e782a69c83 0xdd42c58255177d 0x2e7c547890c977f)) (q (w 0xa9c3a880f702a6 0x90c479822d0682 0x15ec69c870b1bc6 0x26242e9898d050a) (w 0x1bfc69b41539952 0x15ec1b28b090e7a 0x13642bb4d37850a 0x301c1fc8abf1342))) (q (q (w 0x2e7c42b8969024a 0x390c31b889a9c87 0xf7c69b4e438a42 0x23cc46b8e43121a) (w 0x378c5bd822d047e 0x54c69c870b0e56 0x263445d857b050a 0x32a42e985df1312)) (q (w 0x3f40e88cea82a7 0x133c56f815702b2 0x1dac153846f0502 0x10dc03586df0e16) (w 0x1aa44c4827d079a 0x1cf44ea8cf71826 0x357c5b7898d0682 0x259c4a1829700d6)))) (q (q (q (w 0x25dc09a845912aa 0x1dfc497898c879b 0x22ec39f89dd0baa 0x25541ef83cd16de) (w 0xd944bb8b2b10f6 0x49461d8388879b 0x18dc44d8e130722 0xe2236fc3a70cda)) (q (w 0x2cfa334c36f0cd2 0x8fc489860d1686 0xccc4c68cf71312 0x25dc45d806b1abe) (w 0x2d0e492845912aa 0xeac4ee86690cdd 0x24941e6890b1686 0x2cac43d865d0dbe))) (q (q (w 0x95c61787ee8cd3 0x19a45a183ab04ce 0x19a631b889b0802 0x34de12d826d0fdd) (w 0x7841ee8ceb1825 0x9b46a98c0703a2 0x4345cf889b045a 0x1e3407b80fd0212)) (q (w 0xd0467b8989086e 0x22ec0358d5f131a 0x13844b389431a82 0x25dc09a845912aa) (w 0xf3632e83cd1216 0x235c33489dd1685 0x19aa1e6c401079a 0x304a0a9c52102a6))))) (q (q (q (q (w 0x116c14285110256 0x2f5464a4669931a 0x1ac1a08a250cd2 0x345c64985171176) (w 0x215c0a98955079a 0x1d7465e41538296 0x354c1b282a90502 0x2dc486806b1826)) (q (w 0x2a8c1f988bb026a 0x10644fc832707ba 0x255444d8203083e 0x148411689770c6e) (w 0x2bac36f8b730cda 0x15940a98925074e 0x215c4b3885512d2 0x299470287ee82a7))) (q (q (w 0x1a2c4ca43cd985e 0x31f461483dd0c4a 0x25da334c34103ca 0x288c5b9898d1abe) (w 0x23cc1db8d711312 0x1b7e14b814b02a6 0x2b7c3b184cf0d25 0x5640868a21026a)) (q (w 0x9f4371876f02b6 0x273c3aa82850502 0x1a4e1a0806b0816 0x260420086df1329) (w 0x7a2334c9550cd2 0x293c64046df981a 0x8c44e5475d8af6 0x13b45f349698482)))) (q (q (q (w 0xc540698be293f3 0x2d0e02a841f0832 0xbc25f1c18507a9 0x1940ac4be785a2) (w 0xe3a606c1e3180f 0xd7c70a4c2984be 0x33de21b8df8992b 0x29aa69cc2cf05e1)) (q (w 0xfbc1eb4a6b886e 0x354e1f983d287af 0x3142721c22d0721 0x3402548c6671522) (w 0x16541bf4e45821a 0xdfa2cac10f19ae 0x17742234e479bee 0x61440a8ab69c93))) (q (q (w 0x4460888360956f 0x33b2725c36f0715 0x12f436086910682 0x393e1d58ba69c9b) (w 0x39462038a4b13dd 0x394e28f852708b1 0x2c2272ac80d07fd 0x3952720c35d1c82)) (q (w 0x187c00e4e55862a 0x4455b801c9caf 0x25c00e4e59802e 0x396e00b8011156e) (w 0x2dba72ec3411ca1 0x394448e4e5f86ba 0x39464bd88b311d6 0x39863a989a51701)))))) (q (q (q (q (q (w 0x2282731c3411165 0x395c17b4e658682 0x174c22e4e6784ba 0x370a734c47f08ee) (w 0x248446e891f1c82 0x2d565aa86609243 0x198440189bd0999 0x261c30489909c83)) (q (w 0x90c720891e9cd7 0xe840d58e4c9cdb 0x21c44ce828506d2 0x27544ec87151612) (w 0x15ec4fa87f71006 0x23b446e88ef0cc2 0xf74736882711be 0x39be3ad84069cdb))) (q (q (w 0x39b61ee8e6d114a 0x2ab2738c22d0b31 0x2ab600b8bc306a2 0x200a5dfc28b177d) (w 0x1d4a739c663182a 0x6923ddc4cd0f76 0x354c4ca4e7581ee 0x1a443c284d29cef)) (q (w 0xaa426289ea9cf3 0xbc42fd822d0c8a 0x15e411549eb85ea 0x39ee151859904f2) (w 0x22ea73ec58b0455 0xf746a989251c82 0xf4c72d83fb155a 0x39fe4ca837505a6)))) (q (q (q (w 0x28ce57e8a3317ed 0x2d1a604c51b1811 0x218c47188eb086e 0x25ec63e88b4968f) (w 0x2452740c87712a2 0x72741c8671ae2 0x2adc73384490966 0x396c16980170022)) (q (w 0xd6418a8ace9d0b 0xbd44068e8501b6 0xb4c17b8255002e 0x35f44c04e859cb6) (w 0x3a1e45d8d6310f6 0x10cc27d8a0916f5 0x149c0b48e6901ee 0x13841ec81c31d0e))) (q (q (w 0x25dc06b80d301b6 0x171c18b845706b2 0xdd474285d30b8a 0xbd44068225043e) (w 0x4455b8e671312 0x23cc73f8991002e 0xbdc12a88bb04b6 0x28ca742ce5b05a6)) (q (w 0x28ce4c683d307ba 0xc9c47988bb1d0a 0xbd4116825b04aa 0xb4c72d837505ee) (w 0x3a1e1ee8ace9d0b 0x15e4115827914ed 0x1c344ea8a670b32 0x28ca744c2430e16))))) (q (q (q (q (w 0xa8c13c822b0b16 0xdd41218e871d12 0x193c1cd4e8985a6 0x275453385991d17) (w 0x9e4151870b0e1a 0x2e644c6858b0456 0x25dc226899e9d1b 0x165c2198c0908f2)) (q (w 0x34c06d8cb71d16 0x9e41898359016e 0x259c2c585d30456 0xc9c7468245052e) (w 0x299c385879713aa 0x4d469e499f8e1a 0x2c242de83a1086a 0x267c4c6857b050a))) (q (q (w 0x215438589d513b2 0x3a34122845f1286 0x30244c6499f864e 0x27644db8d5d0866) (w 0x36c2028751137a 0x54417d897706b2 0x32dc1d08adf026a 0x2494193894312ce)) (q (w 0x19402e88f3052e 0x25dc2268d32936f 0x36c6048479196f 0x174c115831306b2) (w 0x54c4c044798b16 0x26346ae8b3d132a 0x1dfc2cb843308f2 0x1cfc53386ff162e)))) (q (q (q (w 0x8444db87390e7a 0x91414b894312ce 0xa9c032805d1d1a 0x2494334899f064e) (w 0x26020a9c37511e6 0x14843568135167a 0x302423f879f12ee 0xd6406980db08f2)) (q (w 0x162c2e9822b0626 0xa140a94479924a 0xa5c23c898d0af6 0x3a1c492866906ea) (w 0x2e7c07b812110f6 0x26241698e8911e6 0x2ae45564153864e 0x203417781531176))) (q (q (w 0x39fc4c885fb06ea 0x396c7338e850896 0x4400b8ab705a6 0x1aa43b889ea82a7) (w 0x265455f8b7b0e62 0x23cc49283411312 0x69407b83d31176 0x5c0088ab71cce)) (q (w 0x54c178825b1786 0x11e61ba82d31cb6 0x174c4aa86a5167d 0x24941a089890b8a) (w 0x1a960e583dd1176 0x19a46be8c0912ed 0x7e4068898110f6 0x7455f89a10952)))))))) (q (q (q (q (q (q (q (w 0x17ec3528a7d0c5e 0x112c73f89911312 0x8b45e188bb1cce 0x96c4798225043e) (w 0x249472d815305e2 0x5c0088ab71d0a 0xdd4169847907a6 0xdd449283411466)) (q (w 0x23cc1168bc31176 0x396c0a982f104b6 0xb4c1ba8e7705a6 0x11e612d88f482a7) (w 0x2a9a224c4490965 0x11242a48e510a42 0x281c55f80db07ba 0xdd423c83d3003a))) (q (q (w 0x4455b8e6704aa 0x396c17a880d064e 0x54c12d82d3002e 0x284473a8b7a8893) (w 0x13c45d744b38f86 0x10cc48a8c090cd3 0x36c2598ddb167e 0xc543dd835901a6)) (q (w 0x641e983dd140e 0xbd4406860904aa 0x5c0088ab71cb6 0xdd41698153045a) (w 0x3a1c3dd42558892 0x249a259ce830893 0x6433446a58892 0x311c3dd8abc8cd3)))) (q (q (q (w 0xf7411681f90cd2 0x12cc5a388dc8cd3 0x19a409481a51342 0xf4c1ee83f9157e) (w 0x17ec1ba80190d4a 0x4455b82d304aa 0x54c116825b002e 0x14842bb44b39cb6)) (q (w 0x13c41ba8bae8cd3 0x5c0088ab70032 0x12cc2e985c708ae 0x1cb40aa44b3844a) (w 0x35441f78ace8d4b 0x29cc1f843ef802e 0x12a4396c41b083e 0x69409482f51cb2))) (q (q (w 0x396c40682f104b6 0x5c008801905a6 0x27541cd43ef87de 0xc9c13c84070ea2) (w 0x28aa3ddc2f10456 0x19dc2a887f10356 0x10243408db90662 0x27543aa880f080e)) (q (w 0x8b41bd872b0d4e 0xf7455f80b70f76 0x5c40288bd07a6 0x22b42c582d306ea) (w 0xd745df881f114e 0x396c7338153114a 0x5c0088ab705a6 0x12ca4cfc3ef177e))))) (q (q (q (q (w 0x16ca259c21f07de 0x18f43488ca10132 0x45c081871514ce 0x2a6440187f90fbe) (w 0x16ce304866119aa 0x11fe29085d308fd 0xd6407b80d70349 0x8ac13c831317d2)) (q (w 0x16cc49184b305e2 0x162c2d883750422 0xd74488882f177e 0xfbc48f899f02a6) (w 0x2adc1698e5b1cce 0x2afa2d9c0170022 0x43c43383d303f2 0x248c1748a99124e))) (q (q (w 0x16cc19382f10966 0x399c0a98375123e 0x4455b82d31cb6 0x16ce4cf83ef002e) (w 0x396c169825505ed 0x27144078afe84ab 0x13324dbc7310d4e 0xdec35387551d0e)) (q (w 0x16ce4cf85b306ba 0x247c1ae8e870f75 0x267c2d9822d0486 0xb4c72d8e6706ea) (w 0x162c00b8011156e 0x278433145b387de 0x311c6048e80933f 0x96c3dd49e189e2)))) (q (q (q (w 0xb4c1e983dd0b16 0x4844f047bb86ea 0x2adc00c8b9f175e 0x96c5df80170022) (w 0xdd416983d307ba 0x28ce2a08ce893c3 0x33b42a8863d0356 0x1c543b883a10816)) (q (w 0x200c3ff89d5137a 0x27844c386610fee 0xf4c1ee87bb06d2 0xc9c42589390422) (w 0xbdc22585fb05e2 0x96c11582790022 0x36c1ba82d30b16 0xd6405b80d701a6))) (q (q (w 0x96c178822b0626 0x396c733837511da 0x5c0088ab705a6 0xfbc5df858b02a6) (w 0x28340ab47bb8b66 0x37e24f0c06b054e 0xa9c38689bb14ce 0x2b3a506c06b086e)) (q (w 0xfbc05580a907fe 0x8ac189835887ff 0xffc23c8a7385e2 0x162c72d82d306ea) (w 0xffe2d983ef177e 0x6ac21184971465 0xe841b48597009e 0x9e4122899f1d16)))))) (q (q (q (q (q (w 0x18f4177822b1cf6 0x299c3b889eb0c8a 0x1ffc0e589d50e2a 0x27d43fb88030ff2) (w 0x18241a082110cc6 0x4b41cc42ef816e 0x1ad44e5843500de 0xe6602687870f0a)) (q (w 0x6ac35a86f703d1 0xda462586c700de 0x1bc0a883a088f3 0x1f7c23c8bb90d62) (w 0xe6426986450fb6 0x102c745859709e6 0x54602689bd0e82 0x1bc272812d0d85))) (q (q (w 0x1ad44e584350e7e 0x134c3c387850732 0x1340a887e70c8a 0x91421e8dda82a3) (w 0x312c37d81e888f3 0x6ac2698ce90f12 0xe84322863d009e 0x1c2c38789d50fbe)) (q (w 0x11e40a889cf054e 0x15042a886090682 0xe6426941518a92 0x1f7c1538ced0c8a) (w 0x1f0c3de89d50e2a 0x18241a081510f72 0x24a20a8c5490aa2 0x54449f893508fe)))) (q (q (q (w 0x34c06d81a501ee 0x9e410f82f101ae 0x152405b82110316 0x96c25988f082a3) (w 0x391467443998b66 0x4b43ef870d0c7a 0x1a4c62d82a70356 0x21e41df806b13c2)) (q (w 0x24fc42889630242 0x3dc21b834111e2 0x13ec3558712892f 0x311c43a806b054e) (w 0x4845d784df09e2 0x15da259c0f70032 0x23ac349c1290a4a 0x69421b84970966))) (q (q (w 0x15442a0854902a2 0xd0410880110032 0x54613c80b70c12 0x125e00880190d25) (w 0x5cc008844b02a1 0x35c733858b05de 0x16cc1f78bbf01b6 0xe64178822b07b2)) (q (w 0x2adc0a9858b05de 0x2afc72d87bb0022 0xffc1ba82d307a6 0x5cc0a84399802e) (w 0x36c22583d905de 0xbdc1158a7301ae 0x399c1ba825b05e2 0x4455b82d31cb6))))) (q (q (q (q (w 0xfbc5df858b002e 0x5460a987bb0b66 0x12ce4c2824311dd 0xdd4115831f0525) (w 0x192c1bd469385a6 0x22843e18a111c22 0x1a4c116825b1bfe 0x26d2349c8b5116e)) (q (w 0xcc67446c78a82 0x37e42a885410c7a 0x312c4dd8a670ee2 0x1fdc3fc87ff03a2) (w 0x22ca4cfc66313ea 0x13c462389e18a92 0x267c45c865b13d7 0x6407b812110be))) (q (q (w 0x207c45381730422 0x90c46e499f916a 0x8b4178880d123e 0xefc09081a493eb) (w 0x23bc3048b989467 0x39d41c14a7d91da 0x24842668753134a 0xc9c53e83dd140e)) (q (w 0x396c7338153159e 0x5c0088ab705a6 0x24867438920954f 0xa141ae87111bc5) (w 0x29f422489850e23 0xbd42fd89210682 0x396c7338153154e 0x5c0088ab705a6)))) (q (q (q (w 0x13344eb8bf68893 0x23b41e983dd1243 0x125c2a48e50930b 0x69405b8e6d11e2) (w 0xf4c1ee8a07157e 0xa5c17883410422 0x396411682f70952 0x54c4fa89850486)) (q (w 0x399c22484b306ea 0x4455b82d31cb6 0x261412188f5002e 0xdd422489f50966) (w 0x2adc1698e5b1cce 0xa4a224c0170022 0x385c72a44978626 0xbc464d83d3062a))) (q (q (w 0x396c1ba844904b6 0x112614b801705a6 0x2f0c17882250d25 0x366420344b385a6) (w 0x22ac33489e0930b 0x22c2334ca671682 0x1e2462384d3170e 0x7940e886c91166)) (q (w 0x1f74205899d0c8a 0xefc33487530f8e 0x2284090838910be 0x8940d280f7130a) (w 0xd6434980b701b6 0xf7424a8375100a 0x22b42598315064e 0x22dc2bd88a5103e))))))) (q (q (q (q (q (q (w 0x11242598a07116a 0xb4c73381531cb2 0x2b3c72d8011156e 0x5f40d04225802e) (w 0x12cc5038225155a 0x396c7338449159e 0x5c0088ab705a6 0x58c094422582a6)) (q (w 0x1ff46a880dd034a 0x4400c8e03064a 0x87c72c82f50952 0x5c40682f104b6) (w 0x4a20b1c2d31cb6 0xfc40ff81a50e5a 0x12a412d863102c6 0x20346a982f505e2))) (q (q (w 0x396c1ba8019044a 0x396400b801105a6 0x58e08788768253 0x4a2112c1b702a9) (w 0x267c2cc432587fe 0x275453381a51d16 0x1fe41938a0704f2 0x198c178822b0fee)) (q (w 0x228440288b904b6 0x162c73388a5116a 0xffe00b80b707ba 0xbc45038a330711) (w 0x2efc1f783d304b6 0x5c1698e5b0252 0x3294471444986ea 0x87c31e8b3f0c4a)))) (q (q (q (w 0x13c45338771045a 0x2ebc3fc87ff05ee 0x23743318e6505de 0x162c00c86090892) (w 0xf6455f83ff07ba 0xfbc2d9832507a6 0xb4c72d8129177e 0xdd400b8011156e)) (q (w 0x1eec48f42ef82a6 0x2adc1698e5b1cce 0x4a41f780170022 0x23c40a889228893) (w 0xffc22483dd05de 0xc941e983d9157e 0x4a45df83ef0b66 0x2adc1698e5b02a6))) (q (q (w 0x5461ba80170022 0x954177ce870731 0xc9609481510892 0x283448a847f1579) (w 0xeb407b832510ce 0x2e7c193827901a6 0xbc41158a730712 0xfbc2c5815304b6)) (q (w 0x112c2fd8375177e 0x2adc1698e5b1cce 0x9542548011002e 0x396409481510892) (w 0xc9417788dc864b 0x16cc1f7844904aa 0x2eba12ac1510252 0x35c1ba801913d6))))) (q (q (q (q (w 0x228412d82f114e6 0xfbc2d9815104aa 0x54c094858b177e 0x4455b82d31cb6) (w 0x29920a8c375002e 0x28446b341538756 0x287212acb3b0f86 0xfc471242ef84b2)) (q (w 0x1a0c4b643259b0a 0x132c56343998986 0xbbe2c482ee87df 0x29921f8ca4f1675) (w 0x2b4c6cf43ff8746 0x271c4e144498486 0xda4096839e8897 0x12ce1d3838888ff))) (q (q (w 0x1de419583390d81 0x16ce19c8a2a8987 0x2d02318c0e1073d 0x19a62bd844f13b6) (w 0x1992349c2430549 0x2e8a396c4371566 0xa141d047bb84c2 0x22de0f386c88ffb)) (q (w 0x2e7a416c3331059 0x1ad434e496d84de 0xf7c0ef498580de 0x267e6a1864283bf) (w 0xe42113c2270521 0x48c1c842918242 0x157e510855e93b7 0x391a088c1110705)))) (q (q (q (w 0x7ec20a49e18486 0x27d6308868093d7 0x272a506cceb073d 0x84c4e64a1d8066) (w 0x28ce2278500939b 0x101c2ac85331b39 0x1d0c4de89e3078e 0x2a9e0cb82f694fb)) (q (w 0x2e0058707049d 0xba2556c1351ad9 0x99c4ed4ab3869e 0x2ae634f8768956f) (w 0x190a55ec1e71bcd 0x113c7194ac78186 0x2d1e0f28b68967b 0x18ea4cfc99f0815))) (q (q (w 0x2c9a5d7cb4114d2 0x325c2064bc3886e 0x1045a584469813 0x325e2758e3e9697) (w 0x692580caed1601 0x329604b82f10086 0x26824e4c9c906f5 0xe6405a49a18732)) (q (w 0x2a961cc8aa4816b 0x2a8a54ec3991539 0xe6455f4aa38732 0x281e1cc8a06957f) (w 0x203200ec3990039 0xe64544480d8732 0x6e1cc801a9513 0x33ba009c3990025)))))) (q (q (q (q (q (w 0xe645b84cef8732 0x31661cc8c5896e3 0x37ea69ec3991aa1 0xe647124d438732) (w 0x6f61cc81bc9aa3 0x395a6c2c3991c35 0xe645364d9f8732 0x2d0e1cc8b4294db)) (q (w 0x542094c3990251 0xe6419241518732 0x31dc13288ce864b 0x10221ccc5fb0c22) (w 0x1dc43204de7944a 0x380e1828a2a9bf7 0x38464bd8d71129d 0x22f270dc43308dd))) (q (q (w 0x2622712c9570bbe 0x38444594e339ae2 0x391e6b888d09c23 0x1dea6e5cdcb0169) (w 0xdea728c9691b72 0x32c10749b7936e 0x6fe0cf81a3037e 0x30b2107c9c70b39)) (q (w 0x343e849c78256 0x13042e24e55802a 0x177c22d44c18b96 0xd046c94e578baa) (w 0x287e50f86809cb3 0x358a72dc07f0169 0x394c3394e678ba6 0x2fc1534e6d9a9a)))) (q (q (q (w 0x130631784c09ceb 0x39de08f81190fd5 0x23226a1c0131a85 0x7e405a4e7b886e) (w 0xf9419884069cff 0x50c03e80b49d03 0x265a0a1c16b02e2 0xf7c4854e83944a)) (q (w 0x3a1e30f89649d0b 0x3392644c4371911 0xecc3364ce5823e 0x8140f980b49d13) (w 0x111c04b81a483e7 0x1efe3df86809d1b 0xf54168817d0169 0x1142d54e8f87a6))) (q (q (w 0x11ac56d806c9d23 0x6c60d88d0e80db 0x2b6e12b82670fd5 0x343e08c811f0fdd) (w 0x1faa714c5cd1c51 0x212749c11b0246 0x7040b380398072 0x15fc63840858152)) (q (w 0x90c2cd8bf90afa 0x2a621b8a671376 0xdea0e0c2331395 0x2f3442141118222) (w 0x3182638c04f00a6 0x25a40884c618972 0x73c0ee869c9d2b 0x5ee0bd86ca9d2f))))) (q (q (q (q (w 0x1f82365c0e112d1 0xccc2064e99823e 0x73c0ee86c89d37 0x15144f88e9b1742) (w 0x97c13987e29d3b 0x6045fa80b49d3f 0x15472d4bf5802a 0x3a86227888c9cb7)) (q (w 0x7a751c0bf0dbd 0x198a752c27304be 0x3a9e56e8bd397a6 0x59a73fc1ed1cfd) (w 0x2d2754c07d03f2 0x47c754816703da 0x1ec44004eab80ee 0x95c13387e29d5b))) (q (q (w 0x47c08c801e9d5f 0x95c133801e9d63 0x3ad619f869c9d67 0x372268dc57b1a35) (w 0x13c26e4ce9506c6 0xafc1154e958a72 0x192c32389c89d6f 0x3ae605d86de9393)) (q (w 0x1ffa0b6c05502d9 0x9c467246fd8dfa 0x10dc54242718886 0x3a7c1c74a858cc2) (w 0x39ee73d88d099cb 0x166a74fc0950349 0x4e46754ebb887a 0x166a75ec39b073a)))) (q (q (q (w 0x9cc00f4ebf845a 0x3b0e06386de9d83 0x171c2e1821f0641 0xc86251859e843f) (w 0x37b255ccab908a5 0x1441d04ded8c8e 0x75445b4ec5809e 0x3b1e1428e20916f)) (q (w 0xe3a138c07904e1 0x33b40374ec984da 0x97c13987ea9d97 0x3aee1228eba9d9b) (w 0x4546cccd990811 0x210614288409d9f 0xa142df89c71405 0x4841d68e4a938f))) (q (q (w 0x3b4e22c8dd69da3 0xe2a522c5d31489 0x3b5e0908ed5875a 0x19ba6d1c36f1b45) (w 0x48c6584ed9875a 0x3b6e0e281869963 0x3b7627084e50279 0xf6276fc36919d5)) (q (w 0xdea76dc3d31db6 0x2f9a770c361046a 0xfbc5a24be78692 0x1e021f7c60d0676) (w 0x2adc3f147818206 0x335a55bca6514ae 0x10f45508ee3822e 0x84c1444aa1822e))))))))) (q (q (q (q (q (q (q (q (w 0x1834265893a8513 0x3b9607b83909277 0x1b0434e8dcf0221 0x373e2e885aa8223) (w 0xa562ed83b50529 0x3b9e1b9811b0719 0x3a0406281cf0221 0xa52774c4070812)) (q (w 0x1d8c22942958022 0x10346e48eb49dd7 0x273275ac9bd1422 0x102453b80c505fe) (w 0xce454549cd880e 0x8d434886c103ce 0x3bb67758bcc8673 0x1e0253cca791701))) (q (q (w 0x1d426a2c1031a8a 0x352409d855d0a0e 0x46c09187b48a0f 0x38244ed87b48abb) (w 0x276e1d48a6514ae 0x48c777c2730721 0x3bce2a489949de3 0x3844e64ef59306)) (q (w 0x37724e6c02f0fe2 0x110c24144c38986 0x120e2ec85af0b4e 0x28d2261cd490985) (w 0x12741904ef7876a 0x108c59388688643 0xd841bd4ef9884e 0x138c272817886c3)))) (q (q (q (w 0xdf42a08cf889c7 0x13943db4cf9934a 0x3bf602f815a9df7 0x33a22d9c9f10b65) (w 0x1adc3c444c98992 0x3c0662889149dff 0x2e564288b9519c1 0x36aa622c4291889)) (q (w 0x10d406440238046 0x9841b987ac9e07 0xeac5d4838b04ce 0x4943d94f0582a6) (w 0x21fc44f8151023a 0x27547228f029e0f 0x30c2784c70b0e1a 0x30c60a983ab1c0a))) (q (q (w 0x1d62785c1250fdd 0x43477e475982a2 0x3c3628d866e9dfb 0x1d6646a87591131) (w 0x226a787c041088d 0x13bc00d4f0b9e16 0x6fc71180f5012e 0x97c56441bf8302)) (q (w 0x3c460f086c09593 0x25ea789c22d15e9 0x96c3d94f15886e 0x1eb278bc89f04da) (w 0x3c5c130825704ce 0x3b961168ee49e2f 0x16e278cc4e11465 0x1de278dc4250852))))) (q (q (q (q (w 0x9841484f1d8aa2 0x136c749838a9e3f 0x3c8e12b87ee9e43 0x10dc3048d2f1bb5) (w 0x162c6d08cce9a5f 0x9b412d87ea9e4b 0x3ca629c83d89e4f 0x7a274cc1191d31)) (q (w 0x1ef46fc4f2b818e 0x10dc340880f0f1e 0x36e467c4f2d8c12 0x27fc21c8cf993c6) (w 0x2a72797c551021e 0x3cc6711819f0126 0x2e7c13687d10302 0x1e0948e55000e))) (q (q (w 0x165a094c06b054d 0x2e7a72ac4230852 0x31942e24f339e0e 0x4747854c6598ee) (w 0x74425a4f0b9136 0x3ca6794865a896b 0x234a79ac1af0dbd 0x1e1b78897000e)) (q (w 0x3c5c71180970035 0x21fc44f8f331e0e 0x3c5c2778e3e91a7 0x13be43f8f3311a6) (w 0x33ac3608f090549 0x388c0e084b49c47 0x7846758c13065a 0x35dc76941c183a2)))) (q (q (q (w 0x1bc77f84d29aef 0x26f45088ee89c47 0x3ba61ae88c69c7f 0x218a783c1d11e21) (w 0x2f0a784c3b50756 0x2cd2788c50f09be 0x1faa504c9bf1412 0x3a8a79bc1a5012a)) (q (w 0x2b644404ea3809a 0x3c7a79cc3a91b46 0x7845454f1f8752 0x208c462856d1b3a) (w 0x198c3fc89e31b72 0x3cf60958bcc9e77 0x3cfe0f083450815 0x3d06091811b0fdd))) (q (q (w 0x10327a1c4350739 0x126c2694f4583ba 0xa9a7a3c63d0c86 0x134028881f0682) (w 0x40c1b1837c9e93 0x89e18c82269e97 0x3a6218cc3a50521 0x17445f24e998242)) (q (w 0x36861d48da097cb 0x373a630c05318c1 0x147423d4dcf8b0e 0x39b61da8e6c88f7) (w 0x2ada755c00d1d55 0xd8c6a24ab78752 0xf361d583cc9a8b 0x35ca002c2970009)))))) (q (q (q (q (q (w 0x19ec2fc4d7384d6 0x38ee0a88e3a8bf3 0x3472042c1c70109 0x2e40114d1d8852) (w 0x3b0e25b8ec28047 0x11ea681c36f1a05 0x18042fc447b8bae 0xa5613582948bf3)) (q (w 0x3c92011c04d0045 0xcac2d9404d8752 0xce612383388b67 0x102420380c51e69) (w 0x295c53287ac9e4b 0xdbc1d48da115b2 0x22c16682e09b43 0x3cda045c4850c26))) (q (q (w 0x3b0c3224f359cee 0x3a4674889329e6f 0x3d36009801d199d 0x8aa079c0f31d29) (w 0x28847834e95859e 0x3d461308b9e9e9f 0x16327a9c8d50eb2 0x166c49c458d8452)) (q (w 0x3c9a7aac4230852 0x99c7914f57977a 0x3d6625186f09e47 0x38d62bd8e351611) (w 0x265a525ca4b1b91 0x31e45b74e619cc2 0x34de69b88d698f3 0x41e0ec81071b31)))) (q (q (q (w 0x31e64ea879718f1 0xa9c116827918c9 0x161c2e6806b1a9e 0x4d463c4c658682) (w 0x186c3038ba098f3 0x3bf407e869e8c0f 0x14fc3034d4f965a 0x24b6496853a8c0f)) (q (w 0x225e4488d5f112d 0xe826ccc5d50cd5 0x193c2ce4f5b8b6e 0x39861248e608b3b) (w 0x1fb25e2cbc509f5 0x2cd27aec015001a 0x3b844e5418f831e 0x45c12383829dc3))) (q (q (w 0x169a7b0cee11ebf 0x12bc7874047808e 0x5408e8f30895f 0x310c2cb4f0f86de) (w 0x310e2a08d1d0b36 0x2a2a798cd1d0b35 0x93c7aa4f63868a 0x367479d8009169a)) (q (w 0x1fe44f18a6706f2 0x43407b85510cc6 0x2e342a086a30e02 0x198c40186ad19c2) (w 0xf9c7b1836f1516 0x235474788988013 0x3a3e1b78f0510a6 0x21fc3768f171e65))))) (q (q (q (q (w 0xe5c6d882a09e67 0xcfc032836f1736 0x3ccc62987550e1e 0x2407b80b71d1e) (w 0x3c147a942a187ba 0x36e43438aee9737 0x2162747c54107ba 0xa847474f058d0e)) (q (w 0x338457042a18aa2 0x204c4de86ad081a 0x2e6c79983c10542 0xf9c1ee800901ee) (w 0x15042a88d9c8013 0x278c6708ccd0543 0x200c3fc86ad1376 0x33860048a8b0cc6))) (q (q (w 0x314e6788b1318a5 0x33860048cf319c1 0x54c6618e051101 0x2e6c3ac8d410756) (w 0x36e42a886289737 0x26ec4f186e30a82 0xd0420687530eaa 0x1e845154c5398a6)) (q (w 0x314c7994cc38a82 0x241ee8ce11736 0x180c2a88a2a8013 0xf9c0044b9b8a82) (w 0xcec004c55507ca 0x30c661888b298a7 0xf9c6d580bd0c89 0x3c143ab877107ca)))) (q (q (q (w 0xafc17082df0056 0x1c841b783dd07a6 0x24c205ec40d0ea6 0x20d449f88a71926) (w 0x33c6343894699c3 0x314c2a886110179 0x18f2004c5550012 0xac16f40bd861e)) (q (w 0x312c39389cb05c2 0x3c72629c8091026 0x314c679c54113e2 0xb842a88daa98a7) (w 0xc30888130e4e 0x5cc15f8c5319e6 0xdbc67883d507a6 0x12d47838f050c22))) (q (q (w 0x7640f081d11e0a 0x2420183dd07ca 0xb7c015808c8007 0x8a432d402b85c2) (w 0x1a141e984f112ba 0x30da25acbe30dda 0x1bb471787b5012e 0x236444e8acf17c6)) (q (w 0xc1ee836f0d0e 0xe00481cb03b2 0x2649888431455 0x1a2a278c273071d) (w 0x3b225f1c3d3063a 0x2f4c6d34c37824a 0xe684800297a7 0xb141618a211985))))))) (q (q (q (q (q (q (w 0x330e0018e8498a7 0x30d65158d9d1869 0x1504678cdb90aa2 0x200c3fc89bd13c6) (w 0x12e46d3895899e7 0x25ac42c8cf29a13 0xf841f18667128e 0xc6618a25121e)) (q (w 0xf8674388d48007 0x3d2445688a719e5 0x23a2661c8030e2a 0x20243cb87371dd2) (w 0x1cda679c8131422 0x1a926d5c72b0f2e 0x1a960878ee9026a 0x30d2004c9590011))) (q (q (w 0x89261ac6770cea 0x203c6784225835a 0x3a162a08cf18eaa 0x13f46388c7b191d) (w 0x342625d8d0898f7 0x1504428896319e1 0x210c4ac8cf09d0f 0xcc67c4cf18a82)) (q (w 0x28444dd8af7178a 0x198c2a888030ff2 0x43c4a3896b10b2 0x3ba43538e8499f3) (w 0x25ac42c83e507ce 0x289400188f5128e 0x211c0f28b948007 0x16147568662972b)))) (q (q (q (w 0x16164b1895b03ca 0x3d32747c23f0545 0x18ca756c8370036 0xf7c4824ec9863a) (w 0x3c762ef8a929e0b 0x3cce25c84bb17a5 0xe51280031329 0x26ae33289ab19ed)) (q (w 0x16ca79dc54912fd 0xe3a2d9c5510a82 0xdbc46a87591eae 0x1f9432047599132) (w 0x184420387570ee2 0x1a0c31287590676 0x3cec44c88531342 0x1f961fc89910006))) (q (q (w 0x15b41308b231a85 0x3a046dc83411986 0x74464b833b0aa2 0x101c193840903c2) (w 0x15040018803137a 0x6822b6c7f913c6 0x16cc46680931346 0x25644988845157e)) (q (w 0x1fe44f183fb0ada 0x72c3fb89d51d8a 0x101c193840903a2 0x15b60018803137a) (w 0x24c59089a3033d 0x16cc55f88cf02a2 0x15b42c289351092 0x275476287f913c6))))) (q (q (q (q (w 0x7940e881cb0fee 0x26f420383270812 0xc3f286631006 0x234c1308a008adb) (w 0x325c19d834111ae 0x15b442b8977157e 0x200c4de8407064e 0x15b600187e50cc6)) (q (w 0x226c444888f0541 0x102420381d10ada 0x27544de89e31d8a 0x198c3fb88030ff2) (w 0x380a2b6c7e50006 0x15b434348d38262 0x101c0e882a08adb 0x26f44f189a38812))) (q (q (w 0x23fc33188030ff2 0x243448588f91056 0x135c756482b8006 0x20fc2ba8c97157e) (w 0xbfc4f980090c52 0x19d41ce839b029a 0x7440f085510c96 0x101c2a086810396)) (q (w 0x1ab44dd89e30812 0x200c3fc89d5137a 0xc3f286630fee 0x28aa4f9c5fb06de) (w 0x15443258675176e 0x150434080b703a2 0x278c55f8409080e 0x24d442489d5137a)))) (q (q (q (w 0x15243fb88030ff2 0xc3f285850cc6 0x16162fd89f3172a 0x325c75684a90ae9) (w 0x7944e947e59342 0x26444bb87e51302 0xc2c288571136 0x1a1c2b683f906de)) (q (w 0x3f40aa456d9056 0x1a0425186f10362 0x1d0c4f186e30a82 0x10243a887530eaa) (w 0x2e3a2c2c6790006 0x2547938cb3023a 0x314c46a82f505e6 0xbf436086eb09c6))) (q (q (w 0x1e3c1e383c5057e 0x19e4404880f0e86 0x2264428893f12c6 0x258c00182a1064e) (w 0xe8217ac851127e 0x154451581b1060a 0x1d0c1e285410bde 0x101c4f2875113aa)) (q (w 0x39f23f2c3650cf2 0x32fc65987eb0516 0xd0445c82610e6a 0x138c62988d50c66) (w 0xafc17e86c10dd6 0x1d0c3c783c7078a 0x17ec3408809101e 0x7843f2832705ea)))))) (q (q (q (q (q (w 0x19e41e080030b0a 0x214449f896306ca 0x7140e388990d06 0x1a0c19183fd034e) (w 0x69e1e0840112ea 0x8642f782db0e35 0x1504340812d05fe 0xe6c1e383c5080e)) (q (w 0x26f44f18283073a 0x200c3fc89d50e86 0x69c0e2c6630fee 0x1a1c1b286790006) (w 0x14cc0bc41a78ada 0x1b24375867d078e 0x53417f81e11e0e 0xa0c2048407025a))) (q (q (w 0x26f44dd839d0736 0x200c3fc89d50e86 0xd9400186630fee 0x21544b389431322) (w 0xa820a6c56d034e 0x1d4440484071992 0xd940e241798006 0x1d620d3c6790006)) (q (w 0x101c0e581d10b66 0x1e644de89e30812 0x24fc4b180030f3e 0x15042b041c590a2) (w 0x74417f86c90f5e 0x26f41d08409080e 0xc404881313aa 0x258c4fa81c7826a)))) (q (q (q (w 0x86605b856510a2 0x102420381d10b65 0x1ce44ea89e30ea2 0x1d6410c864b16de) (w 0x1a1c1fc8abf1342 0x214c00181c50e6e 0x2264428893f12c6 0x71c4de8f3e838b)) (q (w 0x71e2a480031026 0x15244bf81c51215 0x15440f08a2a838b 0x101c66482fd0bee) (w 0x1d441e285410812 0x38dc39c89d50e8a 0x71433c836516de 0xc4b1893f10a2))) (q (q (w 0x222a0e2c14d09c2 0xe8425c856105fe 0x275409a8c790e6e 0x79427e879718e2) (w 0x101c2a081d103c2 0x1fdc40189bd0812 0x53400181c50cc6 0x1e9c5108cba838b)) (q (w 0x6d42fb821b0ac2 0x157c78342198a6e 0xbfc0e881e103ca 0xe84204840706ce) (w 0x27544de89bb16de 0x3a9c3fb88030ff2 0x264409a80030cc6 0x71442a89671286))))) (q (q (q (q (w 0x279c340414d829a 0x86e19d8e6e838b 0x1a0c02d85c11b95 0x345c69d83fb07f2) (w 0xeac70342db8d0e 0x72c62342f59162 0xe7217ec0030812 0x15042a886810362)) (q (w 0x1d0c17e875313c6 0x22b41b2817913aa 0x242c1d58679103e 0x52c67082db16e6) (w 0xbf60a6865d0006 0xbd417e85491861 0x8b470f42f5829a 0xe243e887c90f4a))) (q (q (w 0x38142ed85df185e 0xeac72789dd02a6 0x278c6ad8b6e89c7 0x101c3a8875313aa) (w 0x13bc2afc33b0c22 0x13be001836f09c6 0x1f241ad857b1c6d 0x176c2718c2f0fa2)) (q (w 0x393c4ee81531c0a 0x5e2271c4e10756 0x229c45683650d5e 0x242c33c84e3103e) (w 0x5e632e800309de 0xf141e38c710431 0x10a43a289bb0efe 0x38dc39c873f0976)))) (q (q (q (w 0x4d41b2839d0c72 0xbd210cc4e109fa 0x224a0bcc14d02f2 0x224417e82f58a92) (w 0x19e410c42fd82f2 0x22046a0890b0433 0xc17e85490abe 0x5e40a6887f0cba)) (q (w 0x1bb41fc89a082f3 0x30dc3ea811d177a 0xbf61b7884502a2 0x138e6548d7708b5) (w 0x1f5c17d862d133d 0x72c4d084c51612 0x311c2b88365091a 0x15045b58cdd1272))) (q (q (w 0x278c3b88db90aa2 0x1d443a9875713aa 0x145c0018341080e 0x34ec271867900b6) (w 0x2dda277c2970296 0x242a2b6cb091a0a 0x19740a582db09de 0xe72277c14d02f2)) (q (w 0xac325839b11a6 0x2afc30880b70d02 0xdbc17e84b5119a 0x1ae4422884304fe) (w 0x24c44ac8db90eee 0x25cc6548d768057 0xd945b58b0912e2 0x15442a0802b0cf2)))))))) (q (q (q (q (q (q (w 0x1d4c4ea872113c6 0x13bc1a084070ea2 0x5e414b814d0006 0xbf62a4896e8057) (w 0x12d61b483671369 0x36e42a8854119da 0x27544f1870f1612 0xa143a887530eaa)) (q (w 0x211c731897d080e 0x13be14b893512b6 0x1ac6328f1508d5 0x161461e894e8b0b) (w 0x15043bd876508aa 0x1dbc3b88db90aa2 0x1d543ab89e30e1e 0x13bc20385b10ea6))) (q (q (w 0x152449a895b1cc6 0xac17e82970006 0x2792015c179029a 0x22541a0890b0c12) (w 0x197469d84e305b6 0xac44882f5052e 0xae0bc814d0296 0x1a17ac10d19d5)) (q (w 0x1d4426640078abe 0x1c3fe89d509df 0xda417a4007826a 0xe84684842502ae) (w 0x1e5c63c86e316de 0x13343a8875513aa 0xc6db81d103c2 0x1ac17ac13509fa)))) (q (q (q (w 0x31e47818eea8b0b 0x1d4402f806513aa 0x252c41c84cd05ea 0x16c400185851252) (w 0x86413f80071cce 0x5e40a685650006 0x6fc66740078056 0x233c0a88c371642)) (q (w 0x212413f855f06de 0x10040a585490432 0xac0a680070006 0x272c7838efc800f) (w 0xd9c140877b0ef2 0x36e42a8854106d2 0x278c3718b6f0742 0x1d443a9875513aa))) (q (q (w 0x206c4478135099a 0xc01580071112 0x8b46aa400782f2 0x3f4086838f0382) (w 0x262421b878d01ee 0x357c035898d1aee 0x259c42a800312aa 0x138445d83411286)) (q (w 0x604787402b826a 0x235c0a88c370fde 0x174c4c4898d0f06 0x25dc0158d631952) (w 0x22ec0a5836f05b6 0x2f544c6402b879a 0x113427189890ada 0x22ec0a58d171a76))))) (q (q (q (q (w 0x55c1408f4e82f3 0xc0358c1319b6 0x2d646b141bf8682 0x1aa458b81bf12aa) (w 0x2dbc0e5873d0e7e 0x5e44bb81351706 0xd04015890d06ca 0x215400183cd1176)) (q (w 0x22ea015c94312ce 0x1c0a6889b079a 0x18ac0328e4c82f3 0x273c1b483670262) (w 0xa1458487fd10e2 0x3b7a0dfc3410006 0x2dbc4cd83a1181a 0x2a4c4bb41c1826a))) (q (q (w 0x6fc4c685d30382 0x2764371870f1dfa 0x1d443aa89d50f2e 0x5e463e840912aa) (w 0xc015898103ca 0x250c4b38855029a 0x3a1a003c0071136 0x24fc7748e810d4e)) (q (w 0x237c150402b91e2 0x278c7628ee911ca 0x200c3fc89d51422 0xac00186630fee) (w 0x23c20a6c003080e 0x1d5401541799dd2 0x5e46b686a70262 0x532015c00311e2)))) (q (q (q (w 0x200c4de840903a2 0xae001802b0cc6 0x238c477892f11d1 0x26943a887971dd2) (w 0x278c150414d8ea6 0x1024203879903a2 0x238c47788e9125e 0xc472882711be)) (q (w 0x3a047424179829a 0x1a9c4ac893105b7 0x3ba4556804f0262 0xc0a681791ada) (w 0x53622d814b1a76 0x4c4353875305b5 0x211c6b68ee91e5e 0x253c475893512b6))) (q (q (w 0x5e6001814d0a92 0x19ac33785df076d 0x3c7445942f58a42 0x1cac17e89d517ee) (w 0x23ac4be8ee9155a 0x52c0bc82f50a92 0xeda0bcc0030802 0x33ca17ecb731926)) (q (w 0xc20382a1038e 0x15442a08dc0838f 0x1e5c4f187371b72 0x71e0e387510ea6) (w 0x36e42a885410969 0x1844ea89e316de 0x10246db87510ea6 0x23a409a81c703a2)))))) (q (q (q (q (q (w 0x209c46f88e305fa 0x10040a5882911ca 0xeda030c5650006 0x71e5b985171b32) (w 0x1d544988e8119e1 0x3ba455681310d4e 0x71c00180611ada 0xb6a030c4010296)) (q (w 0x3ba409886a70eaa 0x24d44ad88471ada 0x71e001854911d6 0x5e40e382f500c1) (w 0x1c200814b0056 0xbf44d389908057 0x52c1ae8aad12ee 0x43c42b80030802))) (q (q (w 0x53c373417991e6 0x2604001835d1ada 0x1c01588f302f2 0xae33388f0800f) (w 0x2cfa0a7c9f71dd1 0x253c4bd81798492 0x198c4bf41c7919e 0x10145898cfa8543)) (q (w 0xbf600189d285b7 0xbf41e6c5551321 0xbf225ac00703b2 0x155431b44e383b2) (w 0x155445d456d93ba 0x17be2aa80068b0b 0x358c1a082db12a9 0x15b42c285ef0c6e)))) (q (q (q (w 0x12d400381d90006 0xbd4030814c8adb 0x1860a58401096a 0x23cc68b8aad12ed) (w 0xc2b680610c6e 0xb6a030c4b5000e 0x22cc0ec80030682 0x2c4c204414d929e)) (q (w 0x7660ec897703b6 0x1c61e8e4f0299 0x152c6b78061096a 0x41c475414d800e) (w 0x1c0a6854b0006 0x7644c0410780c2 0x1c08480030aaa 0x1992003c061020e))) (q (q (w 0x192c5b54061942e 0x1d4c4ea89e3073a 0x203c4d141078ea2 0xc3e187bd137a) (w 0x2e1c3238f2c829b 0x114c5e641d98c12 0x34743bd812f0eca 0x76e2d88632825f)) (q (w 0xb6e1408f071a9d 0xa9c66d87791742 0x1c3c2a88db90a82 0x1d4c3aa89e30dc6) (w 0xc0358995099a 0xd044a3896b10b2 0x36e436342f5800e 0x3aec4f1812d0876))))) (q (q (q (q (w 0x1d4c08387610b2e 0xc2668609029a 0x1c4a3896b10b2 0x262c4c7857b132a) (w 0xbd44ab8ca91cce 0xeac45e80071326 0x41e003899316e6 0x1ac66d82db054d)) (q (w 0xd044a3896b10b2 0x3894788898a829b 0xedc14b85db1cae 0x4ac3558b731a2e) (w 0x52c7748d6d0e66 0x264c28b80030802 0x41e083800711ea 0x157c4878ad911b1))) (q (q (w 0x159400380030432 0x264c1d5810712f2 0xb6e0038995000e 0x31e40a687fd08a5) (w 0x1d8c4ea8003026a 0x15446dc87791742 0x278c371870f0a82 0x13343a887530eaa)) (q (w 0x25e44a3896b0006 0x1c16d88bd020e 0x23d20a6c007132a 0x41c4bc814d155a) (w 0x23d2083c0070006 0x152c44e8e2d1dd2 0x10243a989a51326 0x41c4c181e50006)))) (q (q (q (w 0x195431a414d800e 0x174c22b851b17d6 0x6fc0e0898f12f2 0x264c4a3896b10b2) (w 0x1d444ec879713aa 0x1d543718efd0e1e 0x255c0f280030812 0x260c0a688bd184e)) (q (w 0x1ed2083c007020e 0x9840a88c37197e 0x278c20385b311b2 0x1fe40e8836f137a) (w 0x198c17e890f1006 0x25ac42c8003034e 0x41c271889d128e 0x33e447a414d800e))) (w 0x5360038107029a 0x41c0a68e411179 0x1c4ca80070006 0x7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,532505),(2,837757501822672937),(4,529870376669163829950157144080),(5,1338767792904755849467804898082820),(7,1026915284316102803),(9,14631403653),(13,14631403667),(14,14631403683),(15,1008895386771816544),(17,23576857594766550171230217),(21,206724830494772),(22,841880227769477501349567528973),(26,15384913344988327419909),(28,900812295524974729),(29,70126147164348933305843845),(35,8707908163813707972808),(38,571996911368631905544590999686),(48,2941049),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,9740205152083120300036),(58,6789181034780523896965),(66,495233748711197223085636001940),(67,3300646413296486369713160960711797353442492420),(68,12101501001654193168409),(69,6085460716632877279920251086323741),(71,5903665253400882323589),(76,1333126515751460900),(82,14942214005766452543494),(84,8458014897930011360130849824907270),(89,102816283893919),(90,95668115996806),(94,1657384040728494127),(100,6287740115727709995855576563843076),(115,130869245464505973024653331),(121,14363025563),(125,419240837358325359305714266051415610802180),(136,51177326554227825285614408649511403526),(137,124259512541362),(148,10920801280799883444249),(151,255924466289013237473291047845335873386121891244195844),(158,10256777031044749778962),(161,4381532844222661455497714086346886),(162,86871620378770),(163,117657945956498),(164,117658348609682),(167,8120606745),(168,102815948365981),(169,136901345747107),(177,1026904284635504661),(182,7969822186296669536391),(187,207262304419888),(188,13134568224771193348141),(189,562193327265861663952377045139369488449555),(199,12544240881518514544669),(216,3501383072076922303766703468608220092350824471),(222,797232802361991302),(225,14362566807),(226,4612235516959917588512),(227,881482225007950949103736455221),(236,563005484597583892),(237,16040444007),(239,1441205211435065373),(249,869290396399902854),(250,88521357598816),(263,11400574281844173340708),(268,4612118411824532512793),(269,66524816064557),(270,124825206662251983023669283),(271,8560329705973257404581),(274,1261042532360593428),(275,11476992167),(298,56631627259949),(312,8449514104402369257605),(317,1062975419295498403),(319,16711630906),(321,170428261982233),(324,10847144907794660253733),(328,828761848245624985),(329,126455515512999),(330,9187514502527075950725),(334,1333091881000968227),(336,206724830855264),(342,455615435660289574526656888980),(343,767588112586946646435689562162),(345,6789194545579271716903),(347,69218419556783805007446152),(349,70125113957525223174881433),(355,10920688689159931633669),(356,8052849493102017217186781439606790),(357,8523404677778193956936),(372,435807185773713844141019365429),(375,1121526064956645539),(385,1612345298024538159),(396,869294244891959449),(399,8338788606713825362083),(400,195719848370212),(402,7121285486748617646214),(412,1349327127030779783071730587415475434436050950),(419,1582186420220897410657437207363590),(432,119997251088368065553940484),(438,1878068121399943187),(460,616563963479819806727230824544),(477,2028404381750012634529708617285636),(486,16643981341),(491,869297544165146778),(496,9150652539580336504876),(503,3726679192189721223204),(504,544992186539089965),(511,106115020169379),(528,89070240825411),(533,887298196832829572),(534,109412279795844),(535,950348591616016516),(536,1022406185653944452),(538,1769950940862922756),(543,11953940561512800755716),(547,112163609419908),(548,3984960646211776692265),(549,196266785415204),(552,179226167279687),(553,179227241021511),(554,179227241136199),(556,14362935495),(557,15436677319),(558,15436792007),(569,15385134052159145861155),(572,1603350193598963717),(573,8523364146487770816665),(575,170426852646931),(577,75264340165648283627307142),(582,14942340130748496445506),(584,986377388634980484),(585,89070240825351),(587,126455716839591),(599,13423386765),(601,1121502422235496612),(607,114912656949392),(608,77077544414125838975705254),(609,53171270007002193323556708665327460358),(612,151101489627963000446242391476376390647812),(614,175926223028265),(617,12396644407632368042000),(621,101167217877155),(622,574471886044213639015920894084),(631,226503757905961),(632,1031423832416747653),(635,564532698138107373520033136656),(643,436896997308899359),(663,186930198388818),(684,96725650673923516201844767),(686,1144013822027309205),(688,1576312652513886238),(689,106398385283835412284178462),(692,1391665617010106388),(706,11274616861),(710,126459139874987),(712,162730875363336),(713,99517815881786),(714,56498437072918306132049887344491438086),(718,13134568224770857787428),(724,8707903660212067082409),(760,15237560105068705497138),(764,15495746963707577983021),(769,208915598762085),(771,123315045777656294140297261),(788,462830544142487053136747127508755028279312),(790,1648378493627318318),(792,1396143374825857043),(793,16040902830),(795,1121524408641626137),(799,1697917539570991142),(809,1909593318791725106),(820,3984960646214058582054),(825,1121523316177961144),(838,119997251088368065889599494),(839,402910274813403923555219794054312712437766),(840,14499438098204019703812),(841,10920927384338228887560),(842,554629177676250378731163729936),(843,1825580282690812405835944039596036),(844,14794586003383372529668),(845,14794766178158820032578),(846,14610172612439680614406),(847,15089733908562725355524),(848,13135468948546837192740),(849,14351918195407746891782),(850,47832312840217),(851,3449141),(852,3481897),(853,3514709),(854,3547417),(858,3252489),(859,3350793),(861,3219725),(862,3350797),(863,462802131792665102541336481101433465257988),(864,14462598659850004201478),(865,129660319644891343849947155),(866,14794640053176776130566),(867,2535563667321644988452426095837188),(868,15089787958356128956422),(869,982944340424155119391730737158),(870,1062976521022021796),(871,1878068121400131634),(872,1715938534814793778),(873,1945622115810689074),(874,1544801748974714930),(876,3252503),(878,3350807),(879,1947304454500553425822304321011718),(884,8449410519962276364451),(886,104466155282579),(888,28683330126454147512456834814838538996538088325138),(889,770027721865199003830929530900),(890,8707894651363544965293),(893,3350817),(894,3088713),(895,3481959),(897,3219749),(898,3252517),(904,463906499304169508),(906,3547433),(907,3219755),(911,1603340297994346537),(914,3481901),(915,3547437),(916,1603350193599430724),(918,544994935318323236),(919,2531629),(923,188022797295641),(925,3449143),(928,3547447),(929,3383611),(930,3416379),(932,3547451),(934,193137991266184144307630505990),(935,89070240825423),(941,2629753),(942,4464598511229094699049),(944,1603340847750127651),(946,3252551),(947,3285319),(952,3481969),(953,3514697),(955,14352044320389790793794),(956,14499618272979467206722),(957,14610298737421724516418),(958,24696946767),(959,3514711),(960,186921540558867),(961,56631627194409),(966,3025572286608399564808),(969,3121461),(971,3383639),(974,3219821),(976,186922480279572),(977,175926223003696),(978,900808995714924616),(980,119696643086572628044152862),(982,774708206148550700),(984,3514721),(985,756693807639068712),(986,139648849559684),(987,1860053722890649650),(989,869294245496037524),(990,3449189),(991,4612235516962333802532),(994,4058770141607283523654),(996,1026909785281298532),(998,729668911339962396),(1002,963859390498111574),(1008,810737003167514676),(1009,864780198695960640),(1012,170435509895190),(1013,1116981777828708472),(1014,729666712316706840),(1015,89070240825468),(1016,170428463489046),(1017,8412471988114417819676),(1018,119697676230353639839383581),(1021,124259512262803),(1022,1396172513494769686),(1026,1026913082406707240),(1027,15237560102869279588402),(1029,20804157447),(1030,58337570675921678262050950),(1034,986391134744920196),(1038,2548021),(1046,11806353092075116109849),(1049,292766414929051668),(1051,14631403655),(1054,8781695141208057897161),(1056,1612349146651205673),(1077,7121298991500185829529),(1080,13209264933140576059433),(1099,69521130536906402029600793),(1108,2535571098588731946571302363709446),(1111,119860459012136),(1115,123616244075262640916799494),(1123,169328347856921),(1136,170428262113321),(1139,14610172621787475607558),(1149,837758600931737658),(1152,1261042532360593416),(1156,1585320401456734217),(1157,12483231802),(1161,10920927381589718278152),(1164,119860459208768),(1168,463906499908247593),(1173,797232803100295327),(1174,120410617348247),(1175,1540287703248609305),(1177,8560320698774136848516),(1179,9187519006128783786116),(1181,13577258555143807836205),(1182,3763523139640452431888),(1184,1333090231465041928),(1186,402907283746100504507686421772908233818116),(1188,1657384041869320233),(1198,131403183644834),(1200,196827951161423),(1202,136354073247864),(1204,119988322805682997972582406),(1206,1031427131153162388),(1218,1582206226354241226135316910358532),(1227,175926223028269),(1228,175926223003693),(1230,196819494387759),(1234,3416373),(1235,66524010659860),(1236,240186362219948835941935947782),(1237,12544330965057813422100),(1238,3121273),(1239,68727665008748),(1240,1396163717401821215),(1241,208915598770235),(1242,2150158270771006118228631549427716),(1243,4612172462716038299684),(1244,105565935583377),(1245,3416405),(1246,3547457),(1247,20669964308),(1248,986377388634964054),(1249,169328750534692),(1250,3481957),(1251,108210298809730735453036585),(1252,554002134572900388),(1253,14647012050793696116740),(1254,435612938825829275540542687014408761286662),(1256,49187358555249879101433845951009718276),(1257,66524816064544),(1258,3383607),(1259,2629943),(1260,3383655),(1261,139650124816537),(1263,869299193835290793),(1264,93091752708836572814188564),(1265,3416445),(1266,563009331411771440),(1268,71334187360099641616343197),(1269,7121298997547969519769),(1270,169328750534676),(1271,169331569106985),(1272,208915598762029),(1274,208915598884909),(1275,2531449),(1276,118761685459091),(1277,1387164214124494893),(1278,1387137825644060713),(1279,229252738228249),(1281,13209264933140575862806),(1282,193140408490553001469529890820),(1283,105015240040582),(1284,454911396019609620),(1285,3121467),(1286,51509167028037773176499104751672229892),(1287,47832312782856),(1288,3547445),(1289,1612349146651181097),(1290,1076457628526428294),(1292,1071983720276500646),(1293,3449209),(1294,119988433544692036161126406),(1295,563017031013466160),(1296,14499438098204489588742),(1297,136904701681848),(1298,2089023),(1299,125908175700131),(1300,176475777417238),(1301,2150158270771006118235229424582662),(1302,1844845557902167146504),(1303,8560118009301034098824),(1304,1657464863356452912),(1305,12618036868861838114889),(1306,1121522215793655977),(1307,136904701681880),(1308,8449514108801221181593),(1309,833265447134494760),(1310,833265447134036008),(1311,1121522214787023001),(1312,833258850064728128),(1313,833258850064728116),(1314,1121523314298626201),(1315,8412530542063915925548),(1316,66525956964372),(1317,119997730703713982338015238),(1318,3407993),(1319,2924665),(1320,7121258459103539544200),(1321,186922815750164),(1322,106115020038291),(1323,101167217713299),(1324,1121506820483260569),(1325,70126110225834137407783044),(1326,1121506820281933977),(1327,17114341563),(1328,125906430894243),(1329,1148524020402372762),(1330,101167217844387),(1331,3416421),(1332,3023205),(1333,454916893577682985),(1334,869292046204256390),(1335,136902688022697),(1336,1031448570488528965),(1337,37554585544326720830197337870600110220),(1338,2924885),(1339,170428463489062),(1340,454917442998018084),(1341,30528992813381748808515604),(1342,39556538327808695674283825198311376573608136949766),(1343,574469467638996418572978274436),(1344,3800484171886946000916),(1345,9187491964736656031880),(1346,544992186539253796),(1347,169328347742228),(1348,869292046472691846),(1349,66524815949856),(1350,8523368657784919367830),(1351,1441187618846277664),(1352,4464440855001540362265),(1353,136904768676041),(1354,99517413482644),(1355,1144051206966386752),(1356,66524010545172),(1357,1062977070912282820),(1358,6899884012822066233478),(1359,9187518998432269516950),(1360,454908645898338309),(1361,1148524020670529670),(1362,9408708773485762183302),(1363,71333006696414731956347029),(1364,6085460710890110692861538700902412),(1365,136902687924377),(1366,47832916992025),(1367,255045572327589054522597621764),(1368,869299194036609193),(1369,3914933431841384573769681948114997),(1370,68009493651589786521206920),(1371,864790645600100416),(1372,252561531298705554139634515972),(1373,58337054131054968615149713),(1374,175928370536465),(1375,1148522920890466438),(1376,1121523864054538393),(1377,7010605009111549714582),(1378,1414197357566189594),(1379,1657385139233234953),(1380,1062977070777671843),(1381,1040449725517078678),(1382,136903694753945),(1383,104466155413667),(1384,725165861937872960),(1385,196266382737444),(1386,454917442998018089),(1387,4612172462717044957220),(1389,9150400305012298367096),(1390,188022797295638),(1391,193138595101796555179694358532),(1392,23576378033474275484352518),(1393,1400667318371532822),(1394,1657384043010195473),(1395,1657384043010334737),(1396,1603340847884836900),(1397,136903694753973),(1398,8523427179288354660498),(1399,76770700660638330011238416),(1400,534845713204154164546376376356),(1401,68727665008741),(1402,102816686710948),(1403,169328347742233),(1404,563016480653221933),(1405,1333122117302255624),(1406,1333122117772058660),(1407,14021128846213328445476),(1408,69823915520289693616095378),(1409,8120606740),(1410,881488572200419183259267137589),(1411,68723839295533),(1412,1396172513494843433),(1413,1040457422434017446),(1414,1333157301674344456),(1415,7464738892633390684180597363474480),(1416,1121523316177952921),(1418,8560320698774203957381),(1419,3514649),(1420,3088665),(1421,544953148775776276),(1422,4464440851152175808532),(1423,12483649703),(1424,8264956585624875040796),(1426,1477236208014245896),(1427,1531268957846544409),(1428,8707903660214080315556),(1429,136904298635417),(1430,10330505466592283009044),(1431,136904567357641),(1432,10330613570576129957913),(1433,136903627645081),(1434,1531279404482240532),(1435,175926222856224),(1436,13135613059884407619604),(1437,1603338098971156525),(1438,12101528036447238037572),(1439,1603340847750389796),(1440,1603340847884836937),(1441,869295893890916489),(1442,1603336997580415012),(1443,544988885588221977),(1444,3800322045598761295880),(1445,8449626709239144939661),(1446,1031423832416952468),(1447,1031430429688086697),(1448,136904768495797),(1449,3456996634984509782043203462729567302842368004),(1450,544994935452770340),(1451,2547833),(1453,463899901898891305),(1454,1391668914068725796),(1455,14021128846213328445508),(1456,2433145),(1457,1261061224058265608),(1458,136904701575369),(1459,1445712109395918889),(1460,66524815925280),(1461,208915598884965),(1462,13208332681419566948390),(1463,1396163717401821209),(1464,77078208348275562740187270),(1466,1477234008990973960),(1467,1612345298226036777),(1468,1333122117772058632),(1469,1387164214124421140),(1470,454900949316870169),(1471,869291496448434329),(1472,20669964324),(1474,3984960646212581957673),(1476,193138594917351632440735694852),(1477,1261037034869563400),(1478,66524815892512),(1480,68727597735995),(1481,12101501001654192971784),(1483,170427859386390),(1484,3984960646211441074212),(1485,7707625164925711040776431808413702),(1486,10920927384338698674184),(1487,102816485245076),(1488,15053020595190753755202),(1489,869294245227561108),(1490,175934678769712),(1491,136904701313193),(1492,1121495824360308884),(1493,30528845325013496984313926),(1494,31133308234820811571667012),(1495,4058770141607484850249),(1496,1261021640901419016),(1497,3088753),(1498,1261055726097432584),(1500,14351864145614343290884),(1501,779209057466744977),(1502,842261101785809043),(1503,1040434329870999715),(1504,815240603533221912),(1505,12544240878769735639065),(1506,1531290398323286036),(1507,8120606756),(1508,9408884439714182324393),(1509,1657384043010400304),(1510,188022327394326),(1511,62870636635070971071570060),(1512,10000212021),(1513,66526762426438),(1515,66524010618921),(1516,169328347815977),(1517,1026913077574344741),(1518,15238159079420495020073),(1519,11438129874453697806377),(1520,544964695325777961),(1521,1148522371134931119),(1522,1040457421158719657),(1523,6899870508621260685452),(1524,16020112000496532172603412),(1526,66527231909929),(1527,869291496448458905),(1528,1396256078056300569),(1529,106114684551231),(1530,463042169349179571497212215443),(1531,1396172513494868009),(1532,13135613059884743163924),(1533,12752158772),(1534,614076597166918515468591693976),(1535,7969822190145161560087),(1536,869299743993495686),(1537,1040450275608436886),(1538,972895730300870809),(1539,10330361346455935041553),(1540,2398315447853504561184),(1541,8707908163811694452905),(1542,10330613552982870114321),(1543,130854770163776),(1544,17113669695),(1546,1950094376940511273),(1547,106115422715932),(1548,140203706032315),(1549,8120606749),(1550,66524010659865),(1551,65289410679062857581273236),(1552,1441187619047579689),(1553,4612181469918313087024),(1554,8781695141207386808521),(1556,1031423832416870548),(1557,2251510887994791519974630409420804),(1558,118761685434439),(1559,101167217746067),(1560,9187487454540226887720),(1561,10330361346455935025169),(1562,4237577169922159561787197415239810013039108102),(1563,815249400700051589),(1564,1481701871268823048),(1565,815249948643721340),(1566,136904701567177),(1567,1121464483781984328),(1568,118761685827607),(1569,484582861731567022869406422241806878031876),(1570,1603406818917769252),(1572,911234489611508778457467584558),(1573,227050896171027),(1574,10920657160113913798661),(1575,46524562043843129727308233542983647236),(1576,10920801280799883427865),(1578,1925037415161700653650684659955379986012549484902787285010),(1579,238711673387687958),(1580,9408708773486634729606),(1581,15532987271907929530436),(1582,1013416031379914909),(1583,136904567349449),(1584,3763460089245669244944),(1585,6267479993881059077077849547636742),(1587,1837526928593633346),(1588,1603336999258365988),(1589,16040902833),(1590,233662260805680),(1591,17614096554156082120614526842931658758),(1592,22952984583),(1593,1144041314314805449),(1594,8560320698774204096645),(1595,1121526065091354788),(1597,47830433693703),(1599,2089071),(1600,13134568224772871004201),(1601,140197934325906),(1602,485940335538308632846791684552036758634500),(1603,202317387407369),(1604,3984951637365066637382),(1605,3800484181232996130836),(1606,8523427204579470934178),(1607,153933305774087),(1608,9187527992980495990848),(1610,11363649245406598373396),(1612,869295894763405457),(1613,105564995911839),(1614,59156649995001022158925768255099707428),(1615,1062976521022054601),(1616,195720251220004),(1617,810733155279609988),(1618,61963942288379895728021637),(1619,169328750534681),(1620,136904567431369),(1621,6051198665896525602885),(1622,14610312254268725903426),(1623,8707908163811694518445),(1624,828761848849571973),(1625,1116992225403764856),(1626,118790096313830843238334500),(1627,1540348733660561433),(1628,227057338966075),(1630,1947304459941199242945950717706246),(1631,99516809453715),(1632,1396176911541354543),(1634,1396172513494917161),(1635,69217681669002059599462444),(1637,1333162799232499748),(1638,22817562644),(1639,801729803912790148),(1640,1121520016703406230),(1641,1031425481885515820),(1642,3448953),(1643,11363649242107861958661),(1644,175926223003689),(1645,1333091880732483592),(1646,24696709168),(1647,74960485181075215837495444),(1649,1612345296145399843),(1650,69218087537911223741988928),(1651,8264956587270854148140),(1652,18444864046566870888793636277804122116),(1653,193138594917351635189179219972),(1654,1333091880732508165),(1655,71334666952927559860641949),(1658,10330361346456203501573),(1659,13135613063734913212436),(1662,105564659392553),(1663,17114710079),(1664,1878056572702326789),(1665,1031427131354554541),(1667,106115624075313),(1668,22952984655),(1669,10330361344806667583505),(1670,10920675176161690656776),(1671,729669461565677692),(1672,973105498120805273975304290310),(1673,14631403644),(1674,10469998689),(1676,8560329705973257404578),(1677,13134644787066249257001),(1678,250093812170447533423001124868),(1679,1603340848153272388),(1680,89467631815305588562509832),(1681,68727597793339),(1682,10330325317109160247304),(1683,111234678898645480428142638),(1684,4058747605464788647977),(1685,4612235516959112183844),(1686,4612235513110821486633),(1687,563017030409199652),(1688,233653469315120),(1689,188022327394329),(1690,10330568534579856220180),(1691,815242252062261292),(1692,6494042138999314997388),(1693,9408960997608574730392),(1694,869290396399935622),(1695,212947450041573385342862540804),(1698,4563836947),(1699,1441205211435089951),(1700,175928370536479),(1701,1031430429688012948),(1702,1040457421292904614),(1704,7121298997547499757702),(1705,1148524020402372778),(1707,136904567095465),(1708,136904567070889),(1710,59485042142223985623039405525993390084),(1711,463918595274252313),(1712,170441415475222),(1714,13171304057792448725017),(1715,169331569106989),(1716,55616491376532992417751176),(1717,11400416626716331769881),(1718,34088417435670),(1719,2089190),(1720,454903698095939609),(1721,8560320675682312167557),(1722,10920801279150615986201),(1723,9187519006130461802664),(1724,2810165),(1725,31131795435154886860505108),(1726,3726679199885497278489),(1727,13134568224770857803817),(1728,2150175607069896720337866078683142),(1729,869295894494970001),(1730,9408708773486836031622),(1731,17114644673),(1732,1049464070926041191),(1733,767607451009167869778006818836),(1734,32071357629103744413699424538352361480),(1735,1261021641035636744),(1736,1657385142790258733),(1737,1657385142522028080),(1738,136904567234713),(1739,1765463836863447070),(1740,136904701575337),(1741,53332152852505),(1742,63140865323836744350787136037151031302),(1743,1067479020399337635),(1744,842272647463247916),(1745,842274297536028825),(1746,33249260510078235318992964),(1747,188022797295686),(1748,14315015690164528848900),(1749,169880855437337),(1750,10920711208807604494344),(1751,1585320401457192992),(1752,99517748903973),(1753,66527231909933),(1754,980563363679120083354257047618),(1756,25502392427),(1757,130857454854279),(1758,563005483322351657),(1759,982954919004746136508650536964),(1761,13134644787066249322537),(1762,4612140911130032021512),(1763,1603349094557589572),(1764,119997251088368065889673222),(1766,12483043386),(1767,1040457421158686884),(1768,136904566972569),(1769,1531279404146696212),(1770,1441205211434917905),(1771,9187519006128784064680),(1772,102258474131485),(1773,1603350193599184932),(1774,53171270007002193323556708665327484934),(1775,136904768299161),(1776,136902688120985),(1777,1333101226581344292),(1778,1333122118912909348),(1779,175938973736992),(1780,175926222757905),(1781,140203236270255),(1782,1697924686732369956),(1783,544961945942671396),(1784,169328347742237),(1785,20669964317),(1786,544994935318528036),(1787,544994935318143012),(1788,13135613063734913171476),(1789,1914090322020401200),(1790,234970917046957106232311787439121556788302328103043078),(1791,1603350193733672996),(1792,1026904286313685016),(1796,1144013822497169554),(1797,70126146975193350909526149),(1798,1657454962382864432),(1799,982944340424173133789904551940),(1800,68917036760191175731093529),(1801,828761848245624979),(1802,11363649242107862163476),(1803,17114644654),(1804,2924887),(1805,1477288985042165768),(1806,36875853451942889156657174),(1807,3800484190580187103257),(1808,13208332683068834390054),(1809,237708971094869580593655521284),(1811,118761685827763),(1812,1144051210053787846),(1813,1657385143259897873),(1815,17047437516),(1816,534854781291796676850608128145),(1817,8412273784101080997913),(1818,36876037982434020498489385),(1820,8032626513990533241755717719015430),(1821,9371788257693265010836),(1822,1062977070777917636),(1823,8782533445845597685855752194072582),(1825,101167217672229),(1826,1878056572702367749),(1827,68915117726787131853316121),(1828,8597214174826726760580),(1829,102816686710932),(1831,136904701288617),(1832,517249968732870609721648164368748143329286),(1833,136903761911961),(1834,195720318328899),(1835,136904835653801),(1836,13577299087540454170665),(1837,905319193217540233),(1838,454899300653506601),(1839,1396163717401845785),(1840,454899300653506605),(1841,1008898681950707761),(1842,810740296265924657),(1844,75263602228335191608819848),(1845,136354743648365),(1846,9187519006126703427737),(1847,66524816064560),(1848,1603372184301772898),(1849,544971293200916521),(1850,10920688686960707117073),(1851,9150314730021503279224),(1852,15952379012785535331404239574199746564),(1853,1026930677746540588),(1855,783714856385847430),(1856,21475369007),(1857,175938973737005),(1860,136904768495769),(1861,170430946590758),(1862,60453559777107207301267588),(1863,10920927381589718278182),(1864,8560320698774136848533),(1865,9150400301163202388088),(1866,68310876637341842658328739),(1867,119686534126683053747314694),(1868,729669461565677620),(1869,1441187617906696224),(1870,4237577169921246848400250581401117624841248774),(1871,779210707002622085),(1872,7379400247656378327068),(1873,237708063293524588113074257929),(1874,8449617691592382103648),(1875,66526762426390),(1876,55616823408919120069165201),(1877,55617007930405251917725829),(1879,7084364968756828586048),(1880,8264871014483444801632),(1881,8264956589474239889504),(1882,589382020818824303714407374620712511971334),(1883,8338730053320861573163),(1884,1947304454500553425822304320987142),(1885,1603336999258103813),(1886,51509349599439603462513838925725958148),(1887,1603372183831986244),(1888,69219268129524795267235936),(1889,237708969987889299084955287558),(1890,20804255751),(1891,13208332683068834390057),(1892,16040902827),(1893,6004246896784072951436411433779209),(1894,9150616484391481917560),(1895,292768064196575261),(1896,1121499123700441241),(1897,9187519006129723605160),(1898,1121495824964198548),(1899,1121495824964231321),(1900,136903694655641),(1901,8043622687135627444370),(1902,1252046328155013143),(1904,983017480915911197966488092676),(1905,1387164214124494853),(1906,101167216762901),(1907,828761848245592211),(1908,20669964313),(1910,14463787640941781254166),(1911,1031425481885515909),(1912,1031425481885556869),(1913,2080865),(1914,2080992),(1915,1121522215793533081),(1916,186927177818165),(1917,1860053722890387475),(1918,1261030437799796741),(1919,2760969),(1920,732920956631763835270667206681),(1921,65304613033049719966354836219492352004),(1922,1008908577555357759),(1923,118477608307068424572575750),(1924,1121498023382646808),(1925,815240602996146204),(1926,136903627710648),(1929,102816686710821),(1931,815242252061605928),(1932,1540287703718486089),(1933,196819964190787),(1935,815246651652546713),(1936,74960190033175534646796408),(1937,815244452360765564),(1938,53171067177950769392573696896862978054),(1940,1017933924859789482),(1941,87046201151925166585118744),(1944,59152694558651509091994531376534700036),(1945,8120885327),(1946,614070551504712691205977292920),(1947,61146678544042320883858389470298701830),(1948,6899897528018926927900),(1950,188026622500934),(1952,815240603264786556),(1953,118788399055734678080241668),(1954,1441187618107924497),(1955,111233572112012157292773392),(1956,162738995732487),(1957,20669964307),(1960,842272647731814548),(1964,3501383072076922303763681006471715181711032338),(1965,11437481281888174194710),(1966,89070643503128),(1967,169328347815941),(1968,119997251088368066158018566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e32003cebf071d 0x31fc4204107886e 0x69e1fc8be2829b 0x68e0d180cb033d) (w 0x151c29e84f91e61 0x7061588ac8837f 0x746092811d0f69 0x3ea0f2c24d1b7d)) (q (w 0x2e0411a8b81048e 0xb8c10a82cc81f7 0x1a0461a84a505c2 0x27d210ac9f10c22) (w 0x84c1dd42db8cf2 0x9242258b3a85eb 0xff61fe868685fb 0x242a225ce6b13c9))) (q (q (w 0x1cbc10a44a58cf2 0xf9c0f0871701f6 0x3a044cb840d1e0e 0x72c6f340fb960e) (w 0xf94195840683c3 0x10942138504842b 0x68e0d18a9c8657 0x1fe2213c1b90fe1)) (q (w 0x19843fb880314fa 0x27c446844b58cf2 0x37b44d744e38c06 0x97c217455f8cce) (w 0xf7c662456d84e6 0x130614684c08b67 0x22922f7c5e70b8d 0x17de48f88c3047e)))) (q (q (q (w 0x2bfa0b6c05702d9 0x15540f546358c2e 0x2ab450781ad017e 0xcdc74746398d4a) (w 0x140409d8c608cfb 0x4e455c46af8a06 0x1ae62708add0a02 0x26ba371ca751669)) (q (w 0x187c00d46e79392 0x1b9e30486e68dd7 0x21f2387c51f1ded 0x176c605471b8006) (w 0x1cd600188788e43 0xf5e69e82d107ad 0x36723acc35f13f5 0x15142038409039e))) (q (q (w 0x1e3e5d9865e8edf 0x18f4322862b1d85 0xd1419886de8f4f 0xf1413c8eb68f5f) (w 0xd943a487410736 0x1f960d68ea28fa3 0x16c434383f91c2d 0xf4c76486849057)) (q (w 0x222e2d88d6e9093 0x2474447c5491249 0xcbc51548d39656 0x33fc3fe48ef8686) (w 0x25f633c88f692e7 0x221a4c6c0eb07a9 0x35e4497499b8aaa 0x1b4c3a0839e933f))))) (q (q (q (q (w 0xd941418a0c9343 0x273e4fb8b7a9347 0x114c0328d110ec5 0xa1414081bb18c2) (w 0x27541cf8b6f04fa 0x141439b88030d5a 0x4d427087f70f2e 0x279e33c87b693bb)) (q (w 0x31ba4f9c1391799 0x15f42bf83810f02 0x284435585510a82 0x1ee43e187c10f6e) (w 0x13843048437167e 0x15ec14289a09403 0x283611d82a29343 0x1efa50bc343054d))) (q (q (w 0x1efe4db89c90c9e 0x167a144c29b0511 0x128630c82e30942 0xcec3338bb30c89) (w 0x15643d78408936f 0x204c3a189bd1c7e 0x19e44f28b6b1012 0x36747a249c986ba)) (q (w 0x36e42a285571456 0x29d41f3876e94eb 0x1efa53ece810aae 0x269a54ec6090486) (w 0x6dc09e4ab981ee 0x300209ec39f0736 0x81620f8417040a 0x50627681410a1d)))) (q (q (q (w 0x1b12287c2850b79 0xb8a56cc32f0686 0x8ec19b83810e5e 0x113c38482888e5f) (w 0x9c05f8a05014a 0x554112830b1b16 0xe7c5e6837f02ae 0x1e5c50886ad1cbe)) (q (w 0xd743c5879513aa 0x4ba144c135021e 0x1dea097c57d0af6 0x1c264f885510a82) (w 0x329a589c5871651 0xae2591c8031422 0x2bda15cc0830bae 0x2ca633088031422))) (q (q (w 0x26ba0d1c1810345 0x2d66308837b0c96 0x2d625b9cf4b0d8d 0x198c4018a110476) (w 0x2e0e2f587b696b3 0x68a5c3c22d1701 0x10dc62141a386ee 0x8fc31a4b8f8aa2)) (q (w 0x3a8a5cac9e314ce 0xa8c15481ad0616 0x2ece38a89bd080e 0x9ea303c6070d01) (w 0x25044a24bb79b3e 0x2f561d88d56928b 0x1fdc5b984f51705 0x28444f6835f0946)))))) (q (q (q (q (q (w 0xf5c0d04b839006 0xf1c505868097c7 0x14cc0c68f589417 0x156420489af01ca) (w 0x1d0c4de839d078e 0xd943fb880313aa 0x263a5f5c67907be 0x2e54526498f9ade)) (q (w 0x2d7e30b8b5e9817 0x872609c43d1395 0x8762bf827d0586 0x178a161c36f169d) (w 0x178e76c866d0a4e 0x3a42371c6e31689 0x309e1c883890cae 0xa9a603c1d7180d))) (q (q (w 0x5d46254c35865e 0x311e1b78d5282eb 0x2522629c337058d 0x26f453e4c618c22) (w 0x29f63fc89e31006 0xe3a632c2151d39 0xd7c1e54c6f8246 0x31e603b8e0a8797)) (q (w 0x300263ec3af0409 0x31fe20f841906a6 0x1c220c9c19307ad 0xcc1c14c939dc2) (w 0x2f9a5e2c117178a 0xd0c3224c9784c6 0x2fc2364cbb89a2 0x26946e4877a9987)))) (q (q (q (w 0x1d4c2a28db90aae 0x305660a84cd1026 0x1032662c3e71d85 0x198440189bd1766) (w 0x28444f18c929993 0x200c3fc81170206 0x2e0a670c663134e 0x19e44e186810462)) (q (w 0x1fe44f188031422 0x324e7a58c929707 0x81420c83551801 0x9041bd4205875e) (w 0x19844018b831422 0x33ce16b82f299e3 0x29f267ccd711099 0x33ee41a883f0096))) (q (q (w 0x215a682c54b0f99 0x3468bc01f0a92 0x2c6a6a0c017002a 0x335a0e9c13103a6) (w 0xcc2cb410b8216 0x1ac57d4b1b96aa 0x25c0c2883699af 0xa9241bc1a5033e)) (q (w 0x59a6a1cdef0182 0x15c4148e99074a 0x353e0fd8055002e 0x21326aac55510ad) (w 0x184430487ad195e 0x5c00680150bf6 0x263c1ee8f5a995f 0x18ec3128dbb0d12))))) (q (q (q (q (w 0x15d42628471195e 0x3400a87b50ae6 0x11d409a89d5002e 0x215c2b985750a5a) (w 0x353c7ae81350a0a 0x1dc46aa87cd0406 0x198c3fb87ff0f2e 0x197400b800d002a)) (q (w 0x138427e83791a82 0x15c5e08ab488e3 0x11d640c8055002e 0x5423a8a7d0f99) (w 0x20fc0258017001a 0x198a23ac003106a 0x12ac25f4ab599f6 0x161c2c9865a8957))) (q (q (w 0x20d441f884f17d6 0x5400687e30cc6 0x15e44994caf802e 0x113c2f2822d0a1e) (w 0x276465785b11bca 0x20ec40187150fee 0x208432e866308ea 0x35040fe81670752)) (q (w 0x1f345e0805500ae 0x343f180031032 0x1a287c017002a 0x2fac2f785930af2) (w 0x213421b8ec7109e 0x16441a883f0a1e 0x299c3fb89d900b6 0x198c23a883b0ff2)))) (q (q (q (w 0x7f40b383a91042 0x2f0402a80571a82 0x206432e8ab50f9a 0x5423887e30006) (w 0x67a003c017001a 0x2f040fe800701e6 0x13f46a08ab50f9a 0x11c43f180031032)) (q (w 0x215c00b8015001a 0x6842558574800f 0x14444e085150312 0x16c02b87b514be) (w 0x1c42280ad014e 0x35543e68d410406 0x20c40068015002e 0x206428c851088e3))) (q (q (w 0x1c42284710006 0x1e6a0805b00ae 0x11c60038bd11051 0xebc4108b8310ad) (w 0x3ba45e2881902ce 0x20d441f804b00ae 0x26ec4018a1100aa 0x1c41486630ff2)) (q (w 0x5c00a800d11f6 0x11c62388d410406 0x1fc423ac1ab0811 0xf7c4e189ed139a) (w 0x275441a883f0096 0x200c50889bd0fee 0x23ec00388290cc6 0x143e00b800d002a))))))) (q (q (q (q (q (q (w 0x20c42388df30f99 0x5c00680150a1e 0x20a433188031422 0x133c3214471800e) (w 0x20c452f84708a1f 0x2ff420d45ef90b6 0x5c60d87cc9383 0x1c414800d002a)) (q (w 0x26f40f087b4956b 0x5433185ef1006 0x215a0f0c017001a 0x20d441f804b1926) (w 0xbc0f08837104a 0x2ad44d3837b01ee 0x1fe450889e308e2 0x20a41ae86631006))) (q (q (w 0xdbc5314007800e 0x16c02b8cd083c3 0x20a2238c00710a6 0x28dc67c45ef95aa) (w 0x11c44228d5f109e 0x1c4298aeb1052 0x2bac67c8828906f 0x1eb255ac00710a6)) (q (w 0xfcc207c40f19e6 0x26a4342822d0476 0x19bc4c786331abe 0x20dc00f8ab5146e) (w 0x3400a8aeb1052 0x216c057804b002e 0x1eb241bc00710a6 0xc9c19b87cd13d2)))) (q (q (q (w 0x1aa458b81291662 0x3400a873d0e7e 0x2f7c14280af002e 0x18cc60c88fb06ca) (w 0x34ec00f8dd7131e 0x16c00b800d002a 0x214c42d8297015e 0x27a622f814b000e)) (q (w 0x21146af8ed3109d 0xa5c003885313d2 0xbb413a49e988be 0x80c1c88c5d034a) (w 0x4241d382ed8f9a 0x13843c6882901ee 0x4d429584371ae2 0x5c0068015108a))) (q (q (w 0x52c14b800710a6 0x213441b806b08be 0x34ec68b483793d2 0x5c0068015106e) (w 0x1c429885b00b6 0x103c34248378296 0x19bc13b87831832 0x2a7c575898f0c66)) (q (w 0x3402b80150a36 0xa5c0578059002e 0x9de2c7800710a6 0xe9c33685d31c2d) (w 0x5400f8d7d1052 0x214c0578017001a 0x20ec13b8845000e 0x2df2207c85b106e))))) (q (q (q (q (w 0x2bac73488290866 0x9dc207852109aa 0x216c003885300aa 0x385a13bc8371076) (w 0x20ec13b884d193e 0x9de42d80af106e 0x15c02a8a831a81 0x9dc40c800710a6)) (q (w 0x1f74587884e84ef 0x2a42bc857b0eda 0x20fc02588290bde 0x1f8c1a08059106a) (w 0x132c00b8015001a 0x2b41fe40a9886e 0x3400a87b5015e 0x3b4468243fd802e))) (q (q (w 0x5c00a800d07fa 0x7c054800710a6 0x3400388530a4a 0x1ed2054c017002a) (w 0x5c00a800d1116 0x5434187b487fb 0x103e3198017001a 0x16c054884d1bae)) (q (w 0x1c14b8853015e 0x33fc49040a99076 0x263c05786330f6a 0x3413b87e31052) (w 0x36f2319c017002a 0x16c6eb884d086e 0x20ec14b800710a6 0x18ce414863310ae)))) (q (q (q (w 0x5bc0b68bc10419 0x2a43198b2b075a 0x29c02a80571032 0x1c13b8853015a) (w 0x9dc3f18003002e 0x15e00b8015001a 0x15426e85d3081d 0x149c05780a700b6)) (q (w 0x343f180031032 0x1c4298017002a 0x263c2bd85ee8153 0x296c73485d30866) (w 0x2cac65484d5109a 0x206429380a908e2 0x9dc3f180570006 0x15400b800d002a))) (q (q (w 0x15e003885300b6 0x92c11b8c851681 0x209470f84370c1a 0x3564528898f109a) (w 0x20d441f804b1c9e 0x1c429805900aa 0xc41881351076 0x2cd46ab884c80b3)) (q (w 0x164414810f0512 0x1c5d388528153 0xec4057885b1c2e 0x15c410800710a6) (w 0x1c6ef8852815b 0x5b42ea8e1682db 0x1f8c3da80031032 0x5402b8821015a)))))) (q (q (q (q (q (w 0x214c0578017001a 0x375c4274057800e 0x214c02d82971abe 0x11da056c45f000e) (w 0x214c02d80550a42 0x15c25484ad000e 0x12a42b840af9a82 0x33e20b6cd4100ae)) (q (w 0xe9c4108829015a 0x20c400388530762 0x80c0d2420d8006 0x1e3407b81090f9a) (w 0x1ac056884d086e 0x2bc41d80570962 0x145c42284e1026a 0x5400680031062))) (q (q (w 0x1c42985251eba 0x208202bc0171a82 0x211410680570152 0x5b429285171eba) (w 0x214c41f804b002e 0x2bc41d8d41000e 0x2a6511898e80af 0x116a057c5b10bc9)) (q (w 0x16c42f0416d8b62 0x103e2d8845c84ef 0x263a22dc587131d 0x171c4c7445d8b86) (w 0x12c62e2898e88e3 0x263a26ac5c9131d 0x16c414944dd8b96 0x161e2e7898e8527)))) (q (q (q (w 0x263a2e1c5d3131d 0x17544c745c58bae 0x17262e8898e8b8f 0x263a2e5c5cd131d) (w 0x162c4c745c18b82 0x1736317898e8b17 0x263a22bc457131d 0xa344c7428b8516)) (q (w 0xa3e147898e851b 0x263a2e7ca37131d 0x2c2c4c745d1951a 0x1756587898e8ba7) (w 0x263a2ebcb11131d 0x2f244c745a98b52 0x179661e898e8bc3 0x263a2f7cc73131d))) (q (q (w 0x31dc4c7462f993a 0x1b36366898e8c67 0x263a165c2cb131d 0x19cc4c748199a32) (w 0x20865d3898e8ce7 0x263a412cc8d131d 0x20f44c748299536 0x20d62d88d869063)) (q (w 0x263a41bc937131d 0x2bb44c7483b9bd6 0x21166a6898e907b 0x263a426ce4f131d) (w 0x2b2c4c7484f977e 0x216e580898e90af 0x125a49bcc03131d 0x11ec4c744978b62))))) (q (q (q (q (w 0x27a65f2898e88f7 0x263a511ce6d131d 0x28644c743998732 0x28de6eb898e9433) (w 0x263a541ce29131d 0x87c4c74a8d9da6 0xa562d88294843f 0x263a54dcdcf131d)) (q (w 0x2d944c7404d809a 0x2ad6612898e953f 0x225a565cd99131d 0xae44c748978b62) (w 0x21262d888488573 0x263a56acb13131d 0x29144c74aed9aee 0x1306260898e948b))) (q (q (w 0x16324c7c5b11d91 0x16c42f1458d8b62 0x16c62d88c6a8bc7 0x15c2003c00710a5) (w 0x117c02b80a7097e 0xff42e18a5a80af 0x15402b87a5165e 0x5c00a800700b6)) (q (w 0x355c3e44055801a 0x1643f082891786 0x834270883f0096 0x14843d285170faa) (w 0x3402a85250fda 0x12e0038017002a 0x1f8407b810905d9 0x1f2421b8d710f1a)))) (q (q (q (w 0x12c3d980ad00d6 0xc270820d0fc6 0x1f543d287ed026a 0x15428b85210a4a) (w 0x1c00b800d002a 0x5400680171a2e 0x362a487ee800f 0x55a00ac0030fd9)) (q (w 0x1ab4685806b128a 0x114467140178e2a 0x116c2e585aa8097 0x15e11f872c80ab) (w 0x300202cc0070169 0x1c552405b800e 0x2b60038a14814f 0x2afa05ac0071545))) (q (q (w 0x1c503420d800e 0xba600382e885db 0x10ba1fec0071019 0x1c53f442f800e) (w 0x12460038490897f 0x10aa218c0070861 0x1c544442b800e 0x203600388148fab)) (q (w 0x2dc240ac007199d 0x1c62c483f800e 0x25160038d3c90a7 0x6f2503c0071aa1) (w 0x1c6c241bd800e 0x296e0038a6c942b 0x50a192c0070649 0x1c0f94143800e)))))))) (q (q (q (q (q (q (q (w 0x120e003848283e7 0x2aca026c0070099 0x1c73f4a6d800e 0xf5e00383d694ff) (w 0x68a2b6c0070ad9 0x1c5f141a3800e 0x2a8e0038c7c9513 0x64a552c00718fd)) (q (w 0x1c1024193800e 0x8161b784b2800f 0x6416981511db5 0x1a4c03286c89567) (w 0x276435487690606 0x4c4395873108a2 0x2a1c6458be9026a 0x15ec1ae810f18ae))) (q (q (w 0x3044c24303850a 0x6dc57e86930602 0xa141ae839f17ee 0x1a4e0338b928183) (w 0x113c5e68e191681 0x12cc1b88b20930b 0x3472259c3a70722 0x21d23c0c781022e)) (q (w 0x13146304abf95ee 0x146c5f8896e95ef 0xb257ec9830ce2 0x15545d080650d7a) (w 0x19345ce84a10a82 0x166419b872f0e3e 0x2bf41d888b306ba 0x275435586a90e4a)))) (q (q (q (w 0x247439587330e62 0x43c00185c3157e 0x163c49a895b038e 0x2cec12482d90c12) (w 0x372474b402d90ea 0x1dea0e3ca111d6a 0x15142ab8a751496 0xf940e388131b72)) (q (w 0x20820e3cc1507ce 0x179470845458762 0x8ec5ae8bd88d7b 0x2afe2938a9e9497) (w 0x191223ac4751399 0xcdc50649cd9e56 0x2bf621e80c0941b 0xf52580c9f70701))) (q (q (w 0xf744244b0b80b6 0x55c0eb8ade961f 0xf9420541d782b6 0x1d6c4cc4b118662) (w 0x13c609184f09627 0x2c244ea87511331 0x115c0a04b2b86ca 0x2cc63d189048283)) (q (w 0x2cee3338803137a 0x2cfa5aec26d18dd 0x8fc5a24b659aca 0xdc41b9801e968b) (w 0xe441168d8c96e3 0x2e0e2aa889296fb 0x26025c9c9811862 0x34bc4a74ba78aaa))))) (q (q (q (q (w 0x12cc116866d0b86 0x24744c083a7174e 0x6f420c4ba78006 0xdbc1f98a63082e) (w 0x19e44c1890b1076 0xe9c32e8981174e 0x25720dec003123a 0x105c342822105ca)) (q (w 0x81610283f3188e 0xe9c32e86791216 0x8161d382048443 0x10dc5a086151885) (w 0x299c7228f0d129e 0x1384272873912de 0xf741b28e351612 0x256c102827f0d0e))) (q (q (w 0x6f41d38847126a 0x24744c182211726 0x3b020dec9810006 0x155444984b3185e) (w 0x24741d3898114c2 0x6f60de897b0006 0x178a110c6811301 0x149c76c42e5875a)) (q (w 0x316c40782208967 0x19bc293894f086e 0xdbc30b827f0cf2 0x9b41c5897b119e) (w 0xeb44c0812304e6 0x2e0a110c1bd10ea 0x26041108b711dae 0x2dc2110c1bd10ea)))) (q (q (q (w 0x8841c483910246 0x6f60de8875075a 0x1f54173817d1511 0x2f544bf422187fa) (w 0x1fdc5ea82a087fb 0x22cc4fd897b13aa 0x233c39c89a513fa 0x265c48e45e386ba)) (q (w 0x27543a888cf0bc6 0xc6e888748bc7 0x2f5448e461592fe 0x25ec459861512bb) (w 0x18564bf89fb13fa 0xcdc72f8c510595 0x11c433683b310ea 0x8ec58485cb08b6))) (q (q (w 0x25fc13c83fd1166 0x29dc30a87310d52 0x1af44b742cb86ba 0x3a2443a43fd9cbe) (w 0x10dc4a743fd87fa 0x25fc1fe85c3160a 0x26044598d1b0c2e 0xd7430a8731138a)) (q (w 0x233c2f182cb12f6 0x25fc2a2891c87fb 0x185c12483fd15d2 0x260448e82cb12f6) (w 0x178c30a8731138a 0x1d544cb88cf06ba 0xd7446786150d4e 0xaee1d782ba8597)))))) (q (q (q (q (q (w 0x324a1fecbc70595 0x200c3fc8a1113c6 0xb2c1fe82470cc2 0x233c4ad8935108e) (w 0x19e448242cb9302 0x253c44983251402 0x147c293855512de 0x26044ad8935108e)) (q (w 0x24741ae85c70ce2 0x19e427a865287fb 0x4544498325120a 0x1f0c4e28a111c2a) (w 0xd741fe857b1bfe 0x25ec1248981123a 0x394c541432597aa 0xc9448e43fd8ce6))) (q (q (w 0x10c2192c3b5119e 0x2ec5cd451f8b12 0x1d5440782e3081a 0x27ec39886a70e4a) (w 0xf946e8897b0492 0x211c192833b07ce 0xb2c1ae895b126a 0xc964c088cf0c22)) (q (w 0x184411d8aff12f5 0x2a22f1c981119e 0x185648e83b316b6 0xf9c0e38eb91d35) (w 0xb8c18385e30c2a 0x27143aa880f05be 0xcdc39886a70e4a 0xc94459823b17b2)))) (q (q (q (w 0xb2c4ad8935108e 0x52c4c088cf0c22 0x2e041238c92864b 0x233c4ad8935108e) (w 0x91e4d689f71302 0x2572192c32512fe 0x8ec45985e38006 0x2ec65e461590ea)) (q (w 0x155439b86a50376 0x256c4238c5f12de 0xc1c07d88751302 0x314416f82e3129e) (w 0x203c2f188b3066e 0x1e5c35487250eaa 0xdec39587310d4e 0x256c49a88470c2a))) (q (q (w 0x21d44c0861106ba 0x1cc44e2802c81f7 0x25fc07d897b13f6 0x26044678325048e) (w 0x1efa016c2cb06ba 0x27d207dc6170492 0xafc6a94247935a 0x1c9c48282df06de)) (q (w 0x19844d788030cf2 0xc641168611066e 0x25fc4c188cf1302 0xb2e01688eb037a) (w 0x25fa183c75b0f45 0xb447581bd1676 0xa82192c8cf0666 0x36c416e42a1837a))))) (q (q (q (q (w 0x1b7c1e980bb057e 0x3a6c10a83dd07ce 0x200c4de87271842 0xccc192836f0542) (w 0x211c0c582cb123a 0x22cc0a588cf12b6 0x3192165c02d11d6 0x1fe44de89e30aae)) (q (w 0x24d442382a11006 0x22cc467898112b6 0x241216ec02d11d6 0x260434086791c96) (w 0x233c3fc89e30c22 0xb7448e83a51302 0xb447582cb1126 0x23ac0de897f0cc2))) (q (q (w 0x39c41c642cb805a 0x19e4482836f0c8e 0x29341d48a671302 0x6f44bf89810d02) (w 0xb2c0de897f135a 0x279a16ec02d11d6 0x177458a432586ca 0x91e33c82468bc7)) (q (w 0x9a41c6836f120a 0x6f44bf88cf1302 0xb447582cb0752 0x25ec30b82dc8597) (w 0xb2e46789810596 0x2e0a16ec28b0571 0xb447582cb0242 0x49c1c742cb9302)))) (q (q (q (w 0xdc400880190596 0x185601688eb0316 0x312a329c4570a15 0x26d448e81e102e6) (w 0x1664019849d0006 0x19d433b89050b2e 0x26bc4c186470cf2 0x21d44ad8935108e)) (q (w 0x84446786110596 0x19843fc8a670fee 0xb447581bd12fe 0x2d3c48e46739302) (w 0x21d4339897b0006 0xb447583710596 0x4b46c5868e8ce7 0x1e141648f03086a))) (q (q (w 0xb1c06384d30f0e 0x27c0968ce88d1f 0x1a3c62781550136 0xe3c07b84990a82) (w 0x1fdc4ea8211108e 0x200c38a82c70d5a 0x1ffc3b8863d18c2 0x25fc19b86110cc2)) (q (w 0x24d44ad8981119e 0xb447581bd06e2 0x19cc45982cb10ea 0x22ca04fc45f0c2a) (w 0x3a94759897b1816 0x25fc467809f058f 0x23ac00c8981037a 0x2b7c58e409f805a))))))) (q (q (q (q (q (q (w 0x256c49a838f01ee 0xc34548823d045a 0x1ac4018715054e 0x133c19b86110c7a) (w 0x199c3ff877118c2 0x6f44bf82cb10ea 0x2604467802d11d6 0xb447583710422)) (q (w 0x185669189048933 0x2d3c07b8cf712f5 0x299c001891d1746 0x3acc33387f91376) (w 0x27c4a784991166 0xb2c43a801906e2 0x6f44bf88cf0c22 0x27e4c0802d11d6))) (q (q (w 0x1266016838f11d5 0x2c8424c836f0c29 0x6f44bf88cf0c22 0x27c4c0802d11d6) (w 0x37d204fc9810aaa 0x26bc4bf44998c8e 0xb1a30ac981037a 0x260c44981e10302)) (q (w 0x185433c8555120a 0x26044bf88cf0c22 0xb447581bd013e 0xb2c43a8003123a) (w 0xa9c032869c805b 0x2dac4c0409f8592 0x25ec4e186a7101e 0x8b4130826511d6)))) (q (q (q (w 0x26044828679005a 0xdec07f81e483c3 0xd9425a40ff86fa 0x256c49a88471e0a) (w 0x241433c86810946 0x1fe44f1897f1302 0x2722163c97f0cc6 0x6a43d742c98c12)) (q (w 0x19e44f28a0b038a 0x4ec3a486f08597 0x38746a285410da6 0x169c22784330af2) (w 0x17ec30783990e42 0x25bc2aa84e10596 0x28fc38785db129e 0x24d442382c912f6))) (q (q (w 0x78433c802d12b6 0x26040018875076a 0xb1c0de88eb06be 0x2f9a0f0cf05120a) (w 0x1bb400f8eab012a 0xb40a88ea9041a 0x26f423a839c858f 0x269c3fb880313aa)) (q (w 0xb261ae8661178e 0x21d40168f1f1705 0x1efa1ccc9810006 0x29fa23ac60903ca) (w 0x7c04a8e9f17ce 0x3ac45dd820d0dda 0x26042aa889302a2 0x19ce1328615805a))))) (q (q (q (q (w 0x15443bd847512f6 0x278c7a58db90a82 0x198440187f91422 0xb44ad8935108e) (w 0x21d477a898103c2 0x1a3e1cc88eb0006 0xb1c0ae8e9f1d19 0x1c842aa88931d62)) (q (w 0x99451a8a3f05de 0xb42fd860912f6 0x25fc1da898103c2 0xc43a8ef50d1e) (w 0xb1e339802c82bb 0x7843df822d0c29 0xc43a8ef51302 0x5760ae839911d6))) (q (q (w 0x7840ae82c712f5 0x57600188751dea 0x78604980b51305 0x2dfa163c02d034a) (w 0xb40ae891d069e 0x25140cc8d3885df 0x7860f082f08733 0x62c5908399082a)) (q (w 0xd3c1d182610f76 0x1056016815d123a 0x1a9c4f680f7058d 0xe8c47583c50e8e) (w 0xafc18d8945083e 0xd944c08679069e 0xf740ae891d005a 0xb41a781e0858f)))) (q (q (q (w 0x786163815d123a 0x8b413286e712f5 0x2604163841511d6 0x260a0f0c02d03c2) (w 0x7844bf83b1142a 0x57448e802d069e 0x25fc60e88ea83c3 0x78450383b10746)) (q (w 0x21d40ae891d06ca 0x29b448e41e185de 0x7a163c981005a 0xf5c0c08195192e) (w 0x6560168151128a 0xbbe0168b210f75 0xb1c4bf83b1083d 0x5440ca82ef11d6))) (q (q (w 0xd3c0c581e1120a 0x576016815d123a 0x2e0a0cac34f13bd 0x1620aec98102ba) (w 0x2e3a0f0c3510692 0xb1e77e8b2d01fa 0x15ec121843714f1 0xbbc57e8a7885df)) (q (w 0x1cac4ea82430af6 0xbbe4f787310d52 0xa821a4c35f19e1 0x26044ad893517d6) (w 0x310a150c1bd12fe 0x72c5a980fd09f2 0x182423c8761000a 0x2c821ebc5510782)))))) (q (q (q (q (q (w 0xb416c8cd314c2 0x142098398882b 0xf040ae88b31642 0x25fc2aa84151126) (w 0xe660168981037a 0x2512209ce9f0059 0x2d345b884131076 0xf5c4bd8ce70732)) (q (w 0x256c49a884710ea 0xb4150891d05b2 0x200c35687f713aa 0x1fe42aa889314ce) (w 0x25fc0ae88b30cc2 0x1b1a1ccc981037a 0x182423c80df0ec2 0x96c6738ca1003e))) (q (q (w 0xe946588291045a 0x15442aa88930732 0x247433087f914ce 0x256c49a88470542) (w 0x25fc4c0802d05b2 0x37e0ae88b3037a 0x1a52148cb911301 0x1edc31384f51866)) (q (w 0x3bf40968aaf0b76 0x238414181cb073e 0x21d4002828506ca 0xf044ad88470632) (w 0x1ab43fb89d913aa 0x224c33c85511006 0x57445986610aaa 0x6f44bf829119ce)))) (q (q (q (w 0x26042a0802d05b2 0x5747318b308523 0xa4448e42a18782 0x198440189bd0542) (w 0x37e0de897f01be 0x31440ab812d12d1 0x25bc0328c5f129e 0xa0c31c869511de)) (q (w 0x2e844bf86fb11c2 0x1fe46dc86610ef6 0x275458b86a9101e 0x1ccc39886a7134a) (w 0x43c2a885410e56 0x24d44238003194e 0x22cc696897b12b6 0x23ac1af867902ba))) (q (q (w 0x29a148c98101be 0x224c48e8ad10766 0x1d0c0d889e4814f 0x19e466c83df0ea2) (w 0xecc64c42a186be 0xb448e8ad1014e 0xa8451440a79126 0x24d41af8cd907be)) (q (w 0x29c0ae88b312b6 0x23ac2aa829110ea 0x2602150c98101be 0x154415043998a82) (w 0x29c73189810732 0xa4443a834912fe 0x256c49a88470aaa 0x23ac4c0815d1166))))) (q (q (q (q (w 0x260a053c98301be 0x37e053890514be 0x1032148c3a51961 0x2544de81a50396) (w 0x1bb4331801f1006 0x5447588bbb041a 0x260c01685551126 0x398c4c080a7120a)) (q (w 0x2474001887502ba 0x45c1b042a181be 0x39421b0c68d12d2 0x3d2c5c085410aa2) (w 0x7a1ccc9a513c6 0xf740e586ed1d3e 0xe643a984cd081a 0x71c44981511d62))) (q (q (w 0xa844bf81bd11d6 0x24740018e6310ea 0x211c053890501be 0xb44c0895b126a) (w 0x11c200fc15d1166 0x12f42dc402d889a 0xbc12840a78972 0x25aa06fc9bf06f6)) (q (w 0x1934053415d9116 0x1dac3cb89d90a02 0x12e425b806b08da 0x10dc6d240a78976) (w 0x12f425c84b70af6 0x18242bd87c4837b 0x14942a4801e838f 0x6f60de895e8543)))) (q (q (q (w 0x21bc1d88003122d 0x5742e3866d076a 0xf5e2708baa8783 0x22b2209cdfb0e61) (w 0x257a20ac3c1153a 0x259c15084150b9e 0x148400f441582ba 0x1ab43a08d8a8a43)) (q (w 0x4d42b4879f06fe 0xf0445689591a12 0x1054437810f06ba 0x28445bd895e8b73) (w 0x369c00f879f1952 0x43c2f289590b72 0x22b40ae84bb0972 0x16e620a886f0782))) (q (q (w 0x2bb400f84b90111 0x21bc4a58d7112be 0xf042dc88ad082a 0x284477443c182ba) (w 0x105443783c10eea 0x105637e86648783 0x258a2dcc06b08da 0x16b22ddc3c1082a)) (q (w 0x116c25e84b71c1a 0x18560ae822d053e 0x297c48b834119b9 0x25ac30a89c311fe) (w 0x28443b8843712be 0x119c40187ff0866 0x12dc2dd846d0cca 0x11b61e089630972))))))))) (q (q (q (q (q (q (q (q (w 0x259a2ddc41508cd 0x1ffc3b8863b0c12 0x185625e84b70cbe 0x1df231cc3c112c6) (w 0x172441485fb0f1e 0x258c0ae863912be 0x11b623688ad0782 0x12dc23684330b75)) (q (w 0x11b61e089630972 0x1d3a2ddc45708e1 0x18e600e801b0026 0x7a101c203003d) (w 0x149400f45178a2e 0x806100801e8a4b 0x7a0fec1fd003d 0x135c00f44d989b2))) (q (q (w 0x148e291801e89af 0x7a28ac515003d 0x82400f45198a32 0x7de0fb801e8413) (w 0x7a0f8c1f1003d 0x81c00f420b8416 0x15de2bb801e840f 0x7a2b8c571003d)) (q (w 0x15d400f45738ae6 0x14ae2b2852a803f 0x502294c5650a51 0x18340bc41418a3a) (w 0x87611b821c82f3 0x29b22b2c6791a59 0x19e450545758802 0x2f618080bc8ce7)))) (q (q (q (w 0x1a3e29182090aed 0x21ba34ac5c316a1 0xf5a35ec9170006 0xf5e25d84b9096e) (w 0x19ba25dc5250cdd 0x1b4e1d386c78a2e 0x15c2378c32303b5 0x71a06cc57301b2)) (q (w 0x259c25e84b9096e 0x119c538863a838f 0x27643b9877112c2 0x197c3fb88010ffe) (w 0x15c625e84b9096e 0x21bc150c2a11db1 0xf044728967014e 0x20846ac81bc814f))) (q (q (w 0x6f61e088e50756 0x23941d383ad0d79 0x1af633683c18782 0x17642e181c712bd) (w 0x2a427b41c78d7a 0xf5c363800889ef 0x120405180a1013a 0x252c1e08489090e)) (q (w 0x145c00443d7838e 0x28404e866f014e 0x122424384810146 0x13dc0e3894b0782) (w 0x28c050809d07ae 0xf0424484870902 0x71c4a581bd115a 0x258a053c9670a92))))) (q (q (q (q (w 0x3b9a0dec0a70ae2 0x3ccc4b141c784d2 0x110431c43c1814e 0x17ec2858e3d09d6) (w 0x1dc42a4863b0a2a 0x12f425b86670ffe 0x2422b858712ce 0x121c05389630782)) (q (w 0x27405180a10902 0x9a40de40098912 0x244a5846d11ca 0x232c2fd86f4813b) (w 0x119c630877d0866 0x20043ff87730ee2 0x259c25c84b70cce 0x29c4b1846d11ca))) (q (q (w 0x244a5809d115a 0x18544af400988b6 0x57405389630012 0x136410585768013) (w 0x2861348a46813b 0x230a051c7d11005 0x57643080a78006 0x21e433183df0145)) (q (w 0xdc412d80030756 0x13ba051c67909b6 0xd940dec3c50e86 0x19e4051885f07be) (w 0xbcc15f822910f6 0x1fb40a8886504b6 0x4840018125023a 0x125c14783588147)))) (q (q (q (w 0x195429d801c8453 0x25c04982290456 0x6f20cbc2e7032e 0x19e41b283df057e) (w 0x6f40cb82f6837b 0xc0a8886510be 0x1fb41b8825b10f6 0x49408e81210006)) (q (w 0xb3c02c41978146 0x2b2470089e4837b 0x65c19384db0562 0x54443280a310f6) (w 0xc092811d0fda 0xbfc36f40a38242 0xe6c0e28559018a 0xf7c1b287a30a92))) (q (q (w 0x204c4ea8743137a 0xc40b86811012 0x21940c580090cf2 0x49408e87ed02a2) (w 0x28c2fd81210006 0x4840ae800310f6 0xdb4019800a8147 0x26ec5338ae91bf2)) (q (w 0x2c2cc40c58af6 0x16ec48d812f06da 0x154421e89150b8a 0x299c2a08df919ee) (w 0x1fdc3fc87971376 0xa5c488882f0cbe 0x162c14580090cf2 0x54447b821106f2)))))) (q (q (q (q (q (w 0x4be0a98923124a 0x4bc33080c50ff1 0x844488882f06f2 0x54447b8679052e) (w 0x31649281531246 0x29846cf81c119dd 0x14142da839e825f 0x275427081350f6e)) (q (w 0x10cc4f441978f2e 0x44c48d8a53032e 0x1fdc3fc89bb025e 0x247c2c4866306ca) (w 0x3dc4928679018a 0x248c0a888f706e2 0x47409287e302a6 0x484051886702ba))) (q (q (w 0x9ec2478e48818b 0x4be12d812f1592 0x247c0cbc6091249 0x1f8c06285fb025e) (w 0x4840ae811d024a 0x35c0de40c58146 0x2924491412f9936 0x9ec21984470906)) (q (w 0x4bc17b41bd8fc6 0x196a097c19905f2 0x152437941c18a72 0x23dc1b283dd16de) (w 0x1641478e94838b 0x68404981c50392 0x26842c5812f0382 0x51c1b281350c42)))) (q (q (q (w 0x484433818b01ee 0x123c452837104b6 0x249433c84e109fa 0x1f8c0a888f7123e) (w 0x29ca097c11d024a 0x7c41008059059e 0x1bcc1cf41478332 0x8ac13c8365026a)) (q (w 0x51c0e081a105d6 0x16240de89250a92 0x62c07b84e1025e 0xdc412d812110ce) (w 0x4943f1815111ee 0x4be24788a5023a 0x4943f183710225 0x2a9a089c91b023a))) (q (q (w 0x162c2c6853b0c42 0x1f8c12d81130b12 0x13ac247811d024a 0x303a089c12f1236) (w 0xb3c17882ed015a 0x96c0f8820100b2 0x66408e81250fc6 0x6240d0412f911e)) (q (w 0x12a400f41479936 0x25c0a34199803a 0x6640a8801d19de 0x4943f1812f0226) (w 0x3144928549023a 0x28e090815d0146 0x16f2089c4d908ed 0x24aa097c64f072a))))) (q (q (q (q (w 0x1a449e40b18162 0x43c6b58380828f 0x6f610485728333 0x28120e2c10f1601) (w 0x2456f41c98012 0x9ee0048aae8453 0x1fd2147c00915c1 0x2445442b18012)) (q (w 0xb9e004869c859f 0x2e22176c0090ef5 0x2463142f38012 0xe5600486a286db) (w 0x1b02052c0090149 0x2436243c18012 0x11b600486c887af 0x1de223bc0091741))) (q (q (w 0x2434d44818012 0x121e00487768907 0x18a2244c0090919 0x2465a448d8012) (w 0x12de0048a2a892f 0x32f2064c0090191 0x2447344b98012 0x13de00486be897b)) (q (w 0x1d32282c0091ab9 0x240d845398012 0x15c60048ddc8363 0x36d22c6c00919d5) (w 0x246ce45b58012 0x18a60048dfc8c2b 0x38e231cc00918cd 0x241a3469b8012)))) (q (q (q (w 0x16560048594868f 0x3a5a34ec0090dbd 0x2445b46a38012 0x1afe0048ebc8d7b) (w 0x8a360c0091a39 0x2426140238012 0xce600483388987 0x3a8a088c0090221)) (q (w 0x2479246c58012 0x1b7e0048e3e8d93 0x310a379c0091369 0x240df46f58012) (w 0x12d600484b4837f 0x29d237dc0090edd 0x243f246fd8012 0x1d2600489a28e43))) (q (q (w 0x32b23a6c00911dd 0x24384474f8012 0x1d6e00487ae8e13 0xa223b7c00915b1) (w 0x245b942898012 0x1de60048cc88eef 0x5a3bdc00917d5 0x245d940178012)) (q (w 0x1e160048a7c8efb 0xc0a303c0090c0d 0x2406043038012 0x1e0600487808183) (w 0x33820ebc00903ad 0x2404f478f8012 0xb2e00482ca813f 0xb1a164c0090591))))))) (q (q (q (q (q (q (w 0x2417742c78012 0xd26004834885df 0x2a32004c0090731 0x12e21cccabf0bae) (w 0x283c1f485d7817e 0xa0c2b48b6f0d4a 0xd7c1be872b13aa 0x1176312845c8d4b)) (q (w 0x3b623d7c521165d 0x1d9c3d547bb8a4a 0x148428b84588ecf 0x105c105805a8f8b) (w 0x149433847d1954a 0x1fd6101841a8fcb 0x8f419483350451 0x1ac66b81291282))) (q (q (w 0xec4994829850a 0x116c13485c91472 0x211e10686868077 0x162437c7850cc5) (w 0x188243ac1f70416 0x76c3414621891e 0x7dc41d805883b7 0xf7c25a483b8416)) (q (w 0x1f5405a84169127 0x1332454c1f70416 0x22b61b283df16ce 0x116c3668b4b0b59) (w 0xf8e1f18d468b5b 0x296a459c26f0d99 0xe8c20b841903ee 0x22de262857683ef)))) (q (q (q (w 0x232e2ef85210ce1 0x233e13c844d09b9 0xf4a472c57909b9 0xf7c595405b80b6) (w 0x1f142908a3691cf 0x23be100805891d7 0x142a47fc3df0591 0x20744e149058a2e)) (q (w 0xf9420349178b66 0x35246ea82e7065a 0x47c08c87b4923b 0x24d67a58f609257) (w 0xe0a0e3c3a9038d 0x28d21c1c0330062 0x21bc49349458a4a 0x154c23b494b913a))) (q (q (w 0xbc080869f0a86 0x33dc2cf8d1f0afe 0xe424a7c4370b2e 0x30bc5328e0903a2) (w 0x15544ca49598746 0x26ec3048df892b7 0x2564493495d94ce 0x25664ed887d0006)) (q (w 0x25644afc95b1139 0x7f4291857692b3 0x8a46c7858c92c3 0xa94197834304fa) (w 0x12324b1cb630552 0x3f43d0853d03a6 0x26ec40186ad09ca 0x18e2246c6670ff2))))) (q (q (q (q (w 0xa0413e848d0d3e 0x55c07e8ce892cf 0xa6414d863d16c6 0x122c2428ca10bfa) (w 0x200c35682f312ce 0x39143ff877114ce 0xa6e13e86670ff2 0xf02242c065142d)) (q (w 0xcbc4b3c2291a22 0x2d8c4b182a70466 0x12143fc8e450d5a 0x1d324b5c8030e2a) (w 0x6fc29e854703a6 0xcbc14f8ca1091a 0x12143fc8e4514ce 0x198c4b588030e2a))) (q (q (w 0x1914264863c853f 0x1dc44dd853d09ee 0x200c38a84850ffe 0x8cc3fb89d508fe) (w 0x1fe4722829f1bde 0x116c258429f8cc6 0x136c3da448d8b96 0x3132264ca571962)) (q (w 0xcbc151496b848a 0x1bb43da496f8502 0x38ec779820292f7 0x12a406e805892ff) (w 0x329401b82f905a2 0x6040be87b50086 0xde0a880970342 0x24c04a880d1615)))) (q (q (q (w 0xdc71781851512 0xde110897f0326 0xe6c096827d0d21 0x1632021c4351e86) (w 0xbcc07c8159039a 0x37d207cc27d03ae 0x64e2bd823f0c1a 0x30bc0e88eef0f69)) (q (w 0x1d9402541d794c2 0x4d409882e70452 0x8862e18ac08097 0x5560aa85d702ad) (w 0x12da19fc33f16f1 0x116c2d344a98582 0x9ae13585e28baf 0x1242076c0ed1319))) (q (q (w 0xf40d045e38516 0xd340f9480d833e 0x25fe1d289ea869b 0x140a4c0c1351d4d) (w 0xb9a274c4e90272 0x148c60f450392d2 0x9e40958b969307 0x16ea49bc5bb126e)) (q (w 0x2fd22c5c58b0516 0x8341fc83fb03f2 0x1a1a4c6c1190dda 0x13642bb49a38de2) (w 0x24d438449ad840e 0x1fe4508870993c6 0x7d402c49359006 0x45437141f5840e)))))) (q (q (q (q (q (w 0x15246878d14936b 0x20c291816e9393 0x277e2bd8c6893b7 0xeea4f3c35f1501) (w 0x27ae5b68e210b06 0xf0e1e1864b0791 0xf263278647078d 0x14c44fac4811b2d)) (q (w 0x113479e47a18f42 0x396c103811302de 0x1704341411380b2 0x1aac4e28df8840f) (w 0xaf2500c7330e62 0x148454f4a058bba 0x282e2a488d6940f 0x23541da866f0a4a))) (q (q (w 0x2474365868c941f 0x27544de8a11172e 0x1a3672c87db0fce 0x173c365ca251241) (w 0x3b6454e88be942f 0x235c507889f11aa 0x3b6436588be9453 0x173c507889f11b2)) (q (w 0x23544308a0b0a4a 0x1b2c56688c28d97 0x218446a8a0b0a4a 0x1b2c51488d08d97) (w 0x218446a8a0b0a4a 0x2a32053c0a70d97 0xa5c27e845f1abe 0x283e33588d49417)))) (q (q (q (w 0x28a644f8e47117d 0x23340878c411459 0x172c505816d050a 0x1b2c22f806b1452) (w 0x22fc1ae83b1113e 0x235450780a7074e 0x23645ee87b89453 0x170c468857b1b86)) (q (w 0x283c51488c90bb2 0x22fc1ae83b1113e 0x283e46a80a7074e 0x23344648a0b1c8d) (w 0x22fc50785170a42 0x1b2c1d883a7113e 0x2df2507c8d5014e 0x2204101841f064e))) (q (q (w 0x4d43c680f70212 0x1ac6b888bf09c2 0x233450780a70d96 0x14844648e7b0a2e) (w 0x28a6468860911aa 0x22fc515c2891785 0x227c09a8985109a 0x208c46886091452)) (q (w 0x138429088c90d96 0x28a646a8517119a 0x29e46a80a717aa 0x2a40538d5f113d) (w 0x148446688c91452 0x283c46a86cb0a2e 0x235c50788d50cde 0x1b2e1428b96814f))))) (q (q (q (q (w 0x29e46b8549014d 0x26b2466c67916d5 0x17142c548d58a46 0x26b612f8cc68b17) (w 0x127e24f849b08dd 0x1fc089852f02e1 0x1fe27085230156 0x29a089cb03117d)) (q (w 0x4943d6452f9606 0x2204709839114ca 0x22fc1d180a10aaa 0x57444f86090a5e) (w 0xe5c62a452f8296 0x12140aa8cdb025a 0x1d3425b854900ca 0x19e4141855511c2))) (q (q (w 0x1c74001882306ca 0x231424186ef0912 0x1ab43fb874313aa 0x29c33088030e2a) (w 0x52c52f815c941f 0x23643078a0f1182 0x14be2ff85410a5e 0xd9c1b48c1309f5)) (q (w 0x358446c4a0f8ca2 0x28b61b48efa9453 0x220251ac0611425 0x224a51fc3190aaa) (w 0x1e1479c88c106ca 0x208c0508a3f1186 0x198c08980a7118a 0x29c304852f10c2)))) (q (q (q (w 0x295446148938c1e 0x26f45de88c119b2 0x48405386611006 0x33645cf88c0948f) (w 0x291c4d68a3f1186 0x1554440812103fa 0x28444df88bf0a92 0x227c3308803137a)) (q (w 0x18244688893147f 0x14be053852f10c2 0xf0409e813b073d 0xa6636b83430532) (w 0x180a449ca3f014d 0x29c33087f913c6 0x2ddc17d862c947f 0x1d342288e5b0c7a))) (q (q (w 0x4ac09b813902d2 0x67c0b9817d01ce 0x22fc09088c91046 0x1f5c17687651102) (w 0x2302073c8c50912 0x1bcc50780e71366 0x13cc2918a3f05da 0x25744f087611192)) (q (w 0x224c46889ab08f2 0x2764462882303fa 0x299c4018a110fee 0x15043ff877113c6) (w 0x22042a485511376 0x227c33087f90aaa 0x2362073c52f014e 0x574101800514be)))))))) (q (q (q (q (q (q (q (w 0x15242aa888101ce 0xe3a073c0a7113e 0x22041b78bbd135a 0x260c73d8137917e) (w 0x3141d484fb1182 0x1a0445f86490cf2 0x26ec4f181fd137e 0x200c3fc88811422)) (q (w 0x230c0ae86630f0a 0x39c29788c51046 0x157c05040c5814e 0x93a050c0a7045a) (w 0xbb424c843d0e0a 0x138c2a8868112ba 0x84453089e311a2 0x49433187ad0ff2))) (q (q (w 0x23144408391023a 0xde40538541052e 0x39c05080c50746 0x29c08985550a5e) (w 0x3dc6a540a18a92 0x390c6ed40c58142 0x197c3fc8a6709f2 0x29c1d180c511a2)) (q (w 0x2302062c0a101ee 0x15240fe877b177a 0x3c5c07b80a7118a 0xa5c07b88810722) (w 0x1e140ae83a91186 0x208c06288c30cc6 0x31605080a7118a 0x198c46288230f09)))) (q (q (q (w 0x38451440e7814e 0x1fdc4ea80a106d2 0x1bd2089c0a70cc6 0x1fe4533811308f2) (w 0x208c46280a70cc6 0x23442a880a109f2 0x7f43bd88c1026e 0x198c07388810a92)) (q (w 0x3dc46288c302ba 0x31444f83790142 0xda431840e7814e 0x9401782a48227) (w 0x376c27c80a0804b 0x29c33287f914ce 0x3f418c886082bb 0x15442aa86f51102))) (q (q (w 0x299c07388c51046 0x31444f86650ff2 0x574017822d014e 0x19dc176415d8142) (w 0x13e40ae44998cea 0x4dc002415d8142 0x220405385490406 0x334c1d288610212)) (q (w 0x227c1bc80a101ee 0x57446880e7018a 0x198400487f8818b 0x29c462882301cf) (w 0x23242918168826f 0x2e5c5b680770256 0x844109813d0f5a 0x1bcc1bd86d90302))))) (q (q (q (q (w 0x19e433a84991182 0x7f413d819f0d9e 0x13d42a885490a82 0xd7407b88c51046) (w 0x43c4308103022e 0x27543fc81151102 0x200c50887f713b2 0x31445f86630142)) (q (w 0x2b0c02c415d814e 0x230c74084b7016e 0x1bb43d68eab075e 0x1b3c53f86791182) (w 0x6dc0958edd0bc2 0x2e5c2e4845b07ba 0x85c36c88d114ee 0xbb410882390426))) (q (q (w 0x15042a88db90de6 0x45c1ae88c51046 0x220408788610206 0x5741bd89e3022a) (w 0x27543fc80a106ba 0x200c50889bd0fee 0x29c06288bf0cc6 0x28409b889e8143)) (q (w 0x1dda050c0c5117e 0x2362053c5511b72 0x13d43db40a18142 0x168422e863a818b) (w 0xe3a09bc5fb0b46 0x24b4286415d8ada 0x12e408280f888bb 0xd9414188e1073e)))) (q (q (q (w 0x5640ab87f713aa 0x1fc207cc8030d5a 0x138e0b3812b16ae 0x13ee1d480831409) (w 0xd944d7860f0969 0x44225ac67907be 0x1b7c6f48e8107ce 0xb22088ca11137a)) (q (w 0x3b2c153450d8806 0x15b61f3839c8a5f 0x267414383e51d15 0x1aba2d0c9d913aa) (w 0xd9c35c45a39b02 0x1914186856b0736 0x2c441f283310c7a 0x2b9c21d843d0b46))) (q (q (w 0xf94660456b89c2 0x17862f985f08b47 0x371a050c0a111ad 0x18243fc89af14ce) (w 0x350c02545f18cc2 0x10d41878233073e 0x11443b180430d22 0xa144208b7708fe)) (q (w 0x148c10481708087 0x1a1c04e80b48467 0xd3400345f38a2a 0xd3629181bc800f) (w 0x1fe44dd810f1355 0x167a318c5950cca 0x6cc34b46498492 0xb1433d83cb078a)))))) (q (q (q (q (q (w 0x22820d9c35f0916 0xcf457242c58eba 0xf2e0f888ee867b 0x2432245c9350cc5) (w 0x79c1e046978f46 0x14c42b741d583aa 0x1edc29a8a3283cf 0x296a273c79709ce)) (q (w 0x14c620c841f07ee 0x226c33c8af31129 0x15be41a889c8a6b 0x14d444c86af8a8a) (w 0x7cc1fa8ab08a6b 0x25ca298c3af0a62 0x12144b586250096 0x1f1c3868841133a))) (q (q (w 0x1bb62bd82850e72 0x66a3a6c76505cd 0xfe41e941c38386 0x208e34188f48f5b) (w 0x218674085a10ea1 0x2a7c47a89a31045 0x7d445b482391c6 0x1dc41fc8bcb0c8a)) (q (w 0x13344f287571216 0x208c78488a11cca 0x197447a83dd0296 0x208e47686090cde) (w 0x23cc4118acd11b9 0xc431482397f6 0x224e00188dc9103 0x23ca44fc6091795)))) (q (q (q (w 0xd9446d48bf8a92 0x23061ee83f3073a 0x284c50185830451 0x230e14289d513b2) (w 0x23a409a88c10d0d 0x230644988bf0a2e 0x23165ea8a0b1141 0x232607e85510d81)) (q (w 0x2cd42a08729021a 0x234621b89bb14ce 0x23cc46887391181 0x224c41388c511da) (w 0x145c474852111c6 0x1a1c05a80d9117e 0x28205ac8bf1126 0x33fc745489390a6))) (q (q (w 0x27642df85bd0c4a 0x173c41148c193aa 0x23166e883989047 0x222c41188bf0a49) (w 0x23d405ac0b510c6 0x235e28b866a9047 0x55246cc20d0d15 0x150437980fd044a)) (q (w 0x23be72285510aaa 0x1a2c25b86251c55 0x15442a083dd07ce 0x854203840d13e2) (w 0x1ffc4de89e30ee2 0xcec30888030ff2 0xae411802a925b 0x10344b9cbcb1e6d))))) (q (q (q (q (w 0x1dc4308833b0f0a 0x200c4de82150ffe 0x209c49688f49347 0xae46e802b11be) (w 0xf9c496c0031d85 0x1e145b484070c8a 0x1ffc3b886110676 0x198c40189bd042a)) (q (w 0x27860638cc2935b 0x18f22fcc5810bf1 0x234c4334a058c22 0x28a6001885e941f) (w 0x18f2132c2650141 0x1d84114832f0c56 0xa144b584850c12 0x28ce00188728c57))) (q (q (w 0x181c33b854d0ae1 0xc43b460793e2 0x28fe766839093e3 0x74009801b0859) (w 0x29361cb8406948f 0x28212ec25d0141 0x148c2b948b39166 0x29963088d2a94c7)) (q (w 0x138409a8ae316dd 0x23ae47585ce94db 0x29c609a8a211dd9 0x29ce4c485db1175) (w 0x2c5226dc4db0141 0x28253ac2730b0e 0x27140bc426f84de 0x27d20bcc7590e62)))) (q (q (q (w 0x115c4724a7d8372 0x1a6c19882e691cb 0x2522198cabd07c6 0x45c68043e38c1a) (w 0x252619b8d908d37 0x2102280c6d50a01 0x27544e346d580c2 0x271e33287f713b2)) (q (w 0x21ea540c3711851 0x341c6764a838a92 0x80c22881390de6 0x1544240885d0ec6) (w 0x21a422f85410aaa 0xe7c4018715102e 0x19943fb89d50c9e 0xc0419a84b69513))) (q (q (w 0x118457d82a704a6 0x4f400080e11492 0x120424386d70e02 0x200c38a85410aa2) (w 0x2c24142839f036e 0x113c33287f713aa 0x1184544886c88c3 0x19341bc881710d2)) (q (w 0xa141ee85810b06 0x1fdc4ea864f1612 0x11b43c444618cca 0x2a0c23046d789a6) (w 0x28d43fb89d90b7e 0xa1443d86d50cca 0x378c789886488c3 0x200c4ea87150b66))))))) (w 0xefc33182850fee 0xa5c32e846110ce 0x8c3 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,532505),(2,837757501822672937),(3,869297544299356313),(4,15385147543714628182022),(5,1338767792904755849467804898082820),(6,89070240825441),(7,1026915284316102803),(9,14631403653),(10,729666712316706881),(11,8782464117575845374360839639957508),(13,14631403667),(14,14631403683),(15,13959954528),(17,2804112281281264459785),(18,1333088032240345093),(21,864790092890669101),(22,1044959369504800839),(26,15384913344988327419909),(27,1144020420774961309),(28,900812295524974729),(29,69217792390001097794855014),(33,32704556153699154138560052820191748945190229950468),(35,8707908163813707972808),(37,487301464701726523923571005799155542048772),(38,68613218786218541195608166),(42,1121522214451314790),(43,4464598510127704023081),(44,11678236816),(45,869297544366473360),(48,2941049),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,9740205152083120300036),(58,6789181034780523896965),(63,56831393336777907418676793794458550359),(66,495233748711197223085636001940),(67,3300646413296486369713160960711797353442492420),(68,12101501001654193168409),(69,6085460716632877279920251086323741),(71,5903665253400882323589),(76,1333126515751460900),(78,972888033383817312),(79,402905289539025931357409701774122247405574),(80,1409068),(81,864790644794761260),(82,1823983139865886726),(83,940927521756982620511921029124),(84,136904567095398),(86,131403519107230),(87,1117020814115668071),(88,97318323159199),(89,102816283893919),(90,140204444123188),(94,202317387784239),(96,421999318507146011408559947161235359842308),(98,1860053722890387477),(100,767542773920580879481858818052),(108,14496702560),(111,762659319474213650280518844450),(115,4612230990269740556294),(118,104466155217043),(121,14363025563),(124,513161761391522129892451115279446395912198),(125,68726255165485),(127,983017482207241834321506705414),(131,30528402540073993197748232),(133,11363649242107861999621),(136,130869946512859810582732806),(137,170426852614163),(148,10920801280799883444249),(151,1612345296145506327),(155,111229920192670001940709456),(158,93702007797175801845317650),(160,968384431072108646),(161,534855083523274103454310801556),(162,86871620378770),(163,252565762612883706233334513673),(164,117658348609682),(166,1612428861244219433),(167,8120606745),(168,102815948365981),(169,136901345747107),(170,46524927122264234894378948426043916294),(174,8449559144798098718866),(177,1026904284635504661),(182,13423403111),(186,1860019083643396115),(187,207262304419888),(188,454903698498691117),(189,562193327265861663952377045139369488449555),(199,12544240881518514544669),(201,544992186539024425),(202,869299193835266217),(203,105560431960128),(204,22064851788045168050208793),(209,842261651541622931),(211,140200283357359),(216,427414925790639929054189556803002207272983),(217,427412432615927460145371988204940930629636),(222,118760209064032),(223,881443836926966516547156230148),(224,124259512238235),(225,7895927125809864802444),(226,544964695325704217),(227,1031423831812808851),(228,21762362033678585266511876),(232,1144013822027341973),(233,544988883306356756),(234,14462684238689358585862),(235,1144040211783000221),(236,563005484597583892),(237,17114185831),(239,1441205211435065373),(240,97318390276254),(242,119989614136321549866778630),(243,1585320401255923744),(248,88521357631584),(249,106114550341785),(250,95668317397088),(251,869299193835233376),(254,88521223381088),(256,88521223315552),(257,106113677893728),(258,1148554807130677429),(259,140203370537062),(260,106113677860960),(261,106113677795424),(262,140200551866512),(263,11400574281844173340708),(266,175926222905389),(268,4612118411824532512793),(269,66524816064557),(270,124825317383253220443627555),(271,8560307172579944472678),(272,1121506821087109222),(274,1261042532360593428),(275,11476992167),(276,19948973277232295430979588),(281,60755643707594021924831328),(291,68727597391917),(298,56631627259949),(302,125905155678252),(306,125905424130092),(309,1031448572972048517),(311,125906229436460),(312,8449514104402369257605),(315,1117020815994978407),(317,31133492715769044853112836),(319,16711630906),(321,170428261982233),(324,1535775305246121990),(325,92919941062758),(326,96218610196582),(327,2324550989006577582086),(328,869294245495906437),(329,95668787273831),(330,9187509965941025841255),(332,65138459464246824757231399007514935302),(333,2454421655248674048654661052923910),(334,1333091881000968227),(335,2454421655248674048654111632728070),(336,136901345615997),(342,455615435660289574526656888980),(343,767588112586946646435689562162),(344,14611532742963090702365),(345,6789194545579271716903),(347,69218419556783805007446152),(348,60755311598653848641806438),(349,70125113998057619821215897),(353,1031430430090764457),(354,445709193491759224618117136429),(355,59156325196633316703750352403414851590),(356,4464409339151407030278),(357,20771378172080639769551527132409298950),(359,309517956370640773950334025734),(365,208915598368813),(366,60755311598652749063069798),(370,9187505468939475034215),(371,1783450743219552262),(372,53199119357137855168643125),(374,1783483732595408962),(375,3800484171886341849094),(377,19948788832309556472315908),(378,2028404381750012643538557139468292),(382,463926290916220973),(385,255046176126303465952711483398),(387,66524816039984),(396,869294244891959449),(399,8338788606713825362083),(400,195719848370212),(402,1860055372158091323),(405,188022327369750),(408,14611262511589399945222),(412,164712783817983090487314029104781238353926),(414,1657384043010170897),(415,10920936398134553223176),(419,158471136067117589551607054342),(420,37783396272293013977636870),(422,110513871855712),(432,119997251088368065889583110),(438,765073241440473391080256208902),(449,169329421623301),(458,1751925545827958790),(460,1121522212572176486),(477,2028404381750012634529708617285636),(480,1765436344710070278),(481,1414164371814563866),(484,1414184712981143578),(485,95668317429856),(486,16643981341),(491,1805968741356404742),(496,9150652539580336504876),(497,1657380193578623017),(503,3726679192189721223204),(504,544992186539089965),(510,9372067511658098139238),(511,106115020169379),(519,14362927207),(521,1391672765245423664),(522,2695289),(528,89070240825411),(531,1396168115448356895),(533,108312768168068),(534,109412279795844),(535,116009349562500),(536,124805442584708),(538,1769950940862922756),(543,11953940561512800755716),(547,112163609419908),(548,3984960646211776692265),(549,74961813094420548868857904),(552,179226167279687),(553,179227241021511),(554,179227241136199),(555,118210990497894),(556,14362935495),(557,15369789542),(558,986407080080064664),(560,54709501692756412823052312),(566,1841997538375368710),(568,1044959371652808806),(569,15385134052159145861155),(570,119990499737670222782545926),(571,1837526928123854914),(572,1603350193598963717),(573,7933005282983690838118),(575,170426852646931),(576,1769972933713297474),(577,1806001730732261442),(578,1333088032240377873),(579,1751958535203815490),(580,1824016129241743426),(581,4612230990269740589062),(582,1121527164468248678),(584,120407396073604),(585,89070240825351),(587,14500744178934429007908),(588,1783494180170465346),(591,1477240606329217032),(592,107605466447052119063502884),(594,102262970998904),(596,17614096549201299390633528289851998214),(597,114912388055181),(599,13423386765),(600,1071984269830963302),(601,136902688022681),(602,4612230990270546010118),(603,262470491963644309505084358662),(604,237703832053155936910962720774),(605,136901546942560),(606,1783460091014545414),(607,70125667436400930001584260),(608,9408857408767146664038),(609,6490633545776634918179284158095366),(612,1144015472569983129),(614,175926223028265),(617,12396644407632368042000),(618,1071984267951915110),(619,114912723607648),(620,114912455172192),(621,101167217795116),(622,1071980969417031782),(625,455610297135174820404750958645),(627,124825391345892443556487218),(628,188022797295635),(631,226503757905961),(632,1031423832416788613),(635,56494400853596813832213024607607767044),(637,69218419579303452411723929),(640,36875853483470836132790322),(641,1338770269389334223521617679613958),(642,7261357683376508504022022390677508),(643,436896997308899359),(646,36572441306323378321498118),(647,1657385140911210513),(650,119311441666144),(651,136903762042976),(652,119311441272928),(655,125909316288644),(656,136903761928288),(657,119310501748832),(658,136903761535072),(660,1117012018962432097),(661,977398780306587745),(663,732940295017587030204640067600),(664,140200685936793),(666,8412584585258840055836),(668,19345137664821423367127046),(674,136902151053414),(684,96725650673923516201844767),(686,1144013822027309205),(687,563016481123377188),(688,1576312652513886238),(689,106398385283835412284178462),(690,4612140914428902522921),(692,1391665617010106388),(693,2256089380170781099071503422500276892527598042333881835526),(694,1396151621968453654),(695,106113341906972),(696,6490633545776634918179284158119942),(697,14496825440),(698,58337054131051667529867317),(699,118761215754336),(706,11274616861),(707,128108474212454),(709,968384432145981542),(710,19948788832312304915841028),(712,162730875363336),(713,99517815881786),(714,6896781869252722862459653458173958),(718,13134568224770857787428),(720,227056063881263),(721,1396176911742681135),(724,8707894634869326946406),(726,1062975417147826278),(728,16040468583),(729,1396172513696243753),(730,119697676230361338300080194),(732,4464472393944773500953),(733,8560307181928007909478),(736,131407277514854),(737,136904835670118),(738,128106594902118),(739,136904835407974),(740,128108473950310),(741,136904835899494),(742,140203772993638),(743,136904567357542),(744,7969961829224621981798),(745,1031442525658071142),(746,7464738891120019512143089597186096),(747,1062977070777532518),(752,1860047676180676658),(753,8080435104440829116518),(754,136903627710566),(759,1144040213863538790),(760,68727597736004),(761,1148536115969925216),(763,8412580083309285474341),(764,1891570674280390701),(769,208915598762085),(771,67798335892999504806327216739344293894),(778,7707625161601091249870353375412230),(784,15906668763),(788,28682973269609710580374689862505882422717125361670),(789,61151709076823316137538308929512218647),(790,1648378493627318318),(791,59156649995001017620999704524785786916),(792,56498437102628866890431573204974903302),(793,1121526064956604518),(794,14021128846212858224676),(795,1121524408641626137),(796,224307486400578),(799,1697917539570991142),(804,13134568224770857803821),(809,972895731106521190),(820,3984960646214058582054),(825,4612172441275964211226),(830,1333121018059104294),(838,18278852516533342874463074383915425798),(839,936859236364918880),(840,14499438098204019703812),(841,12101501001654193037329),(842,1121506821087338598),(843,1441254143661973552),(844,14794586003383372529668),(845,1878056573507805189),(846,237698391407338813264566026246),(847,15089733908562725355524),(848,13135468948546837192740),(849,14610114065644726231046),(850,215420911825724508772061315078),(851,3449141),(852,3481897),(853,3514709),(854,3547417),(855,1121502421430009884),(858,3252489),(859,3350793),(860,6936836652629852321274109764878340),(861,3219725),(862,15089873537195483340806),(863,6287762398648417132700525083623428),(864,30529029805961730265759748),(865,129660319644891343849947155),(866,29015916919841163728584713),(867,136903627571296),(868,6490608786370463900501393728012294),(869,1396172512890789910),(870,1062975419631042662),(871,1878068121400131634),(872,1715938534814793778),(873,1121514517668733024),(874,544996034964398121),(875,237708971094869592689223008262),(876,3252503),(878,3350807),(879,1072086601833347573243160272902),(881,3726634156192105267220),(883,563016480653221924),(884,8449410519962276364451),(885,1067479020399337619),(886,8438113775672696861977305472507910),(888,16040583271),(889,262470491963644302907209203716),(890,59153181363716072838296355213930446852),(893,7708107968794513469805570184945670),(894,7708107968794144530410048858595334),(895,3481959),(897,3219749),(898,3252517),(900,126041880452160737409081350),(903,1121522215726424217),(904,463906499304169508),(906,3547433),(907,3219755),(909,17046896705),(911,1603340297994346537),(912,29016544167688114276597769),(914,3481901),(915,3547437),(916,1603350193599430724),(918,544994935318323236),(919,32642952709671524061315084),(922,136349643374657),(923,188022797295641),(925,3449143),(928,3547447),(929,3383611),(930,3416379),(932,6287710403050372086551845613469700),(934,1472702368930988038),(935,1783485382601162818),(940,1387164214527172653),(941,237704134395291305010513772550),(942,4464598511229094699049),(944,1603340847750127651),(946,3252551),(947,2875719),(951,1805970391362158598),(952,3481969),(953,3514697),(955,6247291674973874257798069905047556),(956,299610506125025702532541022232),(957,13909408048055306428475),(958,8782521062515531727418118790938648),(959,3514711),(960,6896269359053738382663893486051334),(961,56631627194409),(962,13909408017818669260806),(966,3025572286608399564808),(967,37783396272289715241459718),(969,3121461),(971,3383639),(974,3219821),(976,841831266790481123805774462996),(977,175926223003696),(978,900808995714924616),(979,61146678561387988617476065163821121542),(980,119696643086572628044152862),(982,1148520721263485098),(983,136904567234656),(984,3514721),(985,756693807639068712),(986,139648849559684),(987,1860053722890649650),(989,136901345615968),(990,3449189),(991,563009333827641380),(994,136903761911904),(996,1026909785281298532),(998,729668911339962396),(1000,7121285486749087539296),(1002,106114751766686),(1008,810737003167514676),(1009,864780198695960640),(1010,1121523862913359968),(1012,170435509895190),(1013,1116981777828708472),(1014,729666712316706840),(1015,89070240825468),(1016,170428463489046),(1017,8412471988114417819676),(1018,869299193499590752),(1021,124259512262803),(1022,1396172513494769686),(1026,1026913082406707240),(1027,15237560102869279588402),(1029,20804157447),(1030,87971467575429),(1034,97867407704196),(1036,8560307172579944448102),(1038,2548021),(1040,136901547073638),(1041,16711581748),(1042,8449577170191053504614),(1044,732891635790322096520294506519),(1045,17114292327),(1046,11806353092075116109849),(1048,8781695138458540515430),(1049,292766414929051668),(1050,17114341479),(1051,9187509982984194261094),(1053,1148524018656919648),(1054,8449369985366539518054),(1055,9408960980014106779808),(1056,1612349146651205673),(1058,1031433177661751398),(1059,17114292368),(1060,1148522371134931047),(1062,136901345747046),(1063,842268249416818790),(1065,1148524020201005216),(1067,968389382095683686),(1069,69217792367483099657945190),(1072,6912745519),(1077,7121298991500185829529),(1079,4612230990270545764358),(1080,13209264933140576059433),(1082,106114550341728),(1088,98966247579700),(1093,2089063),(1095,12885696576),(1097,1148524020200898604),(1099,64683287197444554772152345),(1103,13577366643735498661936),(1108,9408708773486634737760),(1110,56629211389993),(1111,119860459012136),(1113,8707894637618642337836),(1115,118757994004561),(1119,12080390196),(1120,1860126840749342758),(1121,8376907544249057701233248023216132),(1122,136904566841446),(1123,169328347856921),(1124,309515538851151002417701634052),(1125,1121506820483260512),(1126,208915598712891),(1127,1071980962973802535),(1128,126035128835754914870403078),(1129,1121501872479477824),(1130,110511187435616),(1131,136904768675936),(1132,140203705983120),(1136,170428262113321),(1138,8781618563517690724451),(1139,463906499706855465),(1141,1121522212571758688),(1143,2556412094458193992617306003843190511270073978845671899142),(1149,837758600931737658),(1151,4464409339151205703686),(1152,1261042532360593416),(1154,1121514518809722976),(1156,1585320401456734217),(1157,12483231802),(1161,10920927381589718278152),(1163,3800322045599096840228),(1164,119860459208768),(1166,14611262511589399797766),(1168,463906499908247593),(1173,1144003376331301013),(1174,237708970688924122330475757574),(1175,1540287703248609305),(1177,8560320698774136848516),(1178,13909408017817864085510),(1179,767592950393374635976809037877),(1181,13577258555143807836205),(1182,3763523139640452431888),(1184,1333090231465041928),(1186,9187509974188436955232),(1188,1657385142790234153),(1189,76773873797883526528909318),(1191,881516070650809622828257878022),(1196,17047134377),(1197,2080797),(1198,1878069770868785172),(1199,2080924),(1200,936859233948999776),(1201,6004286518421780538982194646941700),(1202,136354073247864),(1203,46524318605406657152520180476988669956),(1204,119988322805682997972582406),(1205,10920927377740957687813),(1206,1031427131153162388),(1207,162730875363364),(1209,61146678487097079076730896824938987526),(1213,9371801776188862734468),(1214,864793391426134080),(1215,7121298995898702078105),(1216,66526762426393),(1217,60755311598650549368684640),(1218,3984960646214058582038),(1222,9408681745840482754707),(1223,16040419431),(1227,175926223028269),(1228,175926223003693),(1229,105563586273344),(1230,196819494387759),(1231,1391668915545382937),(1232,36876037982434019693109270),(1233,7646777927651832565840267419254790),(1234,3416373),(1235,66524010659860),(1236,240186362219948835941935947782),(1237,12544330965057813422100),(1238,37783396407404851894788102),(1239,68727665008748),(1240,1396163717401821215),(1241,208915598770235),(1242,30528587007530124999688221),(1243,544994933908971565),(1244,105565935583377),(1245,3416405),(1246,3547457),(1247,20669964308),(1248,74960522115102357576745112),(1249,169328750534692),(1250,3481957),(1251,7969961780290247254057),(1252,89070710726753),(1253,14647012050793696116740),(1254,7464639820250982215698996388921368),(1255,544991083806138388),(1256,49187358555249879101433845951009718276),(1257,66524816064544),(1258,3383607),(1259,2629943),(1260,3383655),(1261,60755311598650549368701024),(1262,933433086414381757138613772294),(1263,1603338098971320356),(1264,1477220814649827345),(1265,3416445),(1266,563009331411771440),(1267,3800484175185682210836),(1268,1031432078418583654),(1269,3991973601328988202465252016508808760349736964),(1270,169328750534676),(1271,169331569106985),(1272,125354526933057),(1273,188022327394323),(1274,32040076422541273087885342),(1275,2531449),(1276,118761685459091),(1277,1387164214124494893),(1278,1387137825644060713),(1279,229252738228249),(1280,1391671665263935508),(1281,13209264933140575862806),(1282,1657393389731446829),(1283,136902687375456),(1284,454911396019609620),(1285,9187509920855679639577),(1286,1333094629780037670),(1287,1121501872478748696),(1288,3547445),(1289,1612349146651181097),(1290,1148524020201029789),(1291,77078208510424383530377257),(1292,1071982616738316390),(1293,3449209),(1294,119988433544692036161126406),(1295,563017031013466160),(1296,14499438098204489588742),(1297,9187509965941898420326),(1298,2089023),(1299,125908175700131),(1300,92369177813032),(1301,30528587048073517299081222),(1302,227057339219987),(1303,8560118009301034098824),(1304,1657464863356452912),(1305,117657945423937),(1306,544996034964373545),(1307,9187509982986476257382),(1308,8449514108801221181593),(1309,833265447134494760),(1310,833265447134036008),(1311,74961850253654614978216056),(1312,833258850064728128),(1313,833258850064728116),(1314,1121506820281802854),(1315,14631403719),(1316,66525956964372),(1317,463906499304202281),(1318,1441187618108006423),(1319,2924665),(1320,7121258459103539544200),(1321,186922815750164),(1322,106115020038291),(1323,101167217713299),(1324,1121506820483260569),(1325,106114751733918),(1326,1121506820281933977),(1327,17114341563),(1328,125906430894243),(1329,110511657263200),(1330,4612235486722341052452),(1331,3416421),(1332,3023205),(1333,454916893577682985),(1334,391851654649364505),(1335,136902688022697),(1336,6936836650513678707587106868469766),(1337,1121524408642207784),(1338,8449626709787826757734),(1339,170428463489062),(1340,454917442998018084),(1341,30528992813381748808515604),(1342,32040076422541273087885335),(1343,95668317429913),(1344,125906229420180),(1345,10201341976),(1346,544992186539253796),(1347,169328347742228),(1349,66524815949856),(1351,1441187618846277664),(1353,136904768676041),(1354,99517413482644),(1355,1144051206966386752),(1356,66524010545172),(1357,1031432078150107238),(1358,68726255165481),(1360,454908645898338309),(1361,869297544232247449),(1364,6085460710890110692861538700902412),(1365,136902687924377),(1366,47832916992025),(1369,981887535050760355),(1370,8781695132960982376550),(1371,864790645600100416),(1372,81921736876082),(1373,58337054131054968615149713),(1374,175928370536465),(1378,1414197357566189594),(1379,1657385139233234953),(1381,136903694557286),(1382,136903694753945),(1383,104466155413667),(1385,196266382737444),(1386,1062975417483559014),(1387,4612172462717044957220),(1389,9150400305012298367096),(1390,188022797295638),(1397,136903694753973),(1399,76770700660638330011238416),(1400,534845713204154164546376376356),(1401,68727665008741),(1402,102816686710948),(1403,1657439570226421801),(1404,563016480653221933),(1407,14021128846213328445476),(1409,8120606740),(1411,68723839295533),(1412,1396172513494843433),(1414,1333157301674344456),(1415,1148520721262895167),(1417,66524816039981),(1418,8560320698774203957381),(1419,3514649),(1420,3088665),(1421,107598862544213225643982853),(1422,4464440851152175808532),(1423,12483649703),(1425,207261901692953),(1426,1477236208014245896),(1427,1531268957846544409),(1428,66524010545177),(1430,10330505466592283009044),(1431,136904567357641),(1433,136903627645081),(1434,1531279404482240532),(1435,175926222856224),(1436,13135613059884407619604),(1438,12101528036447238037572),(1439,1603340847750389796),(1440,1603340847884836937),(1441,869295893890916489),(1442,1603336997580415017),(1443,544988885588221977),(1444,3800322045598761295880),(1446,1031423832416952468),(1447,1031430429688086697),(1450,544994935452770340),(1451,2547833),(1452,563016477431930921),(1454,815249400700018821),(1455,14021128846212858413101),(1456,2433145),(1457,1261061224058265608),(1458,32644723700687040875364377),(1460,66524815925280),(1463,1396163717401821209),(1466,1477234008990973960),(1468,1333122117772058632),(1469,1387164214124421140),(1472,20669964324),(1474,3984960646212581957673),(1475,20670881845),(1477,1261037034869563400),(1478,66524815892512),(1480,68727597735995),(1482,1878069770868596777),(1483,170427859386390),(1484,3984960646211441074212),(1486,10920927384338698674184),(1487,102816485245076),(1489,869294245227561108),(1490,175934678769712),(1492,1121495824360308884),(1494,31133308234820811571667012),(1495,4058770141607484850249),(1496,1261021640901419016),(1498,1261055726097432584),(1499,8449590678241492107427),(1500,14351864145614343290884),(1502,842261101785809043),(1505,12544240878769735639065),(1506,1531393206217252869),(1507,8120606756),(1509,1657384043010400304),(1510,188022327394326),(1511,62870636635070971071570060),(1513,66526762426438),(1514,136904567169193),(1515,66524010618921),(1516,169328347815977),(1517,1026913077574344741),(1520,544964695325777961),(1523,6899870508621260685452),(1526,66527231909929),(1527,869291496448458905),(1529,106114684551231),(1532,13135613059884743163924),(1535,7969822190145161560087),(1538,972895730300870809),(1539,10330361344806667599889),(1540,2398315447853504561184),(1541,563016480653156393),(1542,10330613552982870114321),(1544,17113669695),(1547,106115422715932),(1548,140203706032315),(1549,8120606749),(1550,66524010659865),(1552,1441187619047579689),(1553,4612181469918313087024),(1555,8560320684479412084900),(1557,2251510887994791519974630409420804),(1558,118761685434439),(1559,101167217746067),(1562,1333091330976694280),(1563,815249400700051589),(1564,1481701871268823048),(1565,815249948643721340),(1567,1121464483781984328),(1570,1603406818917769252),(1572,911234489611508778457467584558),(1576,10920801280799883427865),(1577,1333090231464960005),(1583,136904567349449),(1584,1657393387718156329),(1590,233662260805680),(1592,22952984583),(1594,8560320698774204096645),(1596,70126146975193350909665413),(1597,47830433693703),(1600,13134568224772871004201),(1601,140197934325906),(1603,202317387407369),(1604,3984951637365066637382),(1605,3800484181232996130836),(1607,153933305774087),(1608,9187527992980495990848),(1610,11363649245406598373396),(1616,195720251220004),(1617,810733155279609988),(1619,169328750534681),(1621,6051198665896525602885),(1624,828761848849571973),(1625,1116992225403764856),(1627,1540348733660561433),(1628,227057338966075),(1629,1657384043010138129),(1631,99516809453715),(1634,1947311887884293657978207954206726),(1637,1333162799232499748),(1638,22817562644),(1642,3448953),(1643,10920936402532599889945),(1647,74960485181075215837495444),(1650,69218087537911223741988928),(1654,1333091880732508165),(1658,10330361346456203501573),(1659,13135613063734913212436),(1662,105564659392553),(1665,1031427131354554541),(1669,10330361344806667583505),(1670,10920675176161690656776),(1671,729669461565677692),(1673,14631403644),(1677,13134644787066249257001),(1679,1603340848153272388),(1680,89467631815305588562509832),(1681,68727597793339),(1682,10330325317109160247304),(1683,111234678898645480428142638),(1684,4058747605464788647977),(1687,563017030409199652),(1688,233653469315120),(1689,188022327394329),(1690,10330568534579856220180),(1691,815242252062261292),(1695,212947450041573385342862540804),(1697,10921017449733505187857),(1698,4563836947),(1700,175928370536479),(1701,1031430429688012948),(1707,136904567095465),(1711,463918595274252313),(1714,13171304057792448725017),(1715,169331569106989),(1716,55616491376532992417751176),(1718,34088417435670),(1720,454903698095939609),(1721,8560320675682312167557),(1722,10920801279150615986201),(1725,31131795435154886860505108),(1726,3726679199885497278489),(1727,13134568224770857803817),(1729,869295894494970001),(1732,1049464070926041191),(1737,1657385142522028080),(1738,136904567234713),(1741,53332152852505),(1743,1067479020399337635),(1744,842272647463247916),(1745,842274297536028825),(1746,33249260510078235318992964),(1748,14315015690164528848900),(1749,169880855437337),(1750,10920711208807604494344),(1751,1585320401457192992),(1753,66527231909933),(1756,25502392427),(1762,4612140911130032021512),(1766,12483043386),(1768,136904566972569),(1769,1531279404146696212),(1770,1441205211434917905),(1772,102258474131485),(1776,136902688120985),(1780,175926222757905),(1783,544961945942671396),(1784,169328347742237),(1785,20669964317),(1787,544994935318143012),(1788,13135613063734913171476),(1791,1603350193733672996),(1799,982944340424173133789904551940),(1802,11363649242107862163476),(1805,1477288985042165768),(1806,36875853451942889156657174),(1809,237708971094869580593655521284),(1811,118761685827763),(1813,1657385143259897873),(1816,534854781291796676850608128145),(1817,8412273784101080997913),(1821,9371788257693265010836),(1826,1878056572702367749),(1834,195720318328899),(1835,136904835653801),(1838,454899300653506601),(1839,1396163717401845785),(1840,454899300653506605),(1842,810740296265924657),(1845,136354743648365),(1847,66524816064560),(1849,544971293200916521),(1850,10920688686960707117073),(1851,9150314730021503279224),(1852,15952379012785535331404239574199746564),(1856,21475369007),(1857,175938973737005),(1860,136904768495769),(1861,170430946590758),(1865,9150400301163202388088),(1869,1441187617906696224),(1872,7379400247656378327068),(1877,55617007930405251917725829),(1879,7084364968756828586048),(1885,1603336999258103813),(1889,237708969987889299084955287558),(1890,20804255751),(1894,9150616484391481917560),(1895,292768064196575261),(1898,1121495824964198548),(1899,1121495824964231321),(1901,8043622687135627444370),(1904,983017480915911197966488092676),(1905,1387164214124494853),(1906,101167216762901),(1907,828761848245592211),(1908,20669964313),(1912,1031425481885556869),(1913,2080865),(1915,1121522215793533081),(1916,186927177818165),(1918,1261030437799796741),(1919,2760969),(1920,732920956631763835270667206681),(1925,815240602996146204),(1932,1540287703718486089),(1933,196819964190787),(1936,74960190033175534646796408),(1937,815244452360765564),(1940,1017933924859789482),(1946,614070551504712691205977292920),(1948,6899897528018926927900),(1950,188026622500934),(1952,815240603264786556),(1953,118788399055734678080241668),(1955,111233572112012157292773392),(1956,162738995732487),(1957,20669964307),(1960,842272647731814548),(1967,169328347815941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e42c185510eed 0x1c544f18a13004a 0x200c3fc89d91422 0xa1433089a70fee) (w 0x205c4348a8986ba 0x1186230887b10c6 0x2a360948ced1a7d 0x72c3328b1919e9)) (q (w 0x8a43fa841b112a 0x24e4193832f0686 0xe7c74583dd0b06 0x2a323fac2850c9e) (w 0xe7c09a87f516c2 0x212c49c828508fe 0x1fd65ab85830c9e 0x1fd46948a251315))) (q (q (w 0x1b5448f8a350c9e 0x121467688c28feb 0x27642d087151e36 0xd0414287f71006) (w 0x11ba3fac7f50cc6 0x114415284cb0066 0xb9c461876500be 0x4c42c18a8d065e)) (q (w 0x16fc242804f026a 0x11fc5018f1b1426 0x27544ec87150ee6 0x199c3fb88031002) (w 0x1fd623082850fea 0x1144098832f0e99 0x280c2c18053151a 0x11fc78d8a130b7e)))) (q (q (q (w 0xa1424289d513b2 0x230c01089328e9b 0x15e4057832f045a 0x284c22f812919ae) (w 0x19743fb89d90e9a 0x2d8424287f5052e 0x280a057c461050a 0xa1409a806116ae)) (q (w 0x276478d80ae8e9b 0x198c230874d0fee 0x18743ce86b2815f 0x190c061849b0a5e) (w 0x11866c982a70c7a 0x14fc6ea84a3096d 0x200c4de83e5135e 0x280c0db804f1e36))) (q (q (w 0x284c2c08647050a 0x21044c489d510e2 0x126e33187f713b2 0xc644bf822d1995) (w 0x2a2444a88ed0947 0x262424d891f0a9e 0x210478d8b61015e 0xf741428a03009e)) (q (w 0x1fdc4ea89d910e2 0x3bc43f7449b8cc6 0x23cc1d28a5514c2 0x1524492849b015e) (w 0x118418082988937 0x26fc089837b13fa 0x944b486910b6a 0x126c4df837b0226))))) (q (q (q (q (w 0x28445b080af0296 0x1dc43fc89e31006 0x21c44208f1b0ffe 0xa144ea8a03009e) (w 0x16042c186470c9e 0x198c3fb89d91426 0x1da435b852e88c3 0x364c321845109a2)) (q (w 0x16061208a988937 0x1a42b1876708a1 0xccc24d45b58186 0xcfe2da833e8937) (w 0x1144000846313a1 0x1c1c3b48563027a 0x29423687ab0db6 0x158e142833f07ae))) (q (q (w 0xa8c676870304a5 0xa142b1840303aa 0x44c4e541d587ca 0x1434676891d134e) (w 0x4f40708b028807 0x100c19f83d70db6 0xf940db804f050a 0xcfc24d81d4867f)) (q (w 0x26f45b080af0296 0x1dc440087b11006 0x16fc4208f1b0ffe 0xa1450181b7009e) (w 0x118450985830c9e 0x1fdc4ea89d910e2 0x242417341d58cc6 0xd0467682a71396)))) (q (q (q (w 0xf940ea813909fe 0x13c0db858308c2 0x3c6c50985bf10e2 0x27544ec87b11406) (w 0x2d8433187f71002 0x1ad417341d5850a 0x2d5c0308870867f 0x100e5db80a080c3)) (q (w 0x1186227863f0cbd 0x30c231833f0a5d 0xf941a08643054e 0xa4529433f80a6) (w 0xa3c25e89cb004a 0x26ec40187150686 0x39e2014c6610ff2 0x190c676860f0186))) (q (q (w 0x200c38a80290c7a 0xa633087ff0ee2 0x96012803314a5 0xa3c25e80339396) (w 0xa415282a70686 0x75448d84610272 0x160c78d87f91376 0x6dc19f80531426)) (q (w 0x27642df8b571406 0x1c543ff87710fee 0x52c03086611006 0xca014c285015e) (w 0x3c6c3fc89bb0272 0xb9c1528a130b06 0x2d5c50181b70686 0x1c54153832f00c2)))))) (q (q (q (q (q (w 0x27642df80531006 0xce14286610fee 0x407089bf04a5 0x1b6c3828033027a) (w 0xd0c3b7832f05ce 0x1b5415282a7066e 0x284c2c1864f1422 0x2d5c50181b700a6)) (q (w 0x1c543fb89d90b7e 0x52c03086611006 0x2b1a000c0af050a 0x3bfc29740338686) (w 0x190c307846309a6 0x2fca129c0330c7a 0x1c5412983270412 0x2bc0a581d51006))) (q (q (w 0x27643ff87710b7e 0x18414286610fee 0x182000c0290002 0x754104832717e6) (w 0x41a08925015e 0x14bc77f8f468053 0x16fc019864308c6 0x1fdc3ff89d90ee2)) (q (w 0x52c14280290cc6 0xa65b081d5015e 0x4e414c80250d21 0x280c327858300a6) (w 0x26ec78d8a130b7e 0x52c3fb87f913b2 0xcbc1528b57015e 0xa1401482a712ee)))) (q (q (q (w 0x6330800116c2 0x5c2012c3a510a5 0x271a014c16f01d2 0x2bc0ea80010a32) (w 0x1860b685108003 0x23d2057c3df124d 0x2bc44e84a30692 0x202c14288030e2a)) (q (w 0xd944ea8b0907ba 0x155433c87f71972 0x275458483dd0d12 0x431283650fee) (w 0x12142a08aee81d3 0x189c38a828510fa 0x3a42a886890002 0x238440180010c4a))) (q (q (w 0x275458483eb07ba 0x1fba074c7f706ca 0x8e43bb41d594aa 0x216447a8383093a) (w 0x182430185f115fe 0x121c3e7861c84a7 0xa6617880a0851f 0x29da178c1bb084d)) (q (w 0x2a8a197c30d061e 0xb440504007800e 0x9a41b7838c85a3 0xe0e2ba80a0867f) (w 0x6ec4fa438d8f1e 0x68c5de44278d92 0x13632b804c8347 0x1d8c5da805f0d21))))) (q (q (q (q (w 0xd9c1b4845314e2 0x1e5c09a89dd179a 0x118640186ad0fee 0xb9a231c0fd1761) (w 0xcd419489cb1202 0x4a44a0823d0ffa 0xa140358cd71052 0x1cdc0dd83ec8253)) (q (w 0x193c1b285bd08a2 0xc3c3a587630006 0x8a419a809e8377 0xc3c0dd839f0262) (w 0xa1423f823d0d22 0x4d4228409f845e 0x27c74583a10b7a 0x8f411786910ec6))) (q (q (w 0x6ea04fc28508fe 0x12c3fe839f086a 0xa946a1809900be 0x1e5c0008129013e) (w 0x200c38a86ad13b2 0x198c3fb89d508fe 0x194686404b850a 0x2cb422a89e080bf)) (q (w 0x200c356806b176a 0x27e33288010ee6 0x4ba094c5f30bdd 0x2c243fe812b185a) (w 0x6ee1a980a0825f 0x282117c2610141 0x9b4050423d86a2 0x96e12d80a084c3)))) (q (q (q (w 0x282131c2630141 0x187c050426d85f2 0x25e04b80a0854b 0xb5217bc2f70141) (w 0xb641ab42d585b2 0x9d616c827485f3 0x282187c34f0141 0x25405042d385a6)) (q (w 0xca616c8622812b 0x28219ac34b0141 0x24405042eb85d6 0x24e04980a08123) (w 0x2821a5ca510141 0x2a5405042b7856e 0xd4655d80a0869f 0x282174c2e90141))) (q (q (w 0x21ac05043538faa 0xfb616c8cfc86af 0x282228c83f0141 0x2b3c050407580ea) (w 0x128e71d80a08937 0x28225ecd9f0141 0x25b405044ff969a 0x5460a880a08a1b)) (q (w 0x282138c2710141 0x340c05045639e42 0x160e79a80a08aeb 0x2822dacc370141) (w 0xb642fb45bd97ce 0x17be37580a08b7f 0x282007c2d9001d 0x213c05045f79382))))))) (q (q (q (q (q (q (w 0x16a62d480a08c3f 0x282311c9e90141 0x7840504195832a 0x18fe55980a083c3) (w 0x282148c2910141 0x2d7405046899962 0x2c616c80b08d6f 0x28216cc4c90141)) (q (w 0x263405044c98fa2 0xde01b80a08d93 0x28236acf510141 0x9405046eb9152) (w 0x28625e85a6804b 0x221a25ec2d31db5 0x389a381c5550146 0x1c1e2e784ff02da))) (q (q (w 0x1d2e1d6871b152d 0x1d3633785250e35 0xe441b982610f69 0x262a3b3c4db0716) (w 0x13845058135020e 0x21f43b380f700d6 0x19bc369852512f2 0x256449388bd12ae)) (q (w 0x19ba083c74b0e9a 0x41e3a581070a42 0x1d2e43d86371e15 0x41c1d386eb08a1) (w 0x1d9e4f8891e8dd7 0xa623b7c55510b9 0xa6218ac31b062a 0xc543428317063a)))) (q (q (q (w 0xd642d88820862b 0x1a0c4dc82d70532 0xc541b784db0d0e 0x28c1b98127007a) (w 0xe4433785250dd6 0x266a01ec1070712 0xc49287e3185e 0x21ec617876e862b)) (q (w 0xf413083150fda 0x1bac33784db0a4a 0x27940d1890a807b 0x155442e86090682) (w 0x21ec1d5885f0cba 0x1d9c3f68387075a 0x219c137826104b6 0x68e01e83ad0dd6))) (q (q (w 0x2e7c12dc0a30edd 0x18241a089e51216 0x1bac433865d062b 0xf41d683ab10be) (w 0x68c01e83ad10f6 0x242c12d850c862f 0xc5c43b85cf115a 0x217c37588670cba)) (q (w 0xf41d6887b0756 0x23041ee84ee84b7 0x22b4485836f1092 0x1974475844f050a) (w 0x217c3758867020e 0xf41d6886d0756 0xc5c18a8766862f 0x96c28b852110e6))))) (q (q (q (q (w 0x219c42f887b0346 0xeb41d586eb0cba 0x163461a41a3807a 0x11bc0d784cf0972) (w 0x3f4086873702b2 0x1b84386876d0212 0x4d4468878d0f32 0x10dc035800309c2)) (q (w 0x154423186f281fb 0x2c5c2a087611a3e 0x1c343898a671c8a 0x389a0d7c43700d6) (w 0x11345924207840e 0x13b43e089050ee6 0x16d411687e3167e 0x1bac051834f071e))) (q (q (w 0x235c28b82071336 0x1ac30480fd1236 0x281c47589150ece 0x20bc48883ad020e) (w 0xc01e83ab114a 0x2c3c48540fd8dd6 0x25ac31587490742 0x1f6c23f8a67090a)) (q (w 0x1f1c4ec87410e2a 0xa1432e814d0f96 0x14440778c82840f 0x2cbc383816d120a) (w 0x145c083803d075a 0x1f6c315839e81df 0xd6c3a0871514ce 0x81c3e587c713b2)))) (q (q (q (w 0x41c0778767029a 0x3f41428911075a 0xeac3758003114a 0x12944d040ef807a) (w 0x1bb20a6c35b06de 0xe3c1168dff14ce 0x5342aa88870146 0x24542908b2f0ece)) (q (w 0x246c27081351abe 0x249445280fd01de 0x68c0018911105e 0xeac37581070cba) (w 0x217201ec03d075a 0x52077c88d112e 0x2492009c01b0026 0x176458a401b9336))) (q (q (w 0x41e447803c81fb 0x43621e810d1671 0x1fba0a6c1bf1671 0xd3c1d68a570d12) (w 0xf42a4800310f6 0x8bc45a4107820e 0xc54141a384de 0xf212dc03d040f)) (q (w 0x9841c58373001a 0x41c1a783a70722 0x46c26d87ee820f 0x152401e4261820e) (w 0xc5e001887a862b 0x96c1d6812304c1 0x28c00d8107062a 0x15243a5401b820e)))))) (q (q (q (q (q (w 0xe9c26d814b0cda 0x28e01e81070036 0xf212dc5551311 0x157201ec0a31506) (w 0x6c1d384db08a2 0x19ba051c107007a 0x6c1d380a302c2 0x1bd200dc107007a)) (q (w 0x74009403d886e 0x14c12183028027 0x28aa029c10f1916 0x159c23340a389c2) (w 0x113c5788f190a4a 0x1dcc3dc8797086e 0x21b2083c9df0f82 0x1af430341618006))) (q (q (w 0xccc74d821504c3 0xc5609d856c8607 0xa045ce80bf0781 0x1cac4ea8a77080a) (w 0x1a9c3aa87310d52 0x24bc42640bf93de 0x28c3c588230f2e 0x25dc45d8109166a)) (q (w 0x1a9218dc87b10aa 0x167470a431d821e 0x1e543c88a11138a 0x38521acc2490c2e) (w 0x2f0c328864d041e 0x10dc087824906b2 0x267c774420f8c2e 0x22f46af895686b3)))) (q (q (q (w 0xe8610181a48713 0x25aa202c037121d 0x3ba2021c043050a 0x97420144519b56) (w 0x39dc5de85828807 0x1b041dd447f82a2 0x12ec42e4217842e 0x129635788870006)) (q (w 0x1294277c5491135 0x14460f282e6894b 0x21742aec003110d 0x129625283b50762) (w 0x12941bc8835076d 0xe9c2ae43b7913a 0x227442e83b7016a 0x129427788ea816b))) (q (q (w 0x1e822aec0b5076f 0x32842708d7d044a 0x27144488e5f0e6e 0x27543cb8b170d56) (w 0x1cac39987310bca 0x1fcc6b88b7b111a 0x221c1d38823021e 0x2d442e88890006)) (q (w 0x129443f855d112a 0x21fc54e889a816b 0xc8c0fa455d894a 0x157450b88948647) (w 0x208c252887f0a4a 0xecc443889d075a 0x30443464567816a 0xe6414287111242))))) (q (q (q (q (w 0x157444a8d95111a 0x129443f88891036 0x221c44e83ad1046 0x2d62b380b50766) (w 0x21fc4468517112d 0x19bc2ec8549094a 0x21741db80b50cda 0xe642a484ba8733)) (q (w 0x22521dbc0b50733 0x208a1dbc3b70aba 0x2d12150c3b70542 0x208c00d870d14ce) (w 0x244c252887f076e 0x2234150885d00d6 0xcdc05a866d0b86 0x21fc1db88230036))) (q (q (w 0x149407742a1894a 0x227c6c488d70ce2 0x163c19b80b508be 0xa846ff87bd0fbe) (w 0xedc411801b047e 0x2212077c4a510fe 0x20b416d8887040a 0x19bc172852110ba)) (q (w 0x1f0c4de858f016a 0x8fc6ff87bd101e 0xa8444e80ef111a 0x21fc1db88230036) (w 0xe6444a40ef894a 0x2d644d80b501de 0x1062077c3a310fd 0x3bc43e642a187e6)))) (q (q (q (w 0x1eda1ccca6114aa 0x10c279800b06ce 0x2d042cb8a2d1636 0x27644ea857b16aa) (w 0x299c40187150fee 0xa9a005c6630ff2 0x2e341a083e70d8a 0xc14284cd1d02)) (q (w 0x200c38a89bd0a92 0x9ec06240438cc6 0x2f141ae8f4b137e 0x31479c8882818b) (w 0x28444dd804310fe 0x198c3fb88030ff2 0x221c001885d1036 0x154405a88990ade))) (q (q (w 0x12d2021c67f0a82 0x221c02188851112 0x206c05a88990ade 0x25a43bc40438c22) (w 0x1a2c44e40c58682 0x2754097827b87ba 0x189433387f713b2 0x4be05a88990002)) (q (w 0x4bc43f89ad1e71 0x217428c88891036 0x278c4d988850006 0x221c021865f0ff2) (w 0x220c05a88990ade 0x154433a89f4825f 0x2f3434085410372 0x1fe43cb89e31e32)))))))) (q (q (q (q (q (q (q (w 0x2234750865f0fee 0x2d444c80431112 0xd0473a8b8c8373 0x414285a30782) (w 0x72c30a8a8a8003 0x443f83a913b6 0x12044fa8add0256 0x15443258675062a)) (q (w 0x278c0dc86810a82 0x1fe44ea87970e2a 0x224433187f71006 0x2174444881b025e) (w 0x22642b788870006 0x15244418043016a 0x131430a86448003 0x148c04185dd08fa))) (q (q (w 0x4ec27e81b9081e 0xc42e8b97027a 0x1dc43fb89d50a92 0x225436c85410ffe) (w 0x45c128821310fe 0x794382896906fa 0x24d47a585510932 0x192c1bd881b1112)) (q (w 0x10c3fc89e30d02 0x221c33388031422 0x405a88990ade 0x1e5c03f80588003) (w 0x10e3fc89bb0fee 0x12da000c0011135 0x211c44e407f87ce 0x4bc05581da825f)))) (q (q (q (w 0x19ec40340ab913a 0x6e652f8886825f 0x76e091807702e1 0x190a128cee70f99) (w 0x185425b840d018e 0x18b41098a7707ce 0xd745c08e8101be 0x1fdc4ea89350002)) (q (w 0x1c143ff8771137a 0xbb423a84890fae 0x278c2a08db90aa2 0x28447a5881b0ff2) (w 0x226444486671006 0x1af206fc89b016a 0x25a406282a30616 0x37c2668341166e))) (q (q (w 0x15446dc82ed08ee 0x1c544f18f4b0a82 0x200c3fc89bd1422 0x2264444881b0cce) (w 0x3160a5889b016a 0x15446dc836105d9 0x221206fcf4b0a82 0x206c1a4830b94be)) (q (w 0x314443889b1112 0xe0a1b0c0b51132 0x21fc2778209126a 0x314443866706c2) (w 0x2d444c88891036 0xc0dc40c59136 0x200c50889ed110a 0x31442e810f0cce))))) (q (q (q (q (w 0x31644e80b51132 0x20c2c58141097d 0x3b9467b41418b8a 0x6e653389bb167e) (w 0x226c4f182db0615 0x26c3168e2a8617 0x6b437c87d703d2 0x10342a484830912)) (q (w 0x15042a88db9080e 0x221a1b0c6110676 0x222444e83610616 0x200c4de889b0002) (w 0x1ffc3b887f913c6 0xc2e05a88990cce 0xc2c0018c17110d 0x278c44d82db110a))) (q (q (w 0x2d444c86670ff2 0x1407788928617 0x2264000814b1076 0xc2c52f84ef016a) (w 0xe62077c0c51106 0x220c077885d074a 0x82401240ef818a 0xd944ee8890804b)) (q (w 0x72c163888d0be6 0x225429a887f000a 0x1ab4444881b01de 0x9442e8a671006) (w 0x314441830b09de 0x199c3fc8a5f110a 0x3be44d80b51132 0x199c44d88890ef5)))) (q (q (q (w 0x3bc44380b51132 0x69c0fa8576858f 0x1dc41a08645098a 0x2234291836f0ffe) (w 0x1fe444d86090372 0xc42e80c51106 0x8bc30f8250834f 0x1a2444a81a710fe)) (q (w 0x226433380010aea 0xb1c4428883016a 0x3bc443800310ba 0x23620d3c0c50616) (w 0x1e1c01e84d3016e 0x222440d89cb0aa2 0x1fe453384790ec2 0x182431e86250c8a))) (q (q (w 0x226c1a087ff0ee2 0xe740d5846c84a3 0x236413d80b70816 0x26f43fb89d51036) (w 0x2d444c86671006 0x168c2f0862d0fb2 0x1894128836909ca 0x275444d86090c7a)) (q (w 0x199c3ff87710fee 0x226416388850002 0xea443f8341016a 0x21740628883034e) (w 0x227407788870006 0xb4c79484bc816b 0x1434278811b0f9a 0x220c1b7800108b6)))))) (q (q (q (q (q (w 0x152405a4001818a 0xb1c4428001112a 0x3bc443800310ba 0x6185889b113a) (w 0x12da05ac4ad0651 0xdc451340c5957a 0xbfc1808a7681df 0x22820d3c32f0c7a)) (q (w 0x94620083af147a 0x69213dc54f1329 0x3b5c1118275007e 0x7ec090831903ae) (w 0x25643dd827b0002 0x249a111c3a70036 0x35945a2427b8e36 0xe9c337852112ae))) (q (q (w 0xcdc11f8003124e 0x264c00d8959117a 0x14841c442c79de6 0x1b4c33780a912f2) (w 0x1c6c4ac8927074e 0x52c77982c71316 0x152c05542c79326 0x1eec473827f1b46)) (q (w 0x22f41d6801b07fa 0x21f411188d312b2 0x1d32055c993058e 0x234c1d6895707de) (w 0x8fc163887d0446 0x264c00d80ab1316 0x291217fc959117a 0x262c30682ff170a)))) (q (q (q (w 0x21f411188d30156 0x22f44c9801b058e 0x88e33180ab92b2 0x251c42c87851329) (w 0x15244b042c78446 0x1914262800310fa 0xb1c00089950c12 0x88c3ff87710682)) (q (w 0x88e4ac88bd1316 0x1554163c2030001 0x2ac4ac88bd000a 0xdc2aa800085ff) (w 0xb62180c54905fe 0xb664ca8301074a 0x258c32281e709ed 0x78c032834309a2))) (q (q (w 0xa0c14f827d0536 0x26ec72287b10ee2 0x1ffc4ea86ad0e2a 0x1fdc40187f91002) (w 0xb6449340658cce 0x8cc5a1816a83cf 0xe94090816b8a46 0x8a4477429b8406)) (q (w 0x21f402f896f0192 0x216421e85490536 0x1fdc4ea8927128e 0x1c7c40187150d5a) (w 0x193c11f859f0ec2 0x199c3fc8a671902 0x2ac0f389950c2e 0x88c4c58959117a))))) (q (q (q (q (w 0x185c02b41e792be 0x8b418c83008447 0x21644a7859f0002 0x1fe453389bb128e) (w 0x2ac4c584370cce 0x88c30481e712ae 0x26540f389571316 0x79e0558959117a)) (q (w 0x409081fd0945 0xc43e85490aaa 0x243c33387f9172a 0x79c4938859096a) (w 0x256445e898b132a 0x25e20f3c9470156 0x12c202422388c2 0x199c4a3885901d2))) (q (q (w 0x2ac4ca8959117a 0x117c09482228097 0x199c0f3894710b2 0x2ac4ac88bd1de6) (w 0x1be404f81ea81d3 0x27e34f86990ed2 0x27c17f8c53006d 0x2c7459684630262)) (q (w 0x12c074895700d6 0x251c42c81d10422 0x199c40187150d5a 0x21f44ca80011de6) (w 0x10040558959117a 0x26545cf82fe806f 0x35d4137409f9de6 0x3a44ab809f045a)))) (q (q (q (w 0x200c38a81e70096 0x256445e80ab0cce 0xde000803710fa 0x32fc3da80950741) (w 0x79c5408ef304de 0x255c14280e88097 0x2e7c1168c510546 0x12c16d8337121e)) (q (w 0x1c5413d803701ee 0x199c3fc89e31006 0x22f443e89950002 0x1df201bc0ab12b2) (w 0x2e7c74d8333045a 0x251c3bd890f0a1a 0x199c40189bd03ce 0x4840a58ef3132a))) (q (q (w 0x256445e8001006e 0xe940eb404b8156 0x401b804b124e 0x2f2a01bc95b03ce) (w 0x2992025c3370c22 0xb9a04fc35f0cf2 0x3a0419c40ab9a92 0x26f41ae837b1a92)) (q (w 0x3a633188031422 0x2094c51d0281 0x8244a5414182a2 0x3bcc4a3885903fa) (w 0x4fc3da41d1932a 0xadc0a8816903c2 0x24d407b82af04e2 0x269c4ea890f0002))))))) (q (q (q (q (q (q (w 0x19843fb84b50f0a 0x23d41ae894710b2 0x75e0e88995006e 0x255a0f3c44308f5) (w 0x2ae411941d783ae 0x255c0eb8927075e 0xdc47a8ef306ba 0x268c08183ba83af)) (q (w 0xe745cb83e70426 0xebc095802f124e 0x28440b8816906f6 0x1fdc40180f713aa) (w 0x21640eb8661134e 0x23d40a5835d128e 0x7442c78995006e 0x31c69341d7852e))) (q (q (w 0x12dc4f587d71516 0x3a0410984890c2a 0xc546dc85410aa2 0x1dc45e389270776) (w 0x27544ec89bd13c6 0xe3449a81170206 0x1fdc40187f90ffe 0x198c4d3895712f2)) (q (w 0x251c42c85230a32 0xdc47a8ef306ba 0xa5c0e8858f132a 0x243c1ee897a818f) (w 0xeec47f82c90422 0x45408189270002 0x251c42c838d126a 0x28441bd802f052e)))) (q (q (q (w 0xd744d386611006 0x75c03b803711ea 0x26542c781d1018e 0x299c4f18252818f) (w 0x198440187f91422 0x26544a380c71316 0x216406f40c7806e 0x28443fc89e3128e)) (q (w 0x31c45e86631006 0x31e4ca803711ea 0x74601b8b0311e9 0x23d4063810f10f9) (w 0x2e2a063c1d1006e 0x55a0e8c1e3190e 0x74411481d78392 0x18c42ca8239034e))) (q (q (w 0x145449b410b8216 0x317c28b80608447 0x1b2c095813512f2 0x264c01b88f511d6) (w 0x18645e89d5018e 0x255c119c5210ae5 0x1844c5824317f2 0x31c4c9810f117a)) (q (w 0x400189270406 0x1ccc355872b12b6 0x23d47748731138a 0x10dc5004061806e) (w 0x232c4c589570c12 0x3ba403083b117aa 0x249c01b88f5021e 0x265400180c71326))))) (q (q (q (q (w 0x1e4c37e40619de6 0x24ac25142539be6 0x1844138c90f02a2 0x3b0c2038645015e) (w 0x7f420088590eb6 0x3a043ee887d0002 0x2bc138427b8ea6 0x100420684090676)) (q (w 0x6ac3f840af83fa 0x2bc13d83e704e3 0x23d443e87530e72 0x262a057c001006e) (w 0x1bcc1da8239128a 0x15046dc88bd022e 0x26fc1bd8f4b0aa2 0x21644d289e30012))) (q (q (w 0xdc47a835d128e 0x3b3a13dc0c71326 0x3a0412981cf07ce 0x216413d8753015e) (w 0x3bcc030887d128e 0x249a01bc03711ea 0x3bcc2928037159a 0x18443e80c71326)) (q (w 0xf9c37d4037932a 0x203c74085570dfa 0xa471840618eaa 0xc4402c40af80fa) (w 0x1cac40480de818f 0x9ee0fe800081bf 0x1ccc32686ab1ba5 0xa6e21b838114f6)))) (q (q (q (w 0x217a14fc52715d5 0xade45c80030f76 0x22ea16cca291149 0xe9c16c42ff8c22) (w 0x6d429b84a88603 0x1cdc33983c50bc2 0xf7426784c706ca 0xc9c20c863d0c8a)) (q (w 0x15540008a150406 0x22c442f88ab09c2 0x229c36985250a42 0x1d0c33c8aeb103e) (w 0x20443b888090f2e 0xdc102890b1366 0x152400d82ff0cba 0x152445d41b59176))) (q (q (w 0x6d445282b70407 0xeb418041b58cba 0x152c00041b5836a 0xade13185bc840b) (w 0x211a015c02b11e5 0x37fc45a42ff83f2 0xbfc01b430b9176 0xc46423803685ff)) (q (w 0xc660f082630531 0xda197c685006d 0xf3c04743398d0e 0xbfc01b8687041a) (w 0x1114023408f823e 0x22ea023c6570b4a 0x15da17fc8f31b5a 0x3d2c07443678a32)))))) (q (q (q (q (q (w 0xdd4047800c81d3 0xecc150400d86ee 0x2de2150c03703f6 0x133420688eb0e42) (w 0x1d4c38687c91d02 0xd043f78009153a 0x12ec3f183b50f66 0x1f840c5814b0542)) (q (w 0x34249842106de 0xa861bb8375011e 0x19843fc80090fdd 0xdbc3f084930842) (w 0xddc04782a10fd6 0x17743d2436986ea 0x4f431185ab1e32 0x1b7411c82130f92))) (q (q (w 0x8b423b84270eee 0x2e042a085511b72 0x26f450889e31d02 0x45c08189d50f2e) (w 0x1fdc40187f90fc6 0x198c3c7838d134e 0xd6c32b818b0296 0x7f424984210856)) (q (w 0xa843f5836f0fc2 0xddc1b487b3001a 0xdd43f78375011e 0x122a006c08f06ee) (w 0x2374047c911105e 0xda641188f08543 0x27321c0c9a50e11 0x155424185490df2)))) (q (q (q (w 0x18446dc85510a82 0x101c20681ad0fba 0x205c43483810ea6 0x2c1c16643898676) (w 0xb8c17082350bea 0x184404d8e2b0176 0xe043a9840d0fba 0x3b8438c87270676)) (q (w 0x3d7c43488171e96 0xb361c488131422 0x184416680bd05cd 0x101c20681ad0fba) (w 0x3b8419d83810ea6 0x3d7c43488171e96 0x21ec1c488131422 0xb362bd8c88817b))) (q (q (w 0x1662170c0031149 0x2fba1c4c57d0c0a 0x14640a1438d8412 0x7f423f414383ea) (w 0x4441d0c0010733 0x3fa1dbc851127e 0x403082b10d4e 0x24fc1db88130732)) (q (w 0x163c735835d10a2 0x204a07fc9230e6a 0xf7c4d982cb0dbe 0x2ec17142b186ba) (w 0x19d424e8725096e 0xf9c1f28c090cee 0xcec5328ad70e62 0x3fc1248b811cc2))))) (q (q (q (q (w 0x39ac00182b11216 0x214449f858f1246 0xe9420c40ff86ba 0xede18b89248733) (w 0xda1ddc16d0a15 0x173401b43cf944a 0xa62202c4dd07fb 0xd2e1a5830f163e)) (q (w 0x1faa0cfc19f0001 0x102e6598ecd0dd2 0xcb62b8832d096d 0xda207c1a50001) (w 0x1a246594025804a 0xc7c14944438ac6 0x1624169849b0816 0x2e7c35b8e930236))) (q (q (w 0x9bc22183a906de 0xf1433c89908527 0xa4c456890a8817 0x110c1d289231476) (w 0x1d443a1840a8527 0x9bc17b82bf099a 0x28ec49183df06ca 0x9bc2d68443074a)) (q (w 0xb4c74942bf8526 0xbde1378b9f05ee 0x16b417b82bf1215 0xf6215fc26f0526) (w 0x70474982f785a6 0x2794485836f173e 0xafc2fd83e11322 0x28ec149845b0682)))) (q (q (q (w 0x9bc22183a51246 0xd0422589908527 0x15242aa83a0857f 0xf8651880368743) (w 0x242a1d0c3a11321 0x248c51d83a1057e 0xa4e1498443074a 0xccc5ca8753080d)) (q (w 0x23635d808c857f 0x2e8a1d0c9e51245 0x203c181440b84ce 0x18449643038eaa) (w 0x101c10a83e718c2 0x33543aa87df1d36 0x2624199884b1272 0x110c66a83028887))) (q (q (w 0xc0e42589391312 0x110e425893901cd 0xda222cc19006d 0x14c401b444b94be) (w 0x11d6331898688c3 0x26cc3ad853f059d 0x1d444048409080e 0x11ee1958930859f)) (q (w 0xda23ec6d10d01 0xb443d6447f8d06 0x3aac53f81c285a3 0xbde0e082f68387) (w 0x103410a8ec30c81 0x18443aa87df00c2 0x12261ef839a80c3 0xee2251c9cb0426))))))))) (q (q (q (q (q (q (q (q (w 0x66c27183d10632 0xfec53f809500e6 0x343c3f783dd041a 0x544364868705a2) (w 0x3a2039c00d0cba 0x215433188031422 0x1cc01b40e99286 0x3d2c5e284a280e7)) (q (w 0x24341af89c30662 0x27542a5800100e6 0x200c50889bd0fee 0x21ec33187f91376) (w 0x3a44a188550006 0x1ce2a488bf0802 0x2e5a074c5e1096d 0x24e2027c04f00a2))) (q (q (w 0x2f646b388a71ba2 0x1460018869134a 0x24fc02887531d05 0x383c1bd419b806e) (w 0x265a106cf5f1e96 0x2dc4234331879e 0xf4603980371216 0x2622251c0030179)) (q (w 0x25da252c2031446 0xc5410189890e1e 0x128c252828705ce 0xf3c53b827907a2) (w 0xd740cd820d0702 0x1d4c4d28bd91ace 0xf4603983690662 0x1a7c1e881b30c71)))) (q (q (q (w 0x3d7c7a5837b046a 0x1d4c3a189a51be6 0x66c1ae83310ea2 0xcb20cdc07306d2) (w 0xda0d9c54d0a7e 0xcb602c823585a2 0xcba198c2a50025 0x35240d9437b8c4a)) (q (w 0xf2c00041b38c06 0x66c40e8bd887a3 0x2ae74080aa8947 0x12a610684a5957a) (w 0x15346dc86150ae1 0x29f225ecd490a82 0x15e42808e1d0a82 0x17fc56a85a7089e))) (q (q (w 0xf7c16585fb0c1e 0x21b443488170cf2 0x155405e82650f5e 0x21ec46b887309c2) (w 0xc10385db06ba 0xf2c0c2880c898f 0x116c26088370662 0x131c432888b15aa)) (q (w 0x2f413285550002 0x1ebc43d85db11ae 0xcc60018037040e 0xa9c1f382530e41) (w 0x1c341428921081a 0x37c00485a10ea6 0xc1a08869102e 0xcc4514887b11d6))))) (q (q (q (q (w 0x30aa06fc003040e 0x7f42b942078612 0x94e2aa81fd8002 0x81c50942858a4a) (w 0x7a40d483c90786 0x37cc54789690dee 0x1d1437f87511e96 0x1cf44ea8069134a)) (q (w 0x2d2412082310e72 0x292c48b83df0b66 0x250c4aa88bb0682 0x242c001828510aa) (w 0xed429285cf0cba 0x1a606f87af0976 0x37c292882b0b9d 0x18ca034c03700d2))) (q (q (w 0x189431e85fb170e 0x16cc53b8279091a 0x1d5c4ea89a50ee2 0xd0426687510ea6) (w 0x1140e141a987be 0x116c26088370082 0x2964132870f0c46 0x26f40624041876a)) (q (w 0x12543ba855b0c4e 0x111c59e8bad1b4a 0x11622784cb0866 0x4fc0af81e10579) (w 0x16bc2f7818301ea 0x16242188d0f008a 0x141c2bc86550cae 0xa5422788611266)))) (q (q (q (w 0x25dc4aa84e10082 0x1c3c77b826514b2 0x250c45d8a73076a 0x37c01b858f10aa) (w 0x1a40d4854900d2 0x265a022c65d1216 0xde41ef819b13ae 0x1974485806910aa)) (q (w 0x19744858b07008a 0x207c0cd4045808a 0x202c0cd40c586f2 0x12a207ac35d06f2) (w 0x1443bf875118e2 0x1ce439f89d5134a 0x1a4387835d01ea 0xa5440a405181be))) (q (q (w 0x14436481510082 0x37c022800d006e 0x25408f81a48083 0x544168881514fe) (w 0x128a006c00d0d92 0x1461bc854910aa 0x31440f83810e71 0x3402888a71176)) (q (w 0x1a406f80370082 0x18444aa400d808a 0x106321863d0996 0x36034800d0409) (w 0x1162448b0705e9 0xe74299860f0361 0xf7c33c8ac51366 0x1cac3a189d506ba)))))) (q (q (q (q (q (w 0x1465c086a7101e 0xf9c05d82610d39 0xcec4cb82e31812 0x1cc4392835d0006) (w 0x1a9c3aa8e81101e 0x39456240699702 0x27543a18045073a 0x11633c83df06ba)) (q (w 0x6ac3a3873b0739 0x1d4416784090ab2 0xc1ef8679008a 0xe043a9404586ba) (w 0x10ec36b40bb932e 0x2d042cb8645039e 0x15ec306833b16d2 0x37e1d984ba818b))) (q (q (w 0x228a072c3b50975 0x22ec40f88a7096a 0x33c255413f9172 0x54600d8292819f) (w 0x13ea0afc3ab0601 0x116c53a419b84d2 0x6a61ba863e834b 0x8720d5c3a903b5)) (q (w 0xea401d41c386d6 0x57632c815c8077 0x2820edc84d11d5 0x35c402940a184ba) (w 0x7a61b2848880a7 0x3d0a102c35f0ac9 0xc17742079d8a 0x98628d8652843b)))) (q (q (q (w 0x85a142c0030639 0x323c0aa42178852 0xa4e66687a082ab 0x10a060c2430181) (w 0xfcc01b404383ea 0xb3e1fa8036852b 0xda168c3f7006d 0xfe401b42ef87f6)) (q (w 0x6060c08000806f 0x20c1c1830001 0x5fc000417d82fa 0x6160c2800082ff) (w 0x204bc0970001 0x47400041218242 0x46608c8000823b 0x20fdc1fb0001))) (q (q (w 0x7fc00041f983f2 0x496092800083ff 0x208fc11f0001 0x24c0004095812a) (w 0x7be0f780008127 0x20f6c1ed0001 0x7c400042018402 0x6760ce800083e3)) (q (w 0x61a000c1a10001 0x62c09341878316 0x62e312847e824f 0x33c20741a18c76) (w 0x3640f8805885eb 0x4643f141f18ae6 0x32443174301823e 0xc2635489c518a2))))) (q (q (q (q (w 0x246a18ecb651229 0xcc622684571a66 0xdae1c583731d5d 0xf0e23f86f10671) (w 0x195c1b980fd0fc5 0x1f8a07ec38f1502 0xdaa1e4c125023a 0x223c0ed436b8756)) (q (w 0xdac1e1801b001e 0x1c541988f008757 0xf2e3ed87e70f2e 0xcc46408579043d) (w 0x1c2c386879714ce 0x189418443f3914a 0xf2c19889490f36 0xf2e30683f28613))) (q (q (w 0x2d9448a83c30611 0x283c00d83ed0c1a 0x320453489488613 0x87c26a85790c4a) (w 0xf2c33e82790612 0x18345b289150b86 0x6c1e1822d07da 0x339448f88a5141e)) (q (w 0x19b2184c3ab06d6 0x18345b289150b86 0xdc43f18273123e 0xfb41d58309070a) (w 0x6c116836b114a 0x18e2184ca0f0786 0x281c606838908da 0xfac1f486ad14ce)))) (q (q (q (w 0x4d4536879f0f32 0x206448d844d0662 0x2d9448a85c304c2 0x20bc48f85bf0c1a) (w 0xfb450783c31222 0x152130c01b114a 0x3f42e58047016a 0xdc447b87e304c2)) (q (w 0xd6c32c837306de 0xc245d4838f0cae 0x6a023c3c30036 0x175c02a84ad0652) (w 0x281a07ec3c30b96 0x18345b28915111e 0xfb407e891f0b7e 0x283c1e1801b114a))) (q (q (w 0xc7207ec3c3109a 0x19b445285c307da 0xf0c00d860d109a 0x3f41c3822d141e) (w 0x2a448f4261808e 0xf0c07e838704c2 0x145c22e4047808e 0x2c9c52984df1236)) (q (w 0x26fc39986ab0a92 0x11c46e810f0296 0x10cc2568919124a 0x2a62ed85d700aa) (w 0x211422c888f11ad 0x176c6ab80a90556 0x3f62a480e48153 0x2a649280a910ce))))))) (q (q (q (q (q (q (w 0x24940548549140d 0x24942a487ae8153 0x246c2a4851684c3 0x2494054866b06b2) (w 0x219c2ed804711ba 0x2494130891501fa 0x3f61e78b6e8153 0x372130c5210cd5)) (q (w 0xadc02c820109b2 0x177c13042ab812a 0x1f8c03d82aa84c3 0x6040c281e10352) (w 0x24c06e407b82fa 0x246a040c08109b2 0x2aac54988671b36 0x9842ef804711ba))) (q (q (w 0x9861e1882081bb 0x4ec14384cf0a21 0x261433482cd0272 0x2b2a09dc107089e) (w 0x246c44785171682 0x37448a882f0146 0x98432e8a4110ce 0x11c46e80a9123e)) (q (w 0x235c72b8904850f 0x1f043558bc309be 0x28c48d888f050e 0x19741308a4110ce) (w 0x237441780a9123e 0x65c06e8915008e 0x552051c0a9123e 0x2a611487f1044a)))) (q (q (q (w 0x1e603c811f02e1 0x37631283dd065d 0x22940238a9d11b9 0xf520cbc9250146) (w 0x2e0446e40f381e6 0x231448f4225808e 0x2c342384229832e 0x173c48a87c500d6)) (q (w 0x28c45285490f5e 0x247c2e5892508b6 0x89439886a9032e 0x7aa112c22910ce) (w 0x25a42aa81330dee 0x43c0ab815b099e 0x246c03581371a8a 0x235c48a845910ce))) (q (q (w 0x1f7444787af118a 0x244441780090dc2 0x237449280a3114a 0x10cc2e585d7008e) (w 0x247c112822d00aa 0x3cc32d4047832e 0x11e1e180468147 0x3ce0358d251659)) (q (w 0xf62099c3270565 0x4de16981a9030a 0x35fa0abc18707b5 0x24920adc24315a6) (w 0x248c488882f01ce 0x90c5944187808e 0x7ae0498000832f 0x10dc02385f11245))))) (q (q (q (q (w 0x7ec20f4225923e 0x4c48c4229875e 0x59c28c81488027 0xb3c02c414982e2) (w 0xb1c20f417185a2 0x262402b895484c3 0xaae4c882879176 0x2292159c303123d)) (q (w 0x1ef43504187830e 0xff450c42b78d4e 0x13b442b42d3851a 0xc0c13587ee8607) (w 0x2e5c095813512ee 0x2754145827908b6 0xc0e43d86630fee 0xe8c78582690721))) (q (q (w 0x1fba181c30311e6 0x1fba184c1c7034a 0xcc608f831d8232 0x296c41e81191ad1) (w 0x7cc15d854b0572 0x1cc1698925075e 0xaba15dc0831472 0x269c3fb80f713aa)) (q (w 0x4a2169c35d0cc6 0x9ac21741e783ce 0xb0c486435989da 0xe7c5cb836511e6) (w 0x198c1b5c7f713aa 0x9e42e883b70256 0x79c22d828b06b2 0xedc2a5830286b3)))) (q (q (q (w 0x26240f383590a2a 0xdac1db43038516 0xd6643d81350cc6 0xcc40b3436b84f2) (w 0x1fdc4ea8b970256 0x198c2a583af03e6 0xc2403988f3124a 0x9e41b580830a46)) (q (w 0x5ba0b3c28b051a 0x152c49281fb075e 0x7d4169416f80e6 0x27545cb812b02de) (w 0xc2447986650fee 0xa2c14682790106 0xc0c4bb835902ce 0x262445d895504f2))) (q (q (w 0x1e5c0168bcc82cf 0x21ec09a86650fee 0x25542ee85bb12ee 0xaea016c45b1176) (w 0x3cf40b4416f8bba 0x211407b81f3889a 0x148c6f989bf04f6 0x200c3cb8a1102de)) (q (w 0x28e447986650fee 0x16ec4bb802d0106 0x26242ee845b02ce 0x1fba016c8bb12aa) (w 0x148c0fa81ab14c2 0x66c18981c70752 0x25408f840e82cf 0x66e1fe832e82df)))))) (q (q (q (q (q (w 0x2dd20fac3290bad 0x1f8215dc06b082a 0xda2181c37706ea 0xc2641388df096a) (w 0xc4e4c489390969 0x130a198c3731875 0x2d541c486190a7a 0x250c42a822d045e)) (q (w 0x1fe45338803137a 0x4841c843598cbe 0xdd62a5812086d7 0x158455484e91439) (w 0x29417387ab0e3a 0x7740c883e507ae 0x1e8c2068177039e 0x1c9c4de87f70f2e))) (q (q (w 0x26ec52985431006 0x146460240a58ff2 0x13ac4c7815682ef 0x14640bb850b065e) (w 0x17240b680a512ee 0x8444a188551266 0x243420383dd0fde 0xcec40189bd0f46)) (q (w 0x59c51c40a58a3e 0x48c19880f7014a 0x46c79183750cc2 0xae44aa40a58242) (w 0x314306828b1356 0x1dc474080a51312 0x1ffc4de89bb14ce 0x19840ee88030ff2)))) (q (q (q (w 0x21541ba833b1516 0x3c8c09187ef01ee 0x29609083a90236 0x146405281bd1249) (w 0x113c4f986f282af 0x243449985c90bf2 0x10e44c482c30a3e 0x26ec1a68955166a)) (q (w 0x1fdc3fc8a1b0f2e 0x1994524849d0a86 0x152c0ab897709c2 0x48407b894310aa) (w 0x3c8c09187ef0422 0x29605289250236 0x48e32b8c750661 0xf520abc09300b1))) (q (q (w 0x4843b3416782fa 0x212c437813682db 0x261c1b789891272 0x2e941ea41378036) (w 0x200c3c289bd0302 0x2e7c0d183410cc2 0x1adc09b87c90236 0xdbc4c489391096)) (q (w 0x59a09bc01b130e 0x4dc3b3416785de 0xc4c48341378802 0x6c4c3884b026e) (w 0x1f241338390826f 0x21dc1d4837106e6 0x5f6200816d0006 0x1dc42658c611311))))) (q (q (q (q (w 0x101c522875712a2 0x261c1d684bb11ce 0x5f445a82b30666 0xdbc43b890707be) (w 0x5f609b84010006 0x5f4200816d1da9 0x100415981368323 0x64645a8191130e)) (q (w 0xea40be816d0715 0x1f220b6c4010322 0x1d9a0bec26704ae 0x22d20b6c40102da) (w 0x2c4c09b41918566 0x2bd452b817c8347 0x68c48381910752 0x4de2008767026e))) (q (q (w 0xeb425d854f1311 0x1d9c09b898702da 0x155408e41378802 0x26241d383730716) (w 0x5c20b6c137123e 0x1554092417d86aa 0x54c0b687c90816 0x54e4c48137123e)) (q (w 0x241a0b6c5491311 0x6461ee82950432 0x106405880ad065d 0x25c40c880b1882e) (w 0x54c25d88770da6 0xe9c0b689890036 0x360a0a9c137123e 0x91c483416d8416)))) (q (q (q (w 0x4dc48f8191852a 0x2c20d1c153130e 0x4dc48f81a303ee 0x106419a88748163) (w 0xb3c43a41a3882e 0x5c20dec137123e 0x6f420f81dd8376 0x4dc48f80b10346)) (q (w 0x6f60ff80588163 0x10641a9854f03dd 0x7de09b891f082e 0x6ec2a781ff083d) (w 0x4dc48f81f702e2 0x186c0d841f78162 0x153c691853f073a 0xa54483867906ca))) (q (q (w 0x4dc48f893907ba 0x16a108c153130e 0x241c1b780b3018e 0x105c20c80d7048e) (w 0x1fdc4ea87430422 0x2c409b891f0cc6 0x16e0fb8153130e 0x21a058c0950f91)) (q (w 0x21e242834304fa 0xd4c02c81ff0835 0x2ce1b7823502ce 0x3bf2063c36f0469) (w 0x238406485550972 0x200c4ea86ad0506 0x24e442586610fee 0x2dc2a483a3116a)))))))) (q (q (q (q (q (q (w 0xa54483836502e2 0x54c4c3833907ba 0x16e09b891f00b6 0x261a06bc20902d5) (w 0x2141a981530322 0x4841d2839108c2 0x4dc48f805b10ee 0xe94104841901ae)) (q (w 0x21dc0908137123e 0x34c01c415380b6 0xe940a9841e8073 0x247c02d88770412) (w 0x26242a48555026e 0x34e225890a80b7 0x277209bc1710671 0x200c356835d1a6a))) (q (q (w 0x35ec5034153821e 0x21dc0b1819912a2 0x16c476835d116a 0x4416b831882c7) (w 0x1ffc7618d308023 0x198c54583e507ce 0x190a0b5c0030592 0x112c48f419186f6)) (q (w 0x133400487528333 0x7dc07288b483ef 0x262449c884b07ba 0x16c476800310ee) (w 0x6664c381990672 0xa144b885170ae5 0x107c1d988770423 0x23b442582d106a6)))) (q (q (q (w 0x241c19c82c700b6 0x15043a181b084fb 0x45c4f688330e56 0x14416580450c1e) (w 0xc33c835f03ee 0x24e4425804587be 0x14602d88ed1312 0x664483827d123e)) (q (w 0x110c45a4199930e 0x23b414a841b061e 0x66448f898900b6 0x22d20d8c91f058e) (w 0x24e442583830692 0x247c4c4805b11da 0x247c16381b1120e 0x212c16441b18332))) (q (q (w 0x16c47681991272 0x604058419987ba 0x1f22058c19f081e 0x126c05880ed023e) (w 0x14448340b184f6 0xc43b81990162 0x77420c40518362 0x7ec1d9841f0163)) (q (w 0x26242a4805081db 0x26a4231850280a3 0x22d2079c06b01e6 0x6664c3844308c2) (w 0x247c0cc80df123d 0x152402d88ed1312 0xf9c4b940df9312 0x103410a89510333))))) (q (q (q (q (w 0x1f741da89830176 0x1a41c08bdb0ea6 0x24e442586110676 0x16c476898900a2) (w 0x261a0d8c27b0296 0x24e442581b10916 0x16c476898900a2 0x1ce407a41b181be)) (q (w 0x212c3c78381130e 0x23b41ae89891272 0x189403040f580b6 0x265c1ee83e7065e) (w 0x262449c884b0676 0x3dc4df86a70eaa 0x14406f80f50362 0x1860a5805b11da))) (q (q (w 0x58a06fc29507a5 0x23b445a8bdb066e 0x1062028c05100b6 0x241a07ac2c7052a) (w 0x1441d880f50422 0xc48f82c71096 0x11d443b805b11da 0xd7446389a50ff2)) (q (w 0x152402d88ed10ee 0x15ca028c98900c2 0x96c028405b8a4a 0x18604e813680a3) (w 0x1efa04ec3b11195 0x37471541638c12 0xb9c1a2840d080e 0x26f43b883151d02)))) (q (q (q (w 0x2024409881113aa 0xd747a581e5014e 0x29e12682390c12 0x1bbc081813902f5) (w 0x15446dc84830de6 0x275440783150a82 0x934053872b0d4e 0xd7427081630472)) (q (w 0x37629281fc814f 0x14406e8a9d1171 0x6b418686c481bb 0x103433e82a90c7a) (w 0xafc3a9870d0fba 0xccc11f8617172a 0x1eec49188b90273 0x14406e836902a2))) (q (q (w 0x90c37340dd8296 0x229406e816380a2 0x31c0b3815682f7 0x23dc0d6c40f06de) (w 0x14430489af0cf2 0x5ec13d88dd0242 0x22dc1f1417b81ba 0x335448a87df0a46)) (q (w 0x5ec028827b044a 0x103a0bdc0dd114a 0x55e0b3823502ae 0x2a7447184370be1) (w 0x182439641b180a2 0x31c0b3805883bb 0x164c0ee88fd03ef 0x103c4d98093012a)))))) (w 0x7763048cd5101e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,87971266134044),(1,532505),(2,837757501822672937),(3,106115422822553),(4,15385147543714628182022),(5,166077901821609500393727755147652351860742),(6,136904566120501),(7,1026913085091373101),(8,56221470840213115388338220),(9,119860459208856),(10,729666712316706881),(11,8782464117575845374360839639957508),(13,16711589932),(14,14631403683),(15,13959954528),(17,2804112281281264459785),(18,869294244153262124),(20,7969822190145161552008),(21,105565196288045),(22,4575337521916685123624),(25,1657385138763472905),(26,15384913344988327419909),(27,12819325103),(28,900817243528798345),(29,8449424030211402571878),(30,59153181363716073022763795951025963012),(32,13577704418655353569325),(33,933467544932797894721933148247),(34,2535548817480970812783631018459142),(35,16711680064),(37,13577366641534864564265),(38,8375637053915691892838),(39,20804182023),(40,1867876),(41,463926290513469465),(42,1121522214451314790),(43,4464598510127704023081),(44,11678236816),(45,136899936329824),(47,10920675176161690722321),(48,118760746262624),(50,299612018462972916225653547014),(52,2535568615454618784219269924356102),(54,812168457568843949980946464772),(55,9740205143287027277828),(56,9740205152083120300036),(57,98964167467073),(58,6789163018731337588780),(60,65289410679057909309022236),(61,4077239755832589105830509614039068),(63,2150158270166174269052187941404678),(64,497705094764506066768378560540),(66,495233748711197223085636001940),(67,3300646413296486359808733361696175679869075460),(68,12101501001654193168409),(69,6085460716632877279920251086323741),(70,14499483130901624365060),(71,7084112740782638014509),(72,79724056453164),(73,79724055724060),(74,77524495597596),(75,112709404557340),(76,1333126515751460900),(78,1121506821087240288),(79,562982392571469860),(80,8560320698775344799788),(81,1017931176282120370),(82,54710129026191548910346285),(83,2535551290640966289410715417804806),(84,28319716458293434654247254342096047660036788453380),(85,14611262511589399592966),(86,131403519107230),(87,65289890294408774029615249),(88,869295895031840812),(89,7121298999197571579932),(90,15906414637),(93,37781367125942955567063046),(94,684582881045356568),(95,7950954648166722656722887481999366),(96,51513588684954347095771477924150034436),(98,4103821698726792848943477260933516244530888710),(99,102816485335084),(100,767542773920580879481858818052),(103,14027391117),(105,12952993850),(107,7416460413524660879456),(108,14496702560),(110,564558692552270035791314157596),(111,106115422896298),(114,136900540309600),(115,4612230990269740556294),(116,562164915017451766816350300421534676811782),(118,1121502420355350556),(119,125908175724707),(121,3122236371643334297951841703240534418748735494),(122,869297544768520220),(124,513161761391522129892451115279446395912198),(125,68726255165485),(126,170430141186073),(127,74960484928847244197363765),(131,616549755796989262689718575140),(133,151403494890796176863465502438953368803676338575300244038003884038),(134,13135613059882260045829),(136,130869946512859810582732806),(137,170426852614163),(140,84122639949852),(142,99515802738716),(143,84122639835164),(144,99516071190556),(145,8560320685028966555772),(146,99515802624028),(147,684629066775560221),(148,7933005268139209949286),(151,15237492545575058890802),(153,6789163017631221293095),(155,1581200),(156,309515538740357958981218697240),(157,338951812800633858215355602800630007504902),(158,93702007797175801845317650),(159,1116994973444087848),(160,102815276302364),(161,64986551989824697419333728),(162,86871620378770),(163,252565762612883706233334513673),(164,455610297319664785738731421792),(166,7221379648655664649396406255140868),(167,8120606745),(168,99516070953004),(169,113944468529414340394295302),(170,5679312392854520861130242727788564),(171,6899884012271906947100),(173,3984951620870580092969),(174,1031440325292490898),(175,1121498024188772392),(176,109961363914817),(177,1026889442637815849),(179,102816283877404),(181,2454438986106992697168941528875014),(182,869295894494847072),(183,720660061944643612),(184,12953575568),(186,1860019083643396115),(187,968382782207369312),(188,454903698498691117),(189,564558692552270035789703282716),(190,106115691323561),(191,120407194820636),(192,102814740275228),(193,120406926319644),(194,120409073868828),(195,105564391079989),(197,111),(199,12544240881518514544669),(200,202322890850352),(201,544992186539024425),(202,869299193835233324),(203,544991083806138393),(204,500913590166341366896403417463975120666630),(205,12752117862),(206,720660612707876892),(207,87971266199580),(208,24696946768),(209,869299194035961900),(210,1031434827734229094),(211,1657495094422839343),(212,119859318120492),(213,7969808684294551576709),(214,6899897523070789058588),(215,6024185169939091161677994892926982),(216,8412616116501465735209),(217,63144820480372211274722460207109242886),(218,136901345738792),(220,15385413319318253117513),(221,106114751537196),(222,869290396399943708),(223,881443836926966516547156230148),(224,124259512238235),(225,15237465500885067309091),(226,544964695325704217),(227,1031423831812808851),(228,21762362033678585266511876),(232,111231506067669251048808465),(233,544988883306356756),(234,7121258453055151571068),(235,46524440299866092451272149403598716932),(236,563005484597583892),(237,1121522213444173920),(238,33234371406946705213820349717265285148),(239,1441205211435065373),(240,97318121750572),(242,119989614136321549866778630),(243,8449577170191120539750),(244,170428664864806),(245,720660612505763868),(246,88521357598748),(247,106113677910044),(248,118758933528604),(249,846816276207984099405788676183),(250,8560320686677092515885),(251,6899897532966125273116),(252,88520954880028),(253,106113677860892),(254,118757524242460),(255,106113677795356),(256,88520417607708),(257,11275083816),(258,563005482718371881),(259,14500536994108237070340),(260,106113677860960),(261,106113677795424),(262,119997251088368066493784070),(263,4612140922125483876377),(266,175926222905389),(267,2008181402939800806741027747577860),(268,4612118411824532512793),(269,66524816064557),(270,3800484178484217061382),(271,8560307172579944472678),(272,1121506821087109222),(273,767592950393370124673956446261),(274,1026926276545945664),(275,11476992167),(276,869291496448401436),(279,99517145063468),(281,136902687850592),(282,102816284008492),(286,97318121644076),(291,68727597391917),(296,869296443176157224),(297,118757524480096),(298,56631627259949),(302,125905155678252),(304,869295894964207644),(305,92919806599212),(306,125905424130092),(309,1031448572972048517),(310,1062946280089681964),(311,125906229436460),(312,1396149972902354975),(314,8412471993069535789101),(315,1117020815994978407),(317,88520954478620),(319,16711630906),(321,170428261982233),(322,3209999210342414229510),(323,68916151172336262019121197),(324,1535775305246121990),(325,92919941062758),(326,96218610196582),(327,307042076882518959892279607340),(328,869294244153565228),(329,102762605809384902808027156),(330,12953575611),(332,792727003912568876),(333,3726571094802541346836),(334,1333091881000968227),(335,1121506821087338649),(336,7084360440964991942701),(338,130307497500716),(341,74961813432216913160536109),(342,455615435660289574526656888980),(343,767588112586946646435689562162),(344,20771378184469409485108322394425196550),(347,1896074823529308196),(349,4464548955138304581657),(354,445709193491759224618117136429),(355,106113677393948),(356,4464409339151407030278),(358,3984960646213588820038),(359,12953575599),(360,12953575583),(361,65288230010875998232322101),(362,95668988559405),(364,105564391800872),(365,208915598368813),(366,60755311598652749063069798),(368,105564390883353),(370,9187505468939475034215),(371,1783450743219552262),(372,53198639584163748913782828),(373,130303604662316),(374,1783483732595408962),(375,12819325087),(376,170430678081567),(377,19948788832309556472315908),(378,941362284021841948),(379,8338914712451395379244),(380,797232802831663149),(382,463926290916220973),(383,89467152236022004707598344),(384,7084279391566741110812),(385,842272098378350644),(387,66524816039984),(388,810716656765984820),(389,13135108693562130497572),(391,106114751733804),(392,1532048),(394,1396163717603147807),(395,10201563201),(397,616558822703837459852344754205),(398,5977434212547358064668),(399,8338788606713825362083),(400,195719848370212),(401,1076465325107781728),(402,1860055372158091323),(404,15906471981),(405,188022327369750),(406,842270997457535020),(407,1949886),(408,99517815881852),(412,190),(414,1657384043010170897),(415,8449451060056510767252),(419,158471136067117589551607054342),(421,477901076893251419556918919212),(422,110513871855712),(423,99516742271020),(424,58336906543589930118029356),(425,106114751643692),(427,7121298989300558536748),(428,3671534611866996201893288351637569),(432,63145794518837055615586245398241706008),(435,968388279832617056),(436,12080578612),(437,828761848245592092),(438,765073241440473391080256208902),(445,1556591),(448,15385147543714628214790),(449,58336906516547439484641324),(452,1603340297994346532),(454,869291496448401504),(458,1751925545827958790),(460,869299193835159705),(464,74960484928847244666822704),(475,12886147196),(477,972895731106512999),(480,1765436344710070278),(481,103),(484,7084364964907463475228),(486,16643981341),(487,63),(488,95668316930076),(496,202322891079728),(502,105556404969513),(503,3726679192189721223204),(504,544992186539089965),(510,16040452198),(511,106115020169379),(513,1031444174589943852),(514,1017922379182293094),(519,87970863480860),(521,1391672765245423664),(528,89070240825411),(531,3568263527441137181737739875197353055163187206),(533,108312768168068),(534,109412279795844),(535,116009349562500),(538,1769950940862922756),(543,11953940561512800755716),(546,15973490875),(548,3984960646211776692265),(549,1581243),(552,51682885410841),(553,179227241021511),(554,179227241136199),(555,118210990497894),(556,14362935495),(557,15369789542),(561,153933305765896),(566,1841997538375368710),(568,1044959371652808806),(569,15385134052159145861155),(571,1837526928123854914),(572,1603350193598963717),(573,188030850195478),(574,4612235516962132344882),(575,238),(576,1769972933713297474),(579,1751958535203815490),(581,4612230990269740589062),(584,120407396073604),(585,89070240825351),(587,14500744178934429007908),(588,1783494180170465346),(591,1477240606329217032),(592,107605466447052119063502884),(594,1783601380809252870),(599,13423386765),(600,1071984269830963302),(601,136902688022681),(602,4612230990270546010118),(603,262470491963644309505084358662),(606,114859759342600229875097606),(607,70125667436400930001584260),(612,7121285486749086908460),(619,114912723607648),(620,114912455172192),(621,101167217795116),(625,455610297135174820404750958645),(627,124825391345892443556487218),(639,1031423832416747564),(642,7261357683376508504022022390677508),(646,1031427131152957484),(647,1657385140911210513),(650,119311441666144),(651,136903762042976),(652,119311441272928),(656,136903761928288),(657,119310501748832),(658,136903761535072),(660,1117012018962432097),(661,977398780306587745),(663,732940295017587030204640067600),(668,19345137664821423367127046),(674,136902151053414),(687,563016481123377188),(692,1391665617010106388),(693,2256089380170781099071503422500276892527598042333881835526),(697,14496825440),(704,544964694721593349),(706,11274616861),(707,128108474212454),(710,19948788832312304915841028),(712,162730875363336),(713,99517815881786),(724,8707894634869057962028),(732,4464472393944773500953),(736,131407277514854),(738,128106594902118),(739,136904835407974),(740,128108473950310),(741,136904835899494),(745,1031442525658071142),(746,7464738891120019512143089597186096),(752,1860047676180676658),(753,8080435104440829116518),(754,136903627710566),(760,68727597736004),(763,74960522115102356704264236),(769,208915598762085),(778,7707625161601091249870353375412230),(783,842266049990410284),(784,15906668763),(788,28682973269609710580374689862505882422717125361670),(790,1648378493627318318),(792,56498437102628866890431573204974903302),(794,14021128846212858224676),(795,1121524408641626137),(804,13134568224770857803821),(820,3984960646214058582054),(825,4612172441275964211226),(830,1333121018059104294),(839,936859236364918880),(840,14499438098204019703812),(841,12101501001654193037329),(842,1121506821087338598),(843,1441254143661973552),(844,14794586003383372529668),(845,1878056573507805189),(848,13135468948546837192740),(849,14610114065644726231046),(851,3449141),(852,3481897),(853,3514709),(854,3547417),(858,3252489),(859,815249399357677612),(860,6936836652629852321274109764878340),(863,6287762398648417132700525083623428),(864,30529029805961730265759748),(865,129660319644891343849947155),(867,136903627571296),(870,1062975419631042662),(871,1878068121400131634),(873,1121514517668733024),(874,842272647463206956),(876,3252503),(881,3726634156192105267220),(883,563016480653221924),(889,262470491963644302907209203716),(897,7084364957759027281964),(906,3547433),(907,3219755),(911,1603340297994346537),(912,29016544167688114276597769),(915,3547437),(916,1603350193599430724),(918,544994935318323236),(919,32642952709671524061315084),(923,188022797295641),(928,3547447),(929,3383611),(932,6287710403050372086551845613469700),(935,1783485382601162818),(940,1387164214527172653),(942,4464598511229094699049),(944,1603340847750127651),(946,3252551),(952,3481969),(953,3514697),(955,6247291674973874257798069905047556),(956,299610506125025702532541022232),(957,13909408048055306428475),(960,6896269359053738382663893486051334),(961,56631627194409),(967,37783396272289715241459718),(971,3383639),(977,175926223003696),(978,900808995714924616),(979,61146678561387988617476065163821121542),(980,119696643086572628044152862),(984,3514721),(985,756693807639068712),(987,1860053722890649650),(989,136901345615968),(990,3449189),(1008,810737003167514676),(1009,864780198695960640),(1010,1121523862913359968),(1012,170435509895190),(1013,1116981777828708472),(1015,89070240825468),(1021,124259512262803),(1026,1026913082406707240),(1029,20804157447),(1036,8560307172579944448102),(1041,16711581748),(1042,8449577170191053504614),(1048,8781695138458540515430),(1058,1031433177661751398),(1062,136901345747046),(1067,968389382095683686),(1069,69217792367483099657945190),(1079,4612230990270545764358),(1082,106114550341728),(1088,98966247579700),(1095,12885696576),(1111,119860459012136),(1113,8707894637618642337836),(1115,118757994004561),(1119,12080390196),(1122,136904566841446),(1124,309515538851151002417701634052),(1126,208915598712891),(1127,1071980962973802535),(1130,110511187435616),(1136,170428262113321),(1138,8781618563517690724451),(1141,1121522212571758688),(1143,2556412094458193992617306003843190511270073978845671899142),(1149,837758600931737658),(1157,12483231802),(1177,8560320698774136848516),(1181,13577258555143807836205),(1182,3763523139640452431888),(1188,1657385142790234153),(1191,881516070650809622828257878022),(1198,1878069770868785172),(1202,136354073247864),(1203,46524318605406657152520180476988669956),(1214,864793391426134080),(1216,66526762426393),(1217,60755311598650549368684640),(1218,3984960646214058582038),(1227,175926223028269),(1228,175926223003693),(1230,196819494387759),(1235,66524010659860),(1237,12544330965057813422100),(1239,68727665008748),(1240,1396163717401821215),(1241,208915598770235),(1242,30528587007530124999688221),(1243,544994933908971565),(1245,3416405),(1246,3547457),(1247,20669964308),(1249,169328750534692),(1250,3481957),(1252,89070710726753),(1253,14647012050793696116740),(1255,544991083806138388),(1257,66524816064544),(1258,3383607),(1260,3383655),(1262,933433086414381757138613772294),(1265,3416445),(1266,563009331411771440),(1267,3800484175185682210836),(1271,169331569106985),(1274,32040076422541273087885342),(1275,2531449),(1276,118761685459091),(1277,1387164214124494893),(1279,229252738228249),(1282,1657393389731446829),(1284,454911396019609620),(1286,1333094629780037670),(1288,3547445),(1292,1071982616738316390),(1295,563017031013466160),(1296,14499438098204489588742),(1303,8560118009301034098824),(1305,117657945423937),(1307,9187509982986476257382),(1309,833265447134494760),(1310,833265447134036008),(1311,74961850253654614978216056),(1313,833258850064728116),(1315,14631403719),(1316,66525956964372),(1318,1441187618108006423),(1319,2924665),(1321,186922815750164),(1322,106115020038291),(1323,101167217713299),(1325,106114751733918),(1326,1121506820281933977),(1328,125906430894243),(1329,110511657263200),(1331,3416421),(1333,454916893577682985),(1335,136902688022697),(1336,6936836650513678707587106868469766),(1339,170428463489062),(1340,454917442998018084),(1344,125906229420180),(1345,10201341976),(1346,544992186539253796),(1347,169328347742228),(1349,66524815949856),(1356,66524010545172),(1357,1031432078150107238),(1358,68726255165481),(1360,454908645898338309),(1365,136902687924377),(1366,47832916992025),(1370,8781695132960982376550),(1371,864790645600100416),(1374,175928370536465),(1386,1062975417483559014),(1389,9150400305012298367096),(1401,68727665008741),(1403,1657439570226421801),(1404,563016480653221933),(1419,3514649),(1425,207261901692953),(1428,66524010545177),(1430,10330505466592283009044),(1433,136903627645081),(1434,1531279404482240532),(1435,175926222856224),(1439,1603340847750389796),(1440,1603340847884836937),(1443,544988885588221977),(1447,1031430429688086697),(1450,544994935452770340),(1452,563016477431930921),(1455,14021128846212858413101),(1457,1261061224058265608),(1458,32644723700687040875364377),(1460,66524815925280),(1466,1477234008990973960),(1469,1387164214124421140),(1472,20669964324),(1480,68727597735995),(1483,170427859386390),(1484,3984960646211441074212),(1486,10920927384338698674184),(1487,102816485245076),(1489,869294245227561108),(1495,4058770141607484850249),(1498,1261055726097432584),(1500,14351864145614343290884),(1507,8120606756),(1510,188022327394326),(1511,62870636635070971071570060),(1513,66526762426438),(1515,66524010618921),(1516,169328347815977),(1520,544964695325777961),(1526,66527231909929),(1535,7969822190145161560087),(1539,10330361344806667599889),(1541,563016480653156393),(1542,10330613552982870114321),(1549,8120606749),(1550,66524010659865),(1552,1441187619047579689),(1553,4612181469918313087024),(1555,8560320684479412084900),(1564,1481701871268823048),(1567,1121464483781984328),(1570,1603406818917769252),(1572,911234489611508778457467584558),(1577,1333090231464960005),(1590,233662260805680),(1596,70126146975193350909665413),(1597,47830433693703),(1603,202317387407369),(1610,11363649245406598373396),(1616,195720251220004),(1617,810733155279609988),(1619,169328750534681),(1621,6051198665896525602885),(1625,1116992225403764856),(1627,1540348733660561433),(1629,1657384043010138129),(1634,1947311887884293657978207954206726),(1642,3448953),(1647,74960485181075215837495444),(1659,13135613063734913212436),(1669,10330361344806667583505),(1673,14631403644),(1677,13134644787066249257001),(1679,1603340848153272388),(1680,89467631815305588562509832),(1681,68727597793339),(1687,563017030409199652),(1691,815242252062261292),(1698,4563836947),(1701,1031430429688012948),(1715,169331569106989),(1718,34088417435670),(1720,454903698095939609),(1721,8560320675682312167557),(1726,3726679199885497278489),(1732,1049464070926041191),(1744,842272647463247916),(1748,14315015690164528848900),(1751,1585320401457192992),(1753,66527231909933),(1756,25502392427),(1762,4612140911130032021512),(1766,12483043386),(1770,1441205211434917905),(1772,102258474131485),(1776,136902688120985),(1780,175926222757905),(1783,544961945942671396),(1784,169328347742237),(1787,544994935318143012),(1788,13135613063734913171476),(1791,1603350193733672996),(1805,1477288985042165768),(1809,237708971094869580593655521284),(1817,8412273784101080997913),(1826,1878056572702367749),(1834,195720318328899),(1838,454899300653506601),(1842,810740296265924657),(1845,136354743648365),(1847,66524816064560),(1849,544971293200916521),(1856,21475369007),(1860,136904768495769),(1869,1441187617906696224),(1885,1603336999258103813),(1889,237708969987889299084955287558),(1894,9150616484391481917560),(1905,1387164214124494853),(1916,186927177818165),(1937,815244452360765564),(1952,815240603264786556),(1955,111233572112012157292773392),(1956,162738995732487),(1957,20669964307)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38431287e90961 0xf431e85790c9e 0x3d243948e551682 0x299c4ae85510ee2) (w 0x1fe43ff89d50e2a 0x10dc33387f71006 0x23f201ec6090682 0x91401e89e5173e)) (q (w 0x6c409081dd045a 0x18241a0865d0bce 0x6043f0403d80a2 0x9ec0d640e18282) (w 0x22dc32241ad8242 0xd0433187ff0ee2 0xf413d85230c12 0x374028817b04f6))) (q (q (w 0x121c380824e807b 0x347c017857f0f02 0x10dc67b859f0b2e 0x19d450887768363) (w 0x19844d788030aa2 0x22843738239049a 0x4fa0eec81f114e 0x201432e81dd035a)) (q (w 0x5ec06e8051007a 0x1dc43d38360807b 0x2da41f389bd13c6 0x86c40187f90ffe) (w 0x229c30b833b0cc6 0x37401e8139103e 0xf6028814b02f6 0x1fe453389e316bd)))) (q (q (q (w 0x248a06ec4370cce 0x16c4c8417b808e 0x26420d6c03d04f6 0xd043bc41dd8f76) (w 0x6b4492814b0486 0xd9a108c051007a 0x11c42ea8459098a 0xa8c2cd82790af2)) (q (w 0xe3a127c437150a 0x8b420780950662 0x1dcc3b8824f04b7 0x20043ff871514ce) (w 0x255433388030ff2 0x14432e827b0bce 0x388a127c1210682 0x1dc41548645190e))) (q (q (w 0x198440187ff0e2a 0xd042cf843b087a 0xcc469b838e84fb 0x67c0b4809501e2) (w 0x9ec154805d081e 0x96c38a81210682 0x93c29186631006 0x249413d88f30242)) (q (w 0x22ec108803d035a 0x1834143405d807a 0x293c13e40f180a2 0x8fc0a580f108be) (w 0xf449280510c1a 0xf445d805d035a 0x6c54e8368807b 0x5ec00183b710f2))))) (q (q (q (q (w 0x157a02ec03d00a2 0x1c0c66f40f18c12 0x237432e80f1045a 0xf4028805d02c6) (w 0x49400a40f1924a 0x7ac20780eb02c7 0x7dc04982010282 0x278c4d9886506de)) (q (w 0x2a7443186630ff2 0x3c400183b70c12 0x176028803d00ba 0x17402880030271) (w 0xf40bd831702f6 0x32417988ee81d7 0xa7415180990e3e 0x1c545338e4500be))) (q (q (w 0x200c3fc89d50d5a 0x185c3338df70fee 0x8fc66a87df140a 0x174488882f07da) (w 0xf4433805101d6 0x302c18b4099924a 0xf4028805d01d6 0xf416c405d8132)) (q (w 0xc8c19c403d80ba 0xf202ec47f0ae6 0x30c62440998aaa 0x1acc3e9806f0136) (w 0x30e04c89248137 0x27d422983970a11 0xd7418a8763017e 0x13844a18497043a)))) (q (q (q (w 0x90c6508341009e 0x1e5c4ea85430aa6 0x45459a89c50e56 0xd0415187330d56) (w 0x90c6f887310d52 0xf4028836912ee 0x90c6f840bf8186 0xf3c73740eb93ee)) (q (w 0x2fc0758e6501e3 0x30c028803d0aaa 0x2fc28c805c817f 0x3c202ec09903ba) (w 0x30c02e80998682 0xc2aa887a80bb 0x176061803d00ba 0xf205fcb9110c9))) (q (q (w 0x67a01ec05d0b0a 0x1dda02ec27b0602 0x154411c824d0c06 0x1ec02e88671652) (w 0x278c4d988f70282 0x198440187f91422 0x1824488882f11ba 0x28f44c1405d82f6)) (q (w 0x1ee14b827b0242 0x30e0a083c90da9 0x4bc2bd8a710525 0xd9419284730506) (w 0x13844dd879713aa 0x11fc1fe81f081d7 0x20bc48d800b0a2a 0x2602005c17b1222)))))) (q (q (q (q (q (w 0x30c47b800b01d6 0x219c1bc8911105e 0x25f40bd891500f6 0x199c3fb87f90186) (w 0x894304891500ba 0x2e0bd803d00a2 0x1760908a3d0721 0x299c2a085510361)) (q (w 0xdbc0fb40c39376 0x24942aa800a81d7 0x3c613c81128017 0x245403d8af911b9) (w 0x15540bd8051044a 0x253a03dc03d0016 0x19943fc89bb14ce 0x1ee03d89248227))) (q (q (w 0xaf40d581770159 0x17140948457156a 0x26d2056c0830a46 0x92c46441398492) (w 0x150439689ab0b2e 0x299c4dd84370c2e 0x20bc49286650ff2 0x136400f417782f6)) (q (w 0xdc17780590402 0x5ec69188f70672 0x5dc48a89250c2e 0x144005807b10ce) (w 0x3fa005c9250aaa 0x9ec0a8836900b6 0x139c3b5806c80f7 0x182c34886f30d66)))) (q (q (q (w 0x351455082390bfa 0x113c083857b0276 0x19c44aa85c7086e 0xd741da85251556) (w 0x250c4bb899109c2 0xc14b807b10aa 0x1f9203dc15106d2 0x3fc4c84107876a)) (q (w 0x25dc504895482ef 0x2aac03d81150aaa 0x1ee0a8836902ee 0x2bcc2a881e50931) (w 0x27540278f4b0d42 0x39544018a110fee 0x182433087f914ce 0x24c26c8bce835b))) (q (q (w 0x59c11a81e100b2 0x32ac2f841b184f6 0xc0c08f809504c6 0x30c47180830362) (w 0x26cc0d6882711b6 0x1fe453389e31caa 0x77630482970cc2 0x7de11783a906d5)) (q (w 0x772108c1670659 0x6420eec55503ee 0xb9c1a28a8b1d86 0xf741f283e70ee2) (w 0xb243ff810303ca 0xc33189a7178e 0x23cc1ae894310aa 0x3684486419183ee))))) (q (q (q (q (w 0x17f403f89d283ef 0x154c089818f0a86 0x3a046f487f91376 0x1fe3318803137a) (w 0x31c02182ef0671 0xc1c09981e88087 0x20c0218133921a 0x8bc1d4807f12aa)) (q (w 0x200c4ea811111e6 0x250c42a86630fee 0x1ec0ee89770322 0xac42aa80a68087) (w 0x21e400d860906d2 0xc40b886910f6 0x80411e808080f7 0x218c432816101d6))) (q (q (w 0x18240d688cd0186 0x278c40b8869052e 0xc43d86630ff2 0x21ec03d807f90de) (w 0x28cc001881710d2 0x3fc1b440438086 0x21ea03dc1511322 0xc40b886900fe)) (q (w 0x29e1d480ac80ff 0x2b6021851904a5 0x3a044e981cf0781 0x17f430584811bd2) (w 0x250c4de81130a86 0x30e42a86631006 0x20c46a83110265 0xea41e780c312aa)))) (q (q (q (w 0x7f408888f3045e 0x198c3fb880313aa 0x2b44a188550a32 0x2c02180e500f6) (w 0xc4203dc051007a 0x21a4158890b01b2 0x182443c8517102e 0x6c1b4800310f6)) (q (w 0x10c03f800310f2 0x1ec0058051007a 0x41c12a85c68087 0x60456d407b82ee) (w 0x1b0203fc391033e 0x34bc23e80e30496 0xd9433c83df0ce6 0x15042a8807f1216))) (q (q (w 0x4844c1895303b2 0x2144028861704f6 0x25d42aa84e10f76 0x1ec1b48a430f76) (w 0x1ee0058051007a 0xf403d80e51321 0x26dc1f28cc480f7 0x20e410d8a8b00ff)) (q (w 0x9ec090898301ba 0x36cc01583a90aaa 0x14430b80030676 0x1ec056c00b007a) (w 0x3666d9802a8187 0x19943fc860d0371 0x260c0e58b6881bb 0xea405280dd12aa))))))) (q (q (q (q (q (q (w 0xf403d80c301b2 0x308a03dc0510016 0x1faa061ca1f0c8e 0x6ac0a18cb3063e) (w 0x2b6c28c827b0242 0xeec02640dd8aaa 0x30a026c9f90caa 0x39419d80dd06f6)) (q (w 0x13421b861713f2 0x260a026c51908be 0x1554061c27b0242 0xda4521804d12a6) (w 0x2c028899102ee 0x10c03d803d01ca 0x86c0898198809b 0xc306833b16d2))) (q (q (w 0xbec33287ff0ee2 0x3641d480a50286 0x31206cc94310aa 0x30c0538e811bd2) (w 0x3c8c4de8a670ee2 0x200c3fc87ff0752 0x25546d986630056 0x134056885501b2)) (q (w 0x14403d851913f2 0x136021800b007a 0x19a44c289bd1499 0x145c5a08a330f86) (w 0x29bc19d866f02c2 0xa5c43c815f109a 0xc43d861710c6 0x21bc03f8b6880f7)))) (q (q (q (w 0x21a430b80030436 0x1ec001887b102e 0x144021804d017a 0x2e0058003007a) (w 0x56c21b8a6312a5 0x22e41ae80511cd6 0xda400582c701da 0x10dc119886c807b)) (q (w 0x21ec43c860902b6 0xda41ae803d10be 0xf600582c700a2 0x10e00d815110f1) (w 0x31ec142403d807a 0x4b4379404d821e 0x11e43b08ca102aa 0x271412188e10506))) (q (q (w 0x15042a889d5162e 0x1cc445889311086 0x329c026872b0e66 0x242c2008609021e) (w 0x1441b4800b0896 0x37e421b8952809b 0x1aac4e285730a2e 0x43c65387330e62)) (q (w 0x1454030407b80a2 0x1824026807b00c3 0x112c485836900a2 0x552026c00b058e) (w 0x2c5c09a828311c2 0x1cac399897713aa 0x43c4aa8b7b0bca 0x22ec4c880531c66))))) (q (q (q (q (w 0xda4225890b009a 0xf4005840100a2 0x13614a80b2807b 0xe1c0c4862104d9) (w 0x98420781eb023a 0xb440b883530126 0xce4005804d058e 0x10dc0ad403d807a)) (q (w 0xd7442f886d00f7 0xda400582c700b6 0x325202dc0510c2e 0x1f0c3db8a1109ea) (w 0x242c2cc86790f72 0xecc11080f50af6 0xda41ae82490016 0x26a03fc0510c2e))) (q (q (w 0x1f7c4e284970e3e 0x1cc42a08dc5087a 0xcdc3c1815b056e 0x1fc42f886917b2) (w 0x92430b805b08be 0x16e1b4835d00a2 0x884485817912a9 0x21ec1d9878301ea)) (q (w 0x2c028805b1176 0x1cba02dc369007a 0x22ac243805f1b52 0x43c1078541087a) (w 0xc841c486490d52 0x27ec39889c50c2e 0x1cc44e28c450492 0x14430b824913f6)))) (q (q (q (w 0x17c14080a880ff 0x92433e8c530ec2 0x2c5c39589d50c2e 0x1cc44e286a90e66) (w 0x29e087835d13f6 0x2a61c482f10525 0xc2c2f280fd1161 0x27540058401014e)) (q (w 0x1cc44e28c450e56 0x185c124835d13f6 0xf403f8051007a 0x1fe1b4805b06ba) (w 0x22ec719823312a9 0x2c163805b00fe 0x1ec4a9405b86d2 0x125c04d407b80a2))) (q (q (w 0x11e41c48dc50a82 0x185c2248249066e 0x1cc43b889c506ba 0x1fe22f893f17b2) (w 0x1fc228810f0151 0x1ec030897509c2 0x1cc44ea86ab138a 0x2f6430b872b0e66)) (q (w 0xd7402d88b91322 0x2c02883690492 0x3dc207405b807a 0x1ee439886d0dc6) (w 0x1ec5b282191299 0x1ee19b860d047e 0x1fe43d8b6512a9 0x5c429080cd00f6)))))) (q (q (q (q (q (w 0x183419b890b07ba 0x3d420c823f0cde 0x6d43dd86d304c2 0x52203dc2c7074e) (w 0x106400780850072 0xe941c8826101ae 0xaa2007c2c70242 0x254c03581af066e)) (q (w 0x185c11f8851127e 0x1cda01cc0511322 0x4bc3558a710526 0x1ee43e087970386) (w 0x17a042c36509c2 0x150437284b70d52 0x167c21d84f902aa 0xfa41f580850712))) (q (q (w 0x1e0c225890b0432 0x8fc428893f0802 0x25d409a89910c2e 0x21e401c845f00c2) (w 0x16c03d88b9001e 0xe601e800b00a2 0x25545998a0912ed 0x30201ec00b00a2)) (q (w 0x117c110857b1d76 0x2154005887b007a 0x2714354872b13aa 0xe408a8b7b0e62) (w 0xdb201ec0511176 0x242c2f2897709c2 0x14c6b8844b12aa 0x2c0288b7b007a)))) (q (q (q (w 0xe408a88551176 0xf61b480390aaa 0x19b42aa863710f5 0x2c01e83a70f76) (w 0xa541cc403d8072 0xe401e83cc80b7 0xd944d886be8073 0xba423c88db11d2)) (q (w 0x299c72a87f713aa 0xf630486610ff2 0xef401e851903e1 0xb3c1a980b7083e) (w 0xf7414a82d102e2 0xf6163865d0802 0x106c02fc32707c1 0x18243ff8771007a))) (q (q (w 0x7c201ec2c70cc2 0x1ee049840f02ca 0x5c41678353083e 0x217c19c82c705a2) (w 0x2c01c8051007a 0x2161d280be807b 0x112c168835304c2 0x29c04281a2814f)) (q (w 0x2c028803d0896 0x23ca01ec5550072 0x22ec43d802517da 0xe40058051007a) (w 0x21669188da807b 0xa5407d8617001e 0x2192053c0510016 0x185c14a80a71a46))))) (q (q (q (q (w 0x1a3a053c00b00a2 0x238c66a87df15ee 0x185c0058bed00ae 0x2c01c800f00a2) (w 0x1c7c23c809a801f 0x1c5453384970552 0x200c3fc85410fbe 0x8fc30b866119aa)) (q (w 0x15c20d83271732 0x21a4163823f0c2e 0xe400580a7001e 0x3e2aa8051007a) (w 0x228a02bcaf91141 0x82402b805b1722 0x2c028800f10be 0xaaa007c03d0072))) (q (q (w 0xe432e860d069a 0xf443d80510016 0xb1c20d400f801e 0x82c14a8004807b) (w 0x3c0a5800b02e2 0x31b43ff40578072 0xf41938667065e 0xe402b85550016)) (q (w 0x132202bc0510c12 0x106c43a80c7077a 0xa5469188a2814f 0x2a6028800b0c12) (w 0x17c05389b31145 0x1fe43ff89e30ee2 0x18240a5865d0cc2 0x15c00580510152)))) (q (q (q (w 0x228a02fc00f0072 0x1fe44f189b30896 0x14400586170cc2 0x15e01c805f00ae) (w 0x299c06482450219 0x1fdc3fc89d51376 0x243405b83650cca 0x250c1ee829502e2)) (q (w 0x22ec028800b0672 0x3e007803900ae 0x5c201cc3af015d 0x17e1d8805782da) (w 0xe610585250071 0x21e202fc05f0671 0xb4452d805f071a 0x18a2053c00b001e))) (q (q (w 0xf142a08551060a 0x4c439c87430736 0x35b44ff8d450e56 0x214449f8437194e) (w 0x1844a983650cf2 0xe8c1b48555016e 0x186485805f02da 0xf741d18aad06d1)) (q (w 0x29c030897502da 0x17c1ee829502e2 0xce400780510016 0x7c26281a080bf) (w 0x182433087ff0ee2 0x17c0b8820b00a2 0x376446d405f8016 0x17e02f833880c3)))))))) (q (q (q (q (q (q (q (w 0xe452d831b04c1 0x255414b82d102e2 0x26441d886c7013a 0x1074104831a8073) (w 0xec414b830f007a 0x1062053c09d12aa 0x2a64c883b1058e 0xc6c09c87bb06d1)) (q (w 0x255414b80a70152 0xec43638977013a 0x18c201cc0391322 0x200c3fc8a111376) (w 0x7c26c866512aa 0x14401c894310aa 0x23cc1ae83af10f6 0x5c402f800f0746))) (q (q (w 0xf201cc00b0822 0xe419c403d861e 0x2c02b800e8073 0x103a005c3390072) (w 0x80a007c1eb1946 0xf3c41180511cba 0x6ca01cc0470016 0x1a9c3aa880f1baa)) (q (w 0x22e449f885113de 0xe444780731322 0xda201cc0510016 0x2c01c88dd00e6) (w 0xedc25989548073 0x6d400d8a6b0a92 0x152404c899080af 0xe4101888f00ae)))) (q (q (q (w 0x252201cc0510016 0x223c00540578c4a 0x2762a4800a80bf 0x29e0ab81f90421) (w 0x2aa054c11d02c5 0x2ae55e8b8103ca 0x8b40f280f10569 0x28443a089bf1702)) (q (w 0x4641bb80a6815b 0x1292053c1410fde 0x85a056c9bd015a 0x11bc59f8597004e) (w 0x151c05687750f86 0x250c42a82970a7a 0x9e21b8d450996 0x14f42cb8547042d))) (q (q (w 0x284453382b71dc6 0x19143f387dd0fbe 0x132c6a28027064e 0xd7442a8297086e) (w 0x2b65558990804f 0x79414d81170299 0x1e543e1853d0e9e 0x284405540af886e)) (q (w 0x9c6a280af137a 0x171c0568955086e 0x26441da894310aa 0x275409e402786ba) (w 0x4ec5d787b90b6e 0x2ae1ae8b41059a 0x2ac05789bd0949 0x8e40f286990db6))))) (q (q (q (q (w 0x132c6a28a79049a 0x2ae2bd835d086e 0x9c05580ad12a9 0x21ec1da894310aa) (w 0x2c02189911046 0x17c04e80510072 0x26f40ef81f6804f 0x8bc1b5865f1006)) (q (w 0x9c02f80730752 0x2c04e887b0072 0x42a013c05f0006 0x43c1ae8a9903a6) (w 0x1ab450887f713aa 0x1dc43fc89bb1006 0x1faa055c6610ffe 0x67a056c11f0232))) (q (q (w 0x215a057c1ed02fe 0x2aac43d40b389d6 0x24ec03489551322 0x27143b8804f188a) (w 0x359c395873113aa 0x9240bd80030c1a 0xe4005836900a2 0x295c3d24069804e)) (q (w 0x15244c840bf94ba 0x95c1f780bf0183 0x2c1c8822d04ce 0xa5c51d812100a2) (w 0x9c0bd80690072 0x5ec00580031506 0xf6401b82d480d3 0x2be455b88dc806f)))) (q (q (q (w 0x25da05fc051124a 0xe242cf81290ad6 0xe44116826706b2 0x21541d481210c1a) (w 0x1fdc3cb89d51286 0x1fe45338803137a 0x1ffc3b8893b12aa 0x36cc01585490cbe)) (q (w 0x9c0288039017e 0x21ea01cc00b00d2 0xe402f8549168e 0x9e03480270016) (w 0x75a01ccdb300a1 0x1c45b1405f83a6 0x17c51086b30782 0x92c19e899d0a0a))) (q (q (w 0x17e2cc8b41046e 0x2a034c1c912cd 0x9e01380718a96 0xebc20c817d0451) (w 0x8b45aa40bf83f6 0x152c05f405d80ba 0xb12061c0270016 0x378445c40c587e2)) (q (w 0x183406240c78f06 0x30c0138051018e 0x242c3128444818b 0x203c3ef89b31292) (w 0x8fc4c88dff0f7a 0x31414f80c31172 0x31e028860d004e 0x1834013840100b9)))))) (q (q (q (q (q (w 0x153c06280c700a2 0x1d7400580c31176 0x30e028860d018e 0x31645c8d891d11) (w 0x2fe0618027017e 0x1c030811513cd 0x9c1b480bf00a2 0x1e0c0618027018a)) (q (w 0x1f409b400780a2 0x8b43228327057a 0x2d543b888a104a2 0x199426587ff0326) (w 0x18341f8827711c6 0x197406180270016 0x107a003c00700a2 0xe940fd841902fa))) (q (q (w 0x2c01380070a96 0x2fe0da88b880c3 0x142030c00700c2 0x153c013840100ba) (w 0x183400380c312aa 0x176005806100a2 0x19943fc8a671681 0x184028860d00ba)) (q (w 0x1ef43ef804a80bb 0x64c4a989911a36 0x1c02e829705ca 0x1e028800b0186) (w 0x242a025cb8106d1 0x9c1b4844b05fa 0x183402f405d80a2 0x27643568a670ee2)))) (q (q (q (w 0x1fdc40187f90ffe 0x209c46f88630cca 0x1c005857b07e2 0x1440c9805d00a2) (w 0x81c1e0405d80ba 0x7fc0b8405f8a72 0x1062030c417083e 0x296c061c17103de)) (q (w 0x3161d1806106aa 0x1743c1854b017e 0x2fe028800b004e 0x6e44ce81d300d1) (w 0x1dc45d1833d01ee 0x8dc12589d90d5a 0x200c3fc87ff045a 0xe8c3308b550fee))) (q (q (w 0x215443d89431176 0x17404e860d0af6 0x2fc0288027000e 0x14405f81930016) (w 0x27144078634800f 0x264402587310d4e 0x151402883690492 0x242a025c007004e)) (q (w 0x12c45d844b013e 0x1441b48249004e 0x2e4046809a8097 0x27141718b9d0e3e) (w 0x1c8c21d843d0d52 0xadc0ad87310fbe 0x1834124875902f2 0x242c1af814b066e))))) (q (q (q (q (w 0xda400380270896 0x8a02ec04b00a2 0x128417f82c10506 0x1aa44e282e305be) (w 0x1cac398872313aa 0x92443d8759056e 0x81419b860d052e 0x1441b4804b00ba)) (q (w 0x2c2a5802701a6 0x7bc0de40238072 0x2814193841b0073 0xa54222819b0c4a) (w 0x2c01188be8097 0x1c401380c50047 0x103a02ec00b0406 0xe441b88275007e))) (q (q (w 0xe940fd81210716 0x9c005854b007f 0x1a6011805d052e 0x9c00386951321) (w 0x8fc03f408d8046 0x17419b80510c1a 0x2c2a4808d00d2 0x8c01f802680d3)) (q (w 0x1662011c05d052e 0x299c02b897711ca 0x1fe43ef89dd04f2 0x198c66a8df71bde) (w 0x8fc42a894310f6 0x8c22f83370c1a 0x1a4028805d000e 0x1c5358954800f)))) (q (q (q (w 0x1c4005805d00a2 0x182003c00b0a92 0x22ec4c8830f0762 0x30fa011c027000e) (w 0x21ec6b880531afa 0xda4011899101da 0x1c013800b00a2 0x6ec06183528047)) (q (w 0xc3c114403f80c2 0x1a6c08181be80a7 0x19843fc89cf14ce 0x215402988bb0486) (w 0x250c42a80aa80af 0x21ec0cb88f310f6 0xc7202bc8f300ae 0x9e4271835100ea))) (q (q (w 0xf740b88a7700fa 0x7ec47983af06ae 0x14402b802280bb 0x1c400380270016) (w 0x32c068834a8047 0x65420f829502e2 0x22ec117830f0746 0x15e0038023004e)) (q (w 0x152c03081fb0161 0x752030c87b074a 0x1a614883a509b6 0x8c01380610015) (w 0x1944864061800e 0x26444a18855009a 0x15c030854b0036 0x9c00580510046))))))) (q (q (q (q (q (q (w 0x382003c09d000e 0x2e207819f012a 0x19c0f18c390d25 0x60404a80148037) (w 0x259200ac19f081e 0x103c0cf8097030a 0xdfa011c141015a 0x9b2013c3630206)) (q (w 0x18c235404d8bf6 0x15e2c7800680a3 0x1ea2030c44b11b5 0x115449e876503c6) (w 0x4140e6805e80c7 0x2ed460380f902b2 0x1ab43fb89d5026a 0xa9a032c06b1006))) (q (q (w 0x1ac0448625119e 0xcdc22d89550082 0x295c51f4067800e 0x4fc4524071800e) (w 0x1f6220800680eb 0x1a03fc269000d 0x169c003408d8b5e 0x27615280068137)) (q (w 0x187204fc057087d 0x97c00340ab80ae 0x2e613980068163 0x1a05fc259000d) (w 0x2d3c00340c38b56 0x31e6a58006818b 0x1a065cd73000d 0x216c00340cd94c2)))) (q (q (q (w 0x34e286800681a3 0x1a06bc933000d 0x15400340d99d9a 0x37654d800680ab) (w 0x1a070c5cb000d 0x174c00340e38806 0x3ae412800681cb 0x1a076c587000d)) (q (w 0x1b3400340f1908a 0x3e6613800681eb 0x1a07dc45b000d 0x286400340fd95aa) (w 0x4162e4800681ff 0x1a083ca37000d 0x9ac003410b98f2 0xee01d8006821b))) (q (q (w 0x1a088c8b3000d 0x5740034113838e 0x4a64628006822b 0x1a096c1a5000d) (w 0x23ac003412f83b6 0x4ce12e80068263 0xa3a050c0a1000d 0xcfc003413980ae)) (q (w 0x4fe2d480068277 0x1a0a4c26f000d 0x994003414d89fe 0x3be077800682a3) (w 0x1a0aaca81000d 0x7d4003400d801a 0x11602b804482af 0x1a016c0570059))))) (q (q (q (q (w 0x48c003415983ce 0x15e02b8086800f 0x672043c095081d 0x3441141238306) (w 0xbac000400d808e 0x2062023c22b0382 0x274689415b81f6 0x57e5eb88ba82bb)) (q (w 0x3d20b0c28d01fd 0x3ec0768457043e 0x5b6257826c82c7 0x41408585e301a1) (w 0xc3c0b6813e81a3 0x1fc07e410b82a2 0x2dd40a3846681fb 0x10ac06e413f8996))) (q (q (w 0x31c03f83730196 0x4141d180c507fe 0x155401c8382818b 0x117c41883fd005a) (w 0xe6082829701f6 0x69c32281d3068d 0x21ec265810f03a2 0x10042a4805d005a)) (q (w 0x42c2fd854b052e 0x1dc445f804f0072 0x200c3ff89d50d5a 0xbb201cc6630fee) (w 0x184c300820d0a7a 0xb9a02ec94306ba 0xe6c1cf81b7041a 0x18ec31280ff04f2)))) (q (q (q (w 0x1741ae81a7067a 0x15244a1802d0996 0x28443b888bf009e 0x1fdc40187ff13aa) (w 0xe601c82970cc6 0xb202ec3fd02c1 0x272415740c7852e 0xe7c09a887b03f6)) (q (w 0x14a407882790516 0x25dc063845f08b2 0x22fc1ae854b0a92 0xe433187f713aa) (w 0x16605780588073 0x2245b1859100c5 0x232031c4cb00d6 0x2cc0ae801d00fa))) (q (q (w 0x4cc13c8b970256 0x7607680eb01ca 0xcbc1fe80591a25 0x103c04b809302e2) (w 0x32ec1ca405983f6 0x2343af82f10bf6 0x8c4219809f0d72 0x2a1c529822d0482)) (q (w 0x2434470805901ee 0x117c2a3816f014e 0x1fdc3cb89d501da 0x1fe44dd88031422) (w 0x21ec0fd87ff0ee2 0x2154331897702a6 0x1fdc4ea801d1286 0x762a588bb0cc6)))))) (q (q (q (q (q (w 0x1ac4312803300dd 0x9e408b8bb90962 0x2a1c0e282ff053a 0x8ec19b8a0d004e) (w 0x284438a8771003a 0x3b433188030ffe 0x22fc1ae80fb08be 0x7645d894310aa)) (q (w 0xbc41f582711b5d 0x32ec074863a804f 0x17ac2f686ce8067 0x13cc019c0330272) (w 0x24344708027027e 0x21ec0fd816f014e 0x250c42a835d00c6 0x1ab43fb89d50ff2))) (q (q (w 0x1ec43b988030e2a 0x19843ff87711002 0x1662a3853d0996 0x243447080270065) (w 0x21ec0fd816f014e 0x151c02c84e102a6 0x250c42a835d0a7a 0x1ec43fb89d50ff2)) (q (w 0x19843ff87711002 0x25545f0854b0996 0xd742a488bb003a 0x31400ec039117e) (w 0x196c26f8a48804f 0x1524003814d01ee 0x3ec0a480c30866 0x2d4061400781da)))) (q (q (q (w 0x3b407d809b0067 0x295409a887a8073 0x1fbc2268977179a 0xe4058821f01d6) (w 0x1fdc3cb80070a92 0x3ec076812d0cc6 0x30343a4805e800f 0x118c5b185910062)) (q (w 0x1ac15d8bb5026a 0x22ec4aa887b00c6 0x152442a894300d2 0x1ab438a87730f62) (w 0x1fdc401880113aa 0x1fba018c4010cbe 0x33402cc3910172 0x21ec1d28a550242))) (q (q (w 0x1dc42a488bb00ce 0x20043ff87150ee6 0x1c01886631006 0x87a003c027003a) (w 0x152c003401d885a 0x1c039888e800f 0xc62a483b6804f 0xa2c215812d01f1)) (q (w 0xee1d4803b0226 0x41407d807f0186 0x17e01380070062 0xc1db88690979) (w 0x34c04c807480c7 0x278c4de80630242 0x200c38a8f490ff2 0x1c44780270cce))))) (q (q (q (q (w 0xdc051406780be 0x55408a84ed0302 0x18c01bc1210cb6 0x26647a485931b9a) (w 0x1c544de80fb025a 0x198c3fc89e31006 0xcec0c5804080c7 0x198c3ff877100c6)) (q (w 0x17c003888f004e 0x1902003c54b00ce 0x89c072402786f6 0x3ec14a80df0146) (w 0x58c05880328083 0xce07680fb01d6 0xda003c0070181 0x2fc16e403781f6))) (q (q (w 0x20c0148079097e 0xb1c08283af0a46 0xf404081708053 0x205c3c7403d861e) (w 0xd7402fcc1d10d2 0x112c01e8611010a 0xf4422f8029018e 0xc0a014c00700ba)) (q (w 0x1dec46d81b1021a 0x23cc00188630cc6 0x3ec46e802b11be 0x269c07b8014807b) (w 0xf4400ac14f10ce 0x50401e835d00ba 0x307405e886680c7 0xf41ae806300cf)))) (q (q (q (w 0xddc08684be80c7 0x20c29181410362 0xd84095847a80df 0x26f44f1877102d2) (w 0x1fe43ff80f70f2e 0x198c4d387f71006 0x3b0c01340738296 0x85420683dd07ce)) (q (w 0xe043a987dd0176 0xf441ae8072804f 0x564037802d0542 0x3ec03185230106) (w 0x17422f8105052e 0x1144324063807a 0x30744338869102e 0x1d61ae83b700df))) (q (q (w 0xc9450882171385 0x15042a881170206 0x198c4d387f71006 0x20bc47b891b09c2) (w 0x24c4022890280f3 0x1e5c0f9407d9086 0x269c3fb80f101ee 0x1e403e866305a6)) (q (w 0xa8203cc35d052e 0x564016807900e6 0xd7403a85230106 0xf44014803d00c6) (w 0xa5c003845f00ba 0x24c008800e8053 0xf442fb82d102e2 0x3e003844b00ba))))))))) (q (q (q (q (q (q (q (w 0x46479824700c1 0x21ec4868b230cc9 0x3c008835d00be 0xab420b400f8896) (w 0xe6c1cf83dd0256 0x50c22c80f104f2 0x2754508837d01ee 0xd7433287f71006)) (q (w 0x3c1d780530022 0x1c02e83d10052 0x4644088dc801f 0xf4430f835d0029) (w 0xedc037801100ba 0xd74033801106ba 0x5600780070022 0x26bc0f080930099))) (q (q (w 0xd6c32581670422 0x10cc036403d82a2 0x25408f80770092 0x11544fc87e10042) (w 0x52c14b84fd0a32 0x8635a876502a2 0xc5430a850f096d 0x18b401e802111d2)) (q (w 0x36e417684810fa6 0x237c2a885411d02 0x26f43fb89d5104e 0x1dcc3fc89e31006) (w 0x187c3ff87711002 0x238c331830911b6 0x8646e802b11e6 0x84c2298bd30279)))) (q (q (q (w 0xbb43bb87650db2 0x15046dc8427005e 0x2e047a589bf0aa2 0x26f450889e31d02) (w 0x1fdc40187f913aa 0x143a017c66306ba 0x1f4c30a84b70c5a 0x36e4164848107ce)) (q (w 0x3ec0b780d6807b 0x1741e8810502a2 0x20e449480268093 0x265a026c33b0c22) (w 0x1dc440582150332 0x200c3ff89d5137a 0x1343328b690fee 0x23c19d861106ba))) (q (q (w 0x3b0c70d808c809b 0xf9c39085fb0ee6 0x5ac400822d07ca 0x19945b48bc70592) (w 0x250c49289550676 0x84024804d10aa 0xa400780150296 0x142007c007020a)) (q (w 0x45c2c040158872 0x7c0b282f48043 0xfc1de8a630ae6 0x12a014c007058e) (w 0x348c3ff88db0ee2 0x12601486110cc2 0x2c0b781190fc1 0x9ec25a88db0282))))) (q (q (q (q (w 0x12446e802b0022 0x1c46f882711e6 0xb1c2b9400b801e 0x229c40f848a8023) (w 0xa4015c15f16b2 0xba014c00b001e 0xb8445288a7103e 0x3be4073402f88be)) (q (w 0xcaa024c7f91376 0x269c49880f717fe 0x1fdc3cb87f90012 0x9ec291835d0cc2) (w 0x3b407d82230092 0x13c33087f713aa 0xbc33087f713aa 0x8b42fd80f4805f))) (q (q (w 0x22ec1a08bc702d6 0xbc42a8943124a 0x15442a0803c805f 0x229445388ab1d02) (w 0x1c847618468807b 0xf9c21284231252 0x39cc0048b371d02 0x13c01e81870006)) (q (w 0x26f44f187730ee2 0x1fe440087ff13aa 0x2633087f71006 0x127c3e785e90155) (w 0x1dcc3b88bb90c86 0xf9c08187211d86 0x20043ff823107ca 0x269c0108a8b02d6)))) (q (q (q (w 0xd043308bc70592 0x255445d835d0006 0x2442a8943124a 0xa41dc802b005e) (w 0x26003800f0016 0x2e004855511e5 0x260058c1b0011 0xefc66f80cd0791)) (q (w 0xdc414580468017 0x3e07e807f01f6 0x1244010c125010d 0x12b400987fb001e) (w 0x41407d807f0186 0xca402e83d101fa 0x3ec03f80c3095a 0x155406280fd020a))) (q (q (w 0x30c01d80070012 0x2407d810500fe 0x10ac3fd8a46801f 0x524061812d02b6) (w 0x44404e80ed01f6 0x7040f581368027 0x3ec00983710142 0x228a014c0ed058e)) (q (w 0x164c020802b800a 0x4b401486111a46 0x4740a6402f858e 0x843d9403b86e6) (w 0x112c16380050076 0x38c25388ae8043 0x7c06780010382 0x841b88005058e)))))) (q (q (q (q (q (w 0x616380fb0896 0x416d804b0055 0x1fe43ff89e30ee2 0x6163802f0cce) (w 0x4c00c8127069d 0x15540004005825a 0x337c054800a8003 0x2e1df814909b6)) (q (w 0x164a009c0a90791 0x4c66f838b0172 0xefc0058247019a 0x1c004800f0002) (w 0x2e447d40018aaa 0x295406683911a46 0x155430883a50242 0x2e104802500b6))) (q (q (w 0x164c21084b50fc5 0x4e13d816e801f 0xd3c0098493001d 0x3e090803b029a) (w 0x1dc447b88f906c1 0xda009c9bd13c6 0x4c3ff401986de 0x198469188030ff2)) (q (w 0x2c00786110296 0x6400480070002 0x24000800b001e 0xbdc0d44001800e) (w 0x196c35b811b085e 0x2e0a4836f173e 0x3e2000c5550001 0xb41db845f0752)))) (q (q (q (w 0x52414b8105018a 0x24f421c8056801f 0x16e427e846308de 0x2554262852d00d6) (w 0xb1c014801f0022 0x1ab44a1885506f2 0x20043b988030e2a 0x1fdc4ea88e10506)) (q (w 0x2434034887b0cc6 0x2400788bb0896 0x3482009c001000e 0x24f400a80c90b1a) (w 0x2cb403580650396 0x4240ba8d0b12aa 0xa0c4708013000a 0x275435687150ee6))) (q (q (w 0xd943fb88031002 0x112c43d890d0cc6 0x250c42a840100d2 0x1c004800f1176) (w 0x2c48640058002 0x198c40189bd0f46 0x1449283b70682 0x2407d800f1176)) (q (w 0x26f434b40058002 0xea405288030276 0x24941db86650676 0x32dc10f400b818a) (w 0x3ec07680390066 0x3e33187f70f2e 0x106c226840505f1 0x2dc26781710b72))))) (q (q (q (q (w 0x112c48682830b1a 0x1ac23182a704f2 0x3ec163800f12aa 0x1fdc4ea83371286) (w 0x200c38a8c530d5a 0x4e00588bb0cc6 0x42400b800f12a9 0x200c38a8c530026)) (q (w 0x2c45d89430cc6 0x3347a08058801f 0x3c43d83a514aa 0xe4c2f0862c801f) (w 0x26da009c52f1e8e 0x11dc153860108ca 0x1b0c2a18a49072e 0x6344e584350202))) (q (q (w 0x1f640458013006a 0x11b435a87170f12 0x3a040e786a30782 0x6474d8c211bd2) (w 0x24341b7865b09be 0x1c543b88999053a 0x20043ff89bd0e4e 0x198c3fb88030ff2)) (q (w 0x3c49283b70006 0x1400588bb066e 0x2400088551286 0x1c2000c00701f6) (w 0x14ea002c3a50242 0x13ac3a183c702e6 0x86465389750e56 0xf7414a890b0cf2)))) (q (q (q (w 0x41ae80070672 0x5c426b89648013 0x7c00380010672 0x2400382c70017) (w 0x1554000836910f2 0x1c29180108013 0x2b4091400f8012 0x4141d78a2f01a2)) (q (w 0x5c406a80db0002 0x1c104801f0672 0x82403d803e8023 0xcdc2098bd88027) (w 0x4445c80130c22 0xff40b884c5019e 0x11fc19c801f0c4a 0x1c004820906d2))) (q (q (w 0x2a007c001001e 0x1c104800b800e 0x26442aa800f0012 0xd4c14c40098002) (w 0xb5c21681570122 0x13ac28980ef0b82 0x242c0a2821912ea 0xf7414a82d102e2)) (q (w 0x11fc19c80d907fa 0x264407d848f0ff6 0x4003800910f2 0x21d40b8819a801f) (w 0x3c003800b0416 0x2c2aa80048017 0x1600089910012 0x2600c83a11215))))))) (q (q (q (q (w 0x8c308833b004d 0x21441b480451216 0x21e413d8991127e 0x400289230006) (w 0x2443c4007800e 0x10c19d89910c22 0x144918003000e 0x44c885550002)) (q (w 0x10cc11680548003 0xa242b48a5306fe 0x215443d8977021e 0x1794411835d0a92) (w 0x238407940038002 0x1dac3ba89d50d5a 0x22ec08780890036 0x21544a1887b12aa))) (q (q (w 0x113427e88230a92 0x1514083844b04fe 0x38433580030a56 0x2001c001001a) (w 0x151409840058252 0x340028003000f 0x4741c540038002 0x1a54000400586e6)) (q (w 0x72004c0030062 0x3e4002807f0172 0x38407d83a7019a 0xc00480310002) (w 0xc09780010252 0x1c2a580038002 0x4bc00640058002 0xc002854b0002)))) (w 0x786 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h46 h52 h56 h58 h59 h63 h64 h94 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R (R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1606,(R u56 Z2757 56)⟩,⟨⟨Z186,Z3961,Z186,Z186⟩,(R u27 Z922 27),(R u37 Z1873 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u42 Z447 42),Z4055,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u7 Z1137 7),(R (R Z2191 u44 44) u59 59),Z3488⟩,⟨⟨Z631,(R Z4151 u126 126),Z631,Z631⟩,(R (R Z1313 u30 30) u58 58),(R u57 Z2499 57),Z3670⟩⟩,⟨⟨⟨Z35,Z3900,Z35,Z35⟩,(R u65 Z843 65),Z1659,(R (R (R Z2800 u117 117) u120 120) u126 126)⟩,⟨⟨(R u7 Z315 7),Z3981,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z991 u28 28),(R u37 Z1912 37),Z3328⟩,⟨⟨Z478,Z4074,Z478,Z478⟩,(R u71 Z1174 71),Z2266,Z3528⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2573,Z3742⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,Z1750,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4001,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1025,(R u101 (R u71 Z1997 71) 101),Z3384⟩,⟨⟨Z523,Z4098,Z523,Z523⟩,(R u56 Z1200 56),(R u46 (R u42 Z2335 42) 46),Z3579⟩,⟨(R u71 Z739 71),Z1447,Z2626,Z3782⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z901,Z1822,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4021,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1100 u30 30),(R u57 (R u42 Z2067 42) 57),Z3433⟩,⟨⟨Z585,Z4122,Z585,Z585⟩,(R u57 Z1244 57),(R Z2406 u63 63),Z3635⟩,⟨Z775,Z1555,(R Z2694 u120 120),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R u1 Z17 1),(R u1 Z17 1)⟩,Z803,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2764 56)⟩,⟨⟨Z264,Z3966,Z264,Z264⟩,Z940,(R u37 Z1880 37),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u42 Z453 42),Z4060,(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1145 7),(R Z2196 u59 59),Z3505⟩,⟨⟨(R Z651 u69 69),(R Z4156 u126 126),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1336 u94 94) u122 122),(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z856 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z320 71),Z3986,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z996 u28 28) u52 52),(R u101 Z1934 101),Z3335⟩,⟨⟨(R Z490 u106 106),Z4079,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1183,(R Z2270 u106 106),Z3545⟩,⟨(R u7 Z707 7),Z1434,Z2590,Z3753⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z882,(R Z1762 u106 106),(R u57 Z2924 57)⟩,⟨⟨Z360,Z4005,Z360,Z360⟩,Z1041,(R u56 Z2025 56),Z3390⟩,⟨⟨(R Z545 u91 91),(R Z4102 u63 63),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1209,(R u46 (R u42 Z2341 42) 46),Z3596⟩,⟨(R Z754 u111 111),(R Z1471 u30 30),(R Z2645 u123 123),Z3789⟩⟩,⟨⟨⟨Z160,Z3946,Z160,Z160⟩,Z905,(R Z1841 u52 52),Z3098⟩,⟨⟨(R u65 Z415 65),Z4026,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1106,(R u57 Z2080 57),Z3439⟩,⟨⟨Z594,(R Z4129 u126 126),Z594,Z594⟩,(R u57 (R u27 Z1251 27) 57),(R u46 Z2439 46),Z3651⟩,⟨Z780,(R u27 Z1564 27),(R u37 Z2703 37),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,Z1638,(R u56 Z2768 56)⟩,⟨⟨Z285,Z3972,Z285,Z285⟩,(R Z964 u91 91),(R u101 Z1898 101),Z3319⟩,⟨⟨Z457,Z4065,Z457,Z457⟩,(R u71 Z1158 71),(R (R Z2221 u111 111) u123 123),Z3512⟩,⟨⟨(R u46 Z667 46),(R Z4165 u126 126),(R u46 Z667 46),(R u46 Z667 46)⟩,(R (R Z1340 u94 94) u122 122),Z2547,Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3910,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,(R u101 (R u65 Z1704 65) 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z330 71),Z3991,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1014,(R u101 Z1941 101),Z3351⟩,⟨⟨(R u27 Z499 27),Z4087,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u56 Z1191 56),(R u46 (R u37 Z2278 37) 46),Z3568⟩,⟨(R u7 Z716 7),Z1438,Z2594,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z887,Z1787,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z365 71),Z4011,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1051,(R u56 Z2031 56),Z3405⟩,⟨⟨Z551,Z4108,Z551,Z551⟩,Z1220,(R u46 (R u42 Z2346 42) 46),Z3614⟩,⟨Z764,Z1487,Z2677,Z3811⟩⟩,⟨⟨⟨Z164,Z3950,Z164,Z164⟩,Z909,Z1855,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4031,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1123 u94 94),(R Z2112 u106 106),Z3449⟩,⟨⟨Z598,Z4141,Z598,Z598⟩,(R u121 Z1270 121),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3656⟩,⟨Z788,Z1582,(R u37 Z2712 37),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3896,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z823 1),(R (R Z1655 u94 94) u128 128),Z2772⟩,⟨⟨(R u7 Z304 7),Z3977,(R u7 Z304 7),(R u7 Z304 7)⟩,Z971,(R u46 (R u37 Z1907 37) 46),Z3323⟩,⟨⟨Z467,Z4069,Z467,Z467⟩,(R u71 Z1167 71),Z2256,Z3521⟩,⟨Z689,(R (R u27 Z1362 27) u28 28),(R (R Z2563 u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z873,(R u42 Z1727 42),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z335 7),Z3996,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1020,(R u37 (R u7 Z1971 7) 37),Z3372⟩,⟨⟨(R u27 Z509 27),Z4091,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1196,(R u101 Z2320 101),Z3574⟩,⟨(R u7 Z723 7),(R Z1442 u91 91),(R (R Z2615 u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3937 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z894,Z1813,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z369 71),(R Z4016 u63 63),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1076,Z2055,Z3425⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4116,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R Z1233 u120 120),(R u46 Z2353 46),Z3618⟩,⟨Z770,(R (R Z1498 u94 94) u125 125),Z2687,Z3825⟩⟩,⟨⟨⟨Z182,Z3957,Z182,Z182⟩,Z917,Z1867,(R u57 Z3112 57)⟩,⟨⟨Z441,Z4051,Z441,Z441⟩,(R Z1128 u94 94),(R u46 (R u42 Z2135 42) 46),Z3472⟩,⟨⟨(R Z621 u5 5),(R Z4146 u63 63),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1288,Z2488,Z3663⟩,⟨Z795,Z1594,Z2722,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,Z800,Z1614,Z2758⟩,⟨⟨Z187,Z3962,Z187,Z187⟩,Z924,(R u37 Z1875 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u42 Z450 42),Z4057,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),Z3489⟩,⟨⟨Z632,(R Z4152 u63 63),Z632,Z632⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2503 57),Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3901,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2803 u117 117) u120 120) u126 126)⟩,⟨⟨(R u7 Z316 7),Z3983,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z992 u28 28) u52 52),(R u46 (R u37 Z1913 37) 46),Z3330⟩,⟨⟨Z480,Z4076,Z480,Z480⟩,(R u71 Z1175 71),Z2267,Z3530⟩,⟨(R (R Z703 u94 94) u110 110),Z1431,Z2579,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z879,Z1754,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4002,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1028,(R u101 (R u71 Z2000 71) 101),Z3385⟩,⟨⟨Z526,(R Z4099 u126 126),Z526,Z526⟩,(R u56 Z1201 56),(R u46 (R u42 Z2336 42) 46),Z3589⟩,⟨(R u71 Z742 71),(R Z1468 u30 30),(R Z2641 u123 123),Z3783⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z902,Z1825,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1102 u30 30),(R u57 (R u42 Z2070 42) 57),Z3434⟩,⟨⟨Z586,Z4126,Z586,Z586⟩,(R u57 Z1245 57),(R Z2408 u63 63),Z3644⟩,⟨Z776,Z1556,(R Z2696 u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z804,(R (R Z1631 u28 28) u64 64),(R u56 Z2765 56)⟩,⟨⟨Z267,Z3967,Z267,Z267⟩,Z947,(R u37 Z1885 37),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,(R u7 Z1146 7),(R (R Z2217 u111 111) u123 123),Z3508⟩,⟨⟨Z652,(R Z4157 u63 63),Z652,Z652⟩,(R (R Z1337 u94 94) u122 122),(R u121 Z2529 121),Z3707⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3907,(R u1 Z41 1),(R u1 Z41 1)⟩,Z859,(R u101 (R u65 Z1692 65) 101),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z321 71),Z3987,(R u71 Z321 71),(R u71 Z321 71)⟩,Z998,(R u101 Z1935 101),Z3337⟩,⟨⟨Z493,Z4080,Z493,Z493⟩,Z1184,(R Z2271 u106 106),Z3563⟩,⟨(R u7 Z710 7),Z1435,(R Z2591 u122 122),Z3754⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z883,(R Z1763 u106 106),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),Z4006,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1046 u5 5),(R u56 Z2028 56),Z3397⟩,⟨⟨Z546,Z4103,Z546,Z546⟩,Z1210,(R u46 (R u42 Z2342 42) 46),Z3608⟩,⟨Z758,(R Z1472 u30 30),(R Z2646 u123 123),Z3792⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,Z906,(R (R Z1842 u44 44) u52 52),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z418 65),Z4027,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1112,(R u121 Z2102 121),Z3443⟩,⟨⟨Z595,(R Z4130 u63 63),Z595,Z595⟩,(R u57 Z1253 57),Z2444,Z3652⟩,⟨Z782,(R u27 Z1565 27),(R u37 Z2706 37),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),Z1649,(R u56 Z2769 56)⟩,⟨⟨Z287,Z3973,Z287,Z287⟩,(R Z968 u91 91),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3320⟩,⟨⟨(R u42 Z458 42),Z4066,(R u42 Z458 42),(R u42 Z458 42)⟩,(R u71 Z1161 71),(R (R Z2222 u111 111) u123 123),Z3514⟩,⟨⟨Z679,(R Z4166 u63 63),Z679,Z679⟩,(R u27 Z1352 27),Z2551,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,Z1712,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z331 71),Z3992,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1017,(R Z1957 u110 110),Z3352⟩,⟨⟨Z500,Z4088,Z500,Z500⟩,Z1193,(R u46 (R u37 Z2285 37) 46),Z3569⟩,⟨(R u7 Z719 7),Z1439,Z2607,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z889,Z1788,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z366 71),Z4012,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,Z2033,Z3408⟩,⟨⟨Z557,Z4111,Z557,Z557⟩,Z1222,(R u46 (R u42 Z2347 42) 46),Z3615⟩,⟨Z765,(R (R Z1495 u94 94) u125 125),Z2681,Z3820⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,Z910,Z1858,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4032 u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1124 u94 94),(R u46 (R u42 Z2122 42) 46),Z3469⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,(R u121 Z1271 121),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3658⟩,⟨Z790,Z1583,(R u37 Z2714 37),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3897,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z830 1),(R (R Z1656 u94 94) u128 128),Z2773⟩,⟨⟨(R u7 Z305 7),(R Z3978 u126 126),(R u7 Z305 7),(R u7 Z305 7)⟩,Z973,(R u37 Z1908 37),Z3324⟩,⟨⟨Z469,Z4071,Z469,Z469⟩,(R u71 Z1169 71),Z2257,Z3522⟩,⟨(R Z699 u94 94),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R u42 Z1729 42),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z336 7),(R Z3997 u126 126),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1021,(R u37 (R u7 Z1973 7) 37),Z3373⟩,⟨⟨(R u27 Z512 27),Z4092,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u56 Z1197 56),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3575⟩,⟨(R u7 Z725 7),(R Z1443 u91 91),(R (R Z2616 u52 52) u59 59),Z3776⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3938 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z895,Z1814,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4018,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1080,(R Z2060 u120 120),Z3427⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4118,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1235,Z2383,Z3619⟩,⟨Z771,(R Z1499 u125 125),Z2688,Z3826⟩⟩,⟨⟨⟨Z183,(R Z3958 u126 126),Z183,Z183⟩,Z918,Z1868,(R u57 Z3123 57)⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,Z1129,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3475⟩,⟨⟨(R Z623 u5 5),Z4147,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2490 57),Z3665⟩,⟨Z796,Z1595,Z2753,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,Z801,(R (R Z1627 u28 28) u30 30),Z2760⟩,⟨⟨Z190,Z3964,Z190,Z190⟩,(R u27 Z926 27),(R u37 Z1876 37),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z451,Z4058,Z451,Z451⟩,(R u7 Z1141 7),(R (R Z2194 u44 44) u59 59),Z3491⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,Z1316,Z2511,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3984,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z994 u28 28) u52 52),(R u46 (R u37 Z1914 37) 46),Z3331⟩,⟨⟨Z483,(R Z4077 u126 126),Z483,Z483⟩,Z1177,Z2268,Z3531⟩,⟨(R (R Z704 u94 94) u110 110),Z1432,(R Z2588 u122 122),Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z880,Z1757,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z342 7),Z4003,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1032,Z2011,Z3386⟩,⟨⟨(R Z540 u91 91),(R Z4100 u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u56 Z1202 56),(R u46 Z2339 46),Z3591⟩,⟨(R u71 Z745 71),(R Z1469 u30 30),(R Z2642 u123 123),Z3784⟩⟩,⟨⟨⟨Z158,Z3944,Z158,Z158⟩,Z903,Z1831,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z398 1),Z4023,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1103,(R u57 (R u42 Z2074 42) 57),Z3436⟩,⟨⟨Z588,Z4127,Z588,Z588⟩,(R u57 (R u27 Z1248 27) 57),Z2435,Z3645⟩,⟨Z777,(R u27 Z1558 27),(R Z2698 u120 120),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2766 56)⟩,⟨⟨(R Z269 u5 5),Z3968,(R Z269 u5 5),(R Z269 u5 5)⟩,Z950,(R u37 (R Z1888 u5 5) 37),Z3317⟩,⟨⟨(R u42 Z455 42),(R Z4063 u126 126),(R u42 Z455 42),(R u42 Z455 42)⟩,(R u7 Z1148 7),(R (R Z2219 u111 111) u123 123),Z3509⟩,⟨⟨(R u46 Z656 46),(R Z4160 u126 126),(R u46 Z656 46),(R u46 Z656 46)⟩,(R Z1338 u122 122),(R Z2537 u117 117),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3908,(R u1 Z42 1),(R u1 Z42 1)⟩,Z864,(R u101 (R u65 Z1698 65) 101),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z327 71),Z3988,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1002,(R u101 Z1937 101),Z3339⟩,⟨⟨(R u27 Z496 27),Z4082,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1187,(R Z2273 u106 106),Z3564⟩,⟨(R u7 Z713 7),Z1436,(R Z2592 u122 122),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z884,Z1765,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),Z4009,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1049 u5 5),Z2029,Z3401⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,Z1213,(R u46 Z2343 46),Z3610⟩,⟨Z759,Z1473,Z2675,Z3805⟩⟩,⟨⟨⟨Z162,Z3948,Z162,Z162⟩,Z907,(R (R Z1843 u44 44) u52 52),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4028,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1114,(R u121 Z2106 121),Z3445⟩,⟨⟨Z596,(R Z4131 u63 63),Z596,Z596⟩,(R u57 Z1254 57),(R u46 Z2450 46),Z3653⟩,⟨Z785,(R Z1577 u63 63),(R u37 Z2708 37),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z817 1),(R Z1653 u94 94),Z2770⟩,⟨⟨Z290,Z3974,Z290,Z290⟩,(R Z969 u91 91),Z1905,Z3321⟩,⟨⟨(R u42 Z459 42),Z4067,(R u42 Z459 42),(R u42 Z459 42)⟩,(R u71 Z1163 71),Z2254,Z3515⟩,⟨⟨Z680,(R (R Z4167 u63 63) u126 126),Z680,Z680⟩,(R u27 Z1355 27),Z2560,Z3715⟩⟩,⟨⟨⟨Z61,Z3913,Z61,Z61⟩,Z869,(R u42 Z1723 42),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3993,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1018,Z1958,Z3353⟩,⟨⟨(R u27 Z503 27),Z4089,(R u27 Z503 27),(R u27 Z503 27)⟩,Z1194,(R u37 Z2290 37),Z3570⟩,⟨(R u7 Z720 7),Z1440,Z2610,Z3769⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3935 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z891,Z1791,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z367 71),Z4014,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1072 u69 69) u117 117),Z2048,Z3410⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4112 u126 126),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1225,(R u46 (R u42 Z2348 42) 46),Z3616⟩,⟨Z768,(R (R Z1496 u94 94) u125 125),Z2682,Z3823⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,Z913,Z1861,(R u57 Z3110 57)⟩,⟨⟨Z436,(R Z4033 u63 63),Z436,Z436⟩,(R Z1126 u94 94),(R u46 (R u42 Z2124 42) 46),Z3470⟩,⟨⟨Z605,Z4144,Z605,Z605⟩,(R u121 Z1279 121),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3660⟩,⟨Z791,Z1588,(R u37 Z2716 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3898,(R u65 Z33 65),(R u65 Z33 65)⟩,Z833,(R Z1657 u128 128),Z2778⟩,⟨⟨(R u7 Z306 7),(R Z3979 u63 63),(R u7 Z306 7),(R u7 Z306 7)⟩,Z976,(R u46 (R u37 Z1910 37) 46),Z3325⟩,⟨⟨Z472,Z4072,Z472,Z472⟩,(R u71 Z1171 71),Z2258,Z3524⟩,⟨(R Z700 u110 110),(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z2566 u58 58),Z3722⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,(R u42 Z1732 42),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 Z338 7),(R Z3998 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1022,(R u37 (R u7 Z1974 7) 37),Z3380⟩,⟨⟨Z515,Z4094,Z515,Z515⟩,(R u56 Z1198 56),(R u46 (R u42 Z2330 42) 46),Z3577⟩,⟨(R u71 Z733 71),(R Z1444 u91 91),(R (R Z2618 u52 52) u59 59),Z3778⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z897,Z1817,Z3052⟩,⟨⟨Z386,Z4019,Z386,Z386⟩,(R Z1097 u30 30),(R Z2061 u120 120),Z3430⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,(R u57 (R u27 Z1239 27) 57),Z2389,Z3620⟩,⟨Z772,Z1553,Z2689,Z3827⟩⟩,⟨⟨⟨Z184,(R Z3959 u63 63),Z184,Z184⟩,(R u27 Z919 27),Z1869,(R u57 Z3124 57)⟩,⟨⟨(R u42 Z444 42),Z4053,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1132 7),Z2170,Z3477⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2493 57),Z3666⟩,⟨Z797,(R Z1600 u91 91),(R u56 Z2754 56),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2762⟩,⟨⟨Z247,Z3965,Z247,Z247⟩,(R u27 Z935 27),(R u37 Z1879 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z452,Z4059,Z452,Z452⟩,(R u7 Z1143 7),(R (R Z2195 u44 44) u59 59),Z3495⟩,⟨⟨(R Z647 u69 69),Z4155,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1328,(R u121 Z2516 121),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z319 71),Z3985,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z995 u28 28) u52 52),(R u101 Z1932 101),Z3333⟩,⟨⟨(R Z488 u106 106),(R Z4078 u63 63),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1182,Z2269,Z3534⟩,⟨Z705,Z1433,(R Z2589 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z881,(R Z1760 u106 106),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),Z4004,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1034,(R u56 Z2023 56),Z3388⟩,⟨⟨(R Z543 u91 91),(R Z4101 u63 63),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1203,(R u46 (R u42 Z2340 42) 46),Z3593⟩,⟨(R u71 Z748 71),(R Z1470 u30 30),(R Z2644 u123 123),Z3786⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,Z904,(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z410,Z4024,Z410,Z410⟩,Z1105,(R u57 Z2076 57),Z3437⟩,⟨⟨Z593,(R Z4128 u126 126),Z593,Z593⟩,(R u57 (R u27 Z1250 27) 57),(R u46 Z2437 46),Z3647⟩,⟨Z778,(R u27 Z1559 27),(R Z2699 u120 120),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,Z1637,(R u56 Z2767 56)⟩,⟨⟨Z284,Z3969,Z284,Z284⟩,Z956,(R u101 Z1891 101),Z3318⟩,⟨⟨(R u42 Z456 42),(R Z4064 u63 63),(R u42 Z456 42),(R u42 Z456 42)⟩,(R u7 Z1149 7),(R Z2220 u123 123),Z3510⟩,⟨⟨(R u46 Z665 46),(R Z4161 u63 63),(R u46 Z665 46),(R u46 Z665 46)⟩,(R (R Z1339 u94 94) u122 122),Z2541,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,(R u101 (R u65 Z1703 65) 101),Z2850⟩,⟨⟨(R u71 Z328 71),Z3989,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1004,(R u101 Z1938 101),Z3341⟩,⟨⟨Z497,Z4083,Z497,Z497⟩,(R u56 Z1189 56),Z2276,Z3566⟩,⟨(R u7 Z714 7),Z1437,(R Z2593 u122 122),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z885,Z1773,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z364 71),Z4010,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1050,(R u56 Z2030 56),Z3403⟩,⟨⟨Z548,Z4107,Z548,Z548⟩,Z1219,(R u46 Z2345 46),Z3613⟩,⟨Z761,Z1485,Z2676,Z3810⟩⟩,⟨⟨⟨Z163,Z3949,Z163,Z163⟩,Z908,(R (R Z1844 u44 44) u52 52),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4029,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1115,(R u121 Z2109 121),Z3446⟩,⟨⟨Z597,Z4140,Z597,Z597⟩,(R u121 Z1268 121),(R (R Z2460 u44 44) u64 64),Z3654⟩,⟨Z787,Z1581,(R u37 Z2710 37),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z821 1),(R (R Z1654 u94 94) u128 128),Z2771⟩,⟨⟨Z293,Z3975,Z293,Z293⟩,Z970,(R u37 Z1906 37),Z3322⟩,⟨⟨(R u42 Z460 42),Z4068,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u71 Z1165 71),Z2255,Z3519⟩,⟨Z683,(R u27 Z1358 27),(R (R Z2562 u52 52) u58 58),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3914,(R u65 Z63 65),(R u65 Z63 65)⟩,Z871,(R u42 Z1726 42),(R u56 Z2862 56)⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,Z1019,(R u37 (R u7 Z1962 7) 37),Z3359⟩,⟨⟨(R u27 Z505 27),Z4090,(R u27 Z505 27),(R u27 Z505 27)⟩,(R u56 Z1195 56),(R u37 Z2291 37),Z3572⟩,⟨(R u7 Z722 7),(R Z1441 u91 91),Z2613,Z3774⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3936 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,Z1799,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z368 71),(R Z4015 u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1075 u69 69) u117 117),Z2052,Z3424⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4113 u63 63),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R Z1231 u120 120),(R u46 Z2349 46),Z3617⟩,⟨Z769,(R (R Z1497 u94 94) u125 125),Z2683,Z3824⟩⟩,⟨⟨⟨Z181,Z3954,Z181,Z181⟩,Z914,Z1866,(R u57 Z3111 57)⟩,⟨⟨Z440,Z4050,Z440,Z440⟩,(R Z1127 u94 94),(R u42 Z2126 42),Z3471⟩,⟨⟨Z618,(R Z4145 u126 126),Z618,Z618⟩,(R u121 Z1280 121),(R (R Z2487 u110 110) u128 128),Z3661⟩,⟨Z794,Z1589,(R u37 Z2719 37),Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z840 65),(R (R Z1658 u94 94) u128 128),Z2798⟩,⟨⟨(R u7 Z314 7),Z3980,(R u7 Z314 7),(R u7 Z314 7)⟩,Z982,(R u37 Z1911 37),Z3327⟩,⟨⟨Z477,Z4073,Z477,Z477⟩,(R u71 Z1172 71),Z2259,Z3525⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z877,Z1735,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 Z339 7),Z3999,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z3382⟩,⟨⟨Z520,Z4097,Z520,Z520⟩,Z1199,(R u46 Z2332 46),Z3578⟩,⟨(R u71 Z736 71),(R Z1445 u91 91),(R (R Z2619 u52 52) u59 59),Z3780⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z899,Z1818,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z387,Z4020,Z387,Z387⟩,(R Z1098 u30 30),Z2064,Z3432⟩,⟨⟨Z581,Z4120,Z581,Z581⟩,(R u57 Z1242 57),Z2404,Z3632⟩,⟨Z774,(R u27 Z1554 27),Z2693,Z3828⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,Z921,Z1870,(R u46 Z3166 46)⟩,⟨⟨Z446,Z4054,Z446,Z446⟩,(R u7 Z1135 7),Z2188,Z3479⟩,⟨⟨Z629,Z4150,Z629,Z629⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2497 57),Z3668⟩,⟨Z798,(R Z1604 u91 91),(R u56 Z2755 56),Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
