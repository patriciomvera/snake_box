import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2289522 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13892943916) (lf 286725) (lf 286725)) (lf 32438747488291) (lf 7315497029) (lf 132507192090855)) (node (node (lf 139271) (lf 139651399532616) (lf 139271) (lf 139271)) (lf 8781505959783715651750) (lf 15101272265) (lf 8389607516)) (node (lf 50031738740763) (lf 105015911211163) (lf 1144037465621479630) (lf 3211553)) (node (lf 2885984291) (lf 7121298999747529801888) (lf 7584161833) (lf 1597447))) (node (node (node (lf 4630683653) (lf 15436513382) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 778319) (lf 62129722695729)) (node (node (lf 5435957261) (lf 138552693194836) (lf 5435957261) (lf 5435957261)) (lf 62125695639569) (lf 53332555817045) (lf 4686022498755334094910)) (node (lf 414348759850450956) (lf 106115557138605) (lf 9445746397716005191888) (lf 3309873)) (node (lf 2751766533) (lf 4899512325) (lf 7181459499) (lf 1597464))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (lf 103915460059277) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (lf 14027202705) (lf 132503030833297) (lf 105180088500219139439820828) (lf 141303419248833)) (node (lf 4228112411) (lf 69823216705583) (lf 57181181870116) (lf 3244363)) (node (lf 56628003282983) (lf 44535120453701) (lf 68727060930637) (lf 13087506460))) (node (node (node (lf 109962438246537) (lf 15033172035) (lf 109962438246537) (lf 109962438246537)) (lf 4228243499) (lf 51132995624981) (lf 1040503)) (node (lf 99516339626117) (lf 1564857) (lf 9298167940976811344076) (lf 3211529)) (node (lf 53330676293661) (lf 1581121) (lf 860263) (lf 3211631)) (node (lf 57727649128457) (lf 876623) (lf 1080994218401956012) (lf 109962437656616)))) (node (node (node (node (lf 9518817198302440767492) (lf 131952938975276) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218878664867) (lf 15906513101) (lf 132507192058031)) (node (node (lf 253959) (lf 15034081376) (lf 253959) (lf 253959)) (lf 62125695688749) (lf 6376104027) (lf 16980484317)) (node (lf 120409073885339) (lf 103366643761306) (lf 53332555735073) (lf 3227941)) (node (lf 6644129827) (lf 9445602264933327044768) (lf 132506789404841) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (lf 59926672416781) (lf 1827023) (lf 508967238280806448)) (node (node (lf 3288604689) (lf 138553498501216) (lf 3288604689) (lf 3288604689)) (lf 91882494649641645491191824) (lf 51133398294557) (lf 140754602934462)) (node (lf 121506572230805) (lf 139101174472877) (lf 9445746397715736690848) (lf 3211583)) (node (lf 99517145063587) (lf 117111747322053) (lf 16040943787) (lf 14227767320))) (node (node (node (lf 40133852274697) (lf 116561118134336) (lf 40133852274697) (lf 40133852274697)) (lf 130304812884133) (lf 123709085556881) (lf 974899)) (node (lf 5570207763) (lf 132504104607889) (lf 123709890978005) (lf 1157564758318907584)) (node (lf 1318945) (lf 11732696719070832476190) (lf 61029808136231) (lf 3178833)) (node (lf 127004935774371) (lf 468414498119122952) (lf 8389500973) (lf 116558702215196))) (node (node (node (lf 9887797112474236461060) (lf 16107044931) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449600047) (lf 50583239802900) (lf 8389615723)) (node (lf 116558702747780) (lf 12953526453) (lf 9298167940976408625308) (lf 3326221)) (node (lf 53330676293649) (lf 35738289045536) (lf 62129454243913) (lf 3342703)) (node (lf 468400752277356552) (lf 1794253) (lf 69826572574827) (lf 123156577386536)))) (node (node (node (node (lf 13020446852) (lf 12886376512) (lf 13020446852) (lf 13020446852)) (lf 129204227498147) (lf 13758931085) (lf 9372026984762366017742)) (node (node (lf 647215) (lf 16107823216) (lf 647215) (lf 647215)) (lf 35737416605737) (lf 6376087635) (lf 69827243663455)) (node (lf 1286173) (lf 106115557187741) (lf 53332622835744) (lf 3309863)) (node (lf 11476983971) (lf 581699) (lf 128108541313192) (lf 17046683655))) (node (node (node (lf 13221601413) (lf 13893058618) (lf 13221601413) (lf 13221601413)) (lf 486415151055323148) (lf 62128917192781) (lf 132507192107185)) (node (node (lf 9731940489) (lf 139653412798566) (lf 9731940489) (lf 9731940489)) (lf 106114751783081) (lf 53332555767837) (lf 141304359002337)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 811043) (lf 3178821)) (node (lf 99517145063557) (lf 918844288368394372) (lf 68727060930667) (lf 16912449560))) (node (node (node (lf 79791760533807327459983364) (lf 138551351017536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488486540) (lf 132505178546321) (lf 811091)) (node (lf 15944596496403) (lf 8855301943827363070096) (lf 123709890928845) (lf 3195139)) (node (lf 35736342749209) (lf 12953575599) (lf 4353927054535982366758) (lf 3342673)) (node (lf 15503515811) (lf 7969930299079227113608) (lf 139104396091627) (lf 138548935098396))) (node (node (node (lf 95117487743109) (lf 17046683715) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 14564368533) (lf 8523833435)) (node (lf 17593863929864) (lf 105565532881064) (lf 69825498701855) (lf 3260687)) (node (lf 123708011454621) (lf 106115691421857) (lf 57731273269289) (lf 196615)) (node (lf 8560118009301034123428) (lf 1794243) (lf 69826572574767) (lf 139649252048936)))) (node (node (node (node (lf 4630585349) (lf 1474639) (lf 4630585349) (lf 4630585349)) (lf 837765199746654370) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 13825851536) (lf 17047347326) (lf 13825851536) (lf 13825851536)) (lf 62126769446957) (lf 14832853147) (lf 572024230805094462)) (node (lf 144131132739452940) (lf 139100906021045) (lf 141302345490593) (lf 3309867)) (node (lf 2751766563) (lf 1630403) (lf 7315742763) (lf 1474584))) (node (node (node (lf 7231862348606289805445) (lf 131953878499386) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130304007577771) (lf 62127843385361) (lf 9445818464107210014896)) (node (lf 11879456905) (lf 97318390276241) (lf 68725718556749) (lf 141304358772929)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 6644342821) (lf 3227975)) (node (lf 810742502202318980) (lf 12027736546106338197510) (lf 68726792478765) (lf 12080873500))) (node (node (node (lf 110512261111941) (lf 1597519) (lf 110512261111941) (lf 110512261111941)) (lf 3288719403) (lf 6107603027) (lf 2072789)) (node (lf 46731190542357) (lf 12416622741) (lf 123709890863261) (lf 3293443)) (node (lf 35736342732825) (lf 17114325179) (lf 1071984270166769830) (lf 3277151)) (node (lf 26940786663461) (lf 647245) (lf 139104396091565) (lf 102265856147496))) (node (node (node (lf 95118293049477) (lf 116561655005256) (lf 95118293049477) (lf 95118293049477)) (lf 16040452267) (lf 1827015) (lf 2072701)) (node (lf 17593863929864) (lf 549473243359494170) (lf 15101321435) (lf 3277077)) (node (lf 123158188531868) (lf 106115557171377) (lf 860233) (lf 1474567)) (node (lf 1400875) (lf 5436448837) (lf 69826438291503) (lf 11543273516))))) (node (node (node (node (node (lf 548869) (lf 116559775957036) (lf 548869) (lf 548869)) (lf 10994736874783114616866) (lf 5167947789) (lf 140203907735787)) (node (node (lf 253969) (lf 14227767375) (lf 253969) (lf 253969)) (lf 1450033) (lf 123709622493385) (lf 68727664902236)) (node (lf 50031738707987) (lf 104466222637226) (lf 1843297) (lf 3244321)) (node (lf 3422855203) (lf 9445602264933595545776) (lf 62129453998121) (lf 13422362631))) (node (node (node (lf 4630814725) (lf 16107602032) (lf 4630814725) (lf 4630814725)) (lf 59926403964965) (lf 909391) (lf 62129722499121)) (node (node (lf 2214731785) (lf 139652204838996) (lf 2214731785) (lf 2214731785)) (lf 62126769446929) (lf 68725987057755) (lf 140203773386943)) (node (lf 88521223397525) (lf 106115557138589) (lf 8302034753247350751392) (lf 3326257)) (node (lf 3020201989) (lf 5704884293) (lf 4501501009324950700074) (lf 13422362648))) (node (node (node (lf 22541666164741) (lf 109964048269376) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 132505178579145) (lf 1007735)) (node (lf 7674638256168252833928) (lf 106114751733905) (lf 105181121531399715726917660) (lf 1157564759124345056)) (node (lf 6375596059) (lf 69823216705567) (lf 59380607778852) (lf 3260747)) (node (lf 10846892702916925472774) (lf 40136939708425) (lf 68727060930605) (lf 109961632350236))) (node (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 46734814781461) (lf 974951)) (node (lf 117108525670533) (lf 1515687) (lf 8265136760400524181660) (lf 3227913)) (node (lf 35736342700049) (lf 35738356162593) (lf 7047274569) (lf 3244399)) (node (lf 468400752277372964) (lf 876635) (lf 1135037413930401964) (lf 11274936360)))) (node (node (node (node (lf 1335429) (lf 138550008840236) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 14027432077) (lf 140203907735727)) (node (node (lf 385031) (lf 15435874383) (lf 385031) (lf 385031)) (lf 35737416622121) (lf 6241869907) (lf 16980484285)) (node (lf 12483526811) (lf 104466155389082) (lf 53332622934096) (lf 3309861)) (node (lf 3615787041520735256611) (lf 9445602263833815416992) (lf 128108608430249) (lf 15435874311))) (node (node (node (lf 13221568645) (lf 12482797626) (lf 13221568645) (lf 13221568645)) (lf 216197523944275980) (lf 1958095) (lf 508967238012370992)) (node (node (lf 5436088337) (lf 139653010145376) (lf 5436088337) (lf 5436088337)) (lf 97318524526761) (lf 68725718605853) (lf 1153061708313116862)) (node (lf 121506572230797) (lf 139101174472861) (lf 9445746396616225063072) (lf 3277119)) (node (lf 99517413499043) (lf 117111478853765) (lf 130857723322538) (lf 15033171992))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (lf 6936768500368374268044) (lf 132505178579089) (lf 1007715)) (node (lf 5570256915) (lf 8855301943827497320616) (lf 139103322218715) (lf 1157563658807279808)) (node (lf 18144022470681) (lf 12953575611) (lf 4353927054535982596166) (lf 3211601)) (node (lf 11745435815) (lf 468418346611163144) (lf 7315497005) (lf 123155772080156))) (node (node (node (lf 9887797121270329483268) (lf 16107724912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4058562945784431853606) (lf 46734747664404) (lf 8389615707)) (node (lf 116560313417877) (lf 12416622761) (lf 1826911) (lf 3162383)) (node (lf 87046201075363972919820304) (lf 35738289045536) (lf 62129454243881) (lf 3252619)) (node (lf 128104447402121) (lf 1925325) (lf 62129856929839) (lf 126455112319016)))) (node (node (node (node (lf 872488965) (lf 1474627) (lf 872488965) (lf 872488965)) (lf 129205167038635) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 9961593105864873607174) (lf 16912449615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26941055115281) (lf 6376087579) (lf 69827243663423)) (node (lf 18143888236565) (lf 139101174472891) (lf 53332488618016) (lf 3326247)) (node (lf 93469629776035) (lf 680003) (lf 131957033337000) (lf 10469212184))) (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (lf 486413501586505740) (lf 62127843418129) (lf 141303419347177)) (node (node (lf 10805715085) (lf 138554572243056) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 68725987057741) (lf 141304359002305)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 7181492323) (lf 3195205)) (node (lf 99517413499013) (lf 954875284410613892) (lf 62129722712109) (lf 17046683672))) (node (node (node (lf 79791760605864921497911300) (lf 139650862661696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709974640019669132) (lf 132506252353681) (lf 811059)) (node (lf 46730922074131) (lf 3959840803) (lf 139103322218709) (lf 3227907)) (node (lf 53328528793625) (lf 17114341567) (lf 130857454854342) (lf 3195229)) (node (lf 15503581351) (lf 8560226109437932765320) (lf 132507057873069) (lf 139648446742556))) (node (node (node (lf 95118293082253) (lf 17047249022) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 990910679573102740) (lf 8523833403)) (node (lf 2147688468) (lf 1531963) (lf 69825364451359) (lf 3293455)) (node (lf 123708011454609) (lf 141300197744829) (lf 925801) (lf 10469212167)) (node (lf 8560081976655523119240) (lf 1925339) (lf 69826438324327) (lf 12081004588)))) (node (node (node (node (lf 2483134469) (lf 1695924) (lf 2483134469) (lf 2483134469)) (lf 1053937981860438178) (lf 1695823) (lf 62129856946225)) (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 14967070875) (lf 572024230804963390)) (node (lf 3394345040695296950284) (lf 103916399599773) (lf 141302345474265) (lf 3326251)) (node (lf 3020202019) (lf 1613893) (lf 7449960547) (lf 12482723864))) (node (node (node (lf 73735) (lf 138550948364346) (lf 73735) (lf 73735)) (lf 103915460059301) (lf 62128917192721) (lf 8892402629997261095088)) (node (lf 14026940553) (lf 132503030833321) (lf 51132995575837) (lf 141304224686305)) (node (lf 2214846491) (lf 69823350956091) (lf 7315431461) (lf 3342663)) (node (lf 1368103) (lf 15503794375) (lf 8389533805) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 1695939) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 5704933395) (lf 2072757)) (node (lf 46730922074117) (lf 12685058197) (lf 139103322218653) (lf 3326211)) (node (lf 53328528777241) (lf 140200551866543) (lf 130857387475110) (lf 3318163)) (node (lf 22542605918217) (lf 745549) (lf 132507057627309) (lf 105564391079976))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 14899937478) (lf 68727732019293)) (node (lf 1269787) (lf 549473243359428634) (lf 140202833862875) (lf 3195163)) (node (lf 123158188531856) (lf 106115557171361) (lf 860201) (lf 12482723847)) (node (lf 32438747504683) (lf 6241787981) (lf 110620845065368920025317422) (lf 13087637548))))) (node (node (node (node (node (lf 286727) (lf 123156845821996) (lf 286727) (lf 286727)) (lf 10994736881380318609451) (lf 7315628109) (lf 132507192090799)) (node (node (lf 385041) (lf 14228774996) (lf 385041) (lf 385041)) (lf 26941189365801) (lf 123159866671304) (lf 8389492828)) (node (lf 10404224882845128286226) (lf 104466222637210) (lf 53332690051153) (lf 3326241)) (node (lf 2886000675) (lf 9445602264933595545760) (lf 7047028777) (lf 1695751))) (node (node (node (lf 2508919334607006007301) (lf 16912908412) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26941055082509) (lf 1712335) (lf 508967238281003088)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 91880723694654925561987088) (lf 53332555816989) (lf 140754603065566)) (node (lf 88521223397517) (lf 139101174472885) (lf 9445746397716005191840) (lf 3195187)) (node (lf 10773096719422698307588) (lf 5704818693) (lf 16040960235) (lf 647192))) (node (node (node (lf 40133852209157) (lf 12885549120) (lf 40133852209157) (lf 40133852209157)) (lf 97318390243469) (lf 114912724066449) (lf 974947)) (node (lf 1812111379) (lf 132504104607913) (lf 105181121517887267174711324) (lf 1157564759124345024)) (node (lf 6375858207) (lf 11732417495893935505438) (lf 1892455) (lf 3293515)) (node (lf 10847144907794593103878) (lf 44535120437257) (lf 62129722466349) (lf 10469629980))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 51132995510293) (lf 8523800679)) (node (lf 117110136348821) (lf 1564839) (lf 9298167940976811344028) (lf 3326217)) (node (lf 53328528744465) (lf 4362584112) (lf 7047274537) (lf 3285391)) (node (lf 468396903785332744) (lf 12175328519692063703106) (lf 1957999) (lf 13892911144)))) (node (node (node (node (lf 1597573) (lf 139649520484396) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 14832738501) (lf 140203773485287)) (node (node (lf 385055) (lf 15436734566) (lf 385055) (lf 385055)) (lf 62125695688745) (lf 8255152219) (lf 1153060608667254972)) (node (lf 14631010459) (lf 106115557187765) (lf 53332622934048) (lf 3211559)) (node (lf 11208532131) (lf 1597507) (lf 132506789159081) (lf 16107044871))) (node (node (node (lf 10000375941) (lf 13087752250) (lf 10000375941) (lf 10000375941)) (lf 486415151055323172) (lf 1712209) (lf 508966138500743216)) (node (node (lf 5436219409) (lf 131956831289446) (lf 5436219409) (lf 5436219409)) (lf 106114751783085) (lf 53332555767885) (lf 140203706269886)) (node (lf 88521223348365) (lf 103915996946589) (lf 843875) (lf 3309887)) (node (lf 99517413531813) (lf 117111747289221) (lf 1941613) (lf 15435874328))) (node (node (node (lf 40134926082057) (lf 126456722931776) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 132506252353737) (lf 1007699)) (node (lf 369322658980069395) (lf 8855234388183685070992) (lf 123709890977949) (lf 3162371)) (node (lf 35736342749213) (lf 106115691405487) (lf 4353927054535982596134) (lf 3244369)) (node (lf 15503532199) (lf 468418346611146760) (lf 68726792233005) (lf 126454307012636))) (node (node (node (lf 9887797121271134789636) (lf 16912449603) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702699) (lf 414377900465750036) (lf 8389615675)) (node (lf 116560313360516) (lf 12953526441) (lf 69825498701915) (lf 3211535)) (node (lf 106113677893777) (lf 4362469408) (lf 7047274569) (lf 3187075)) (node (lf 128105521160329) (lf 1794255) (lf 69826572574823) (lf 131952670539816)))) (node (node (node (node (lf 1409359877) (lf 1597620) (lf 1409359877) (lf 1409359877)) (lf 102816082649251) (lf 14832738445) (lf 9372026984762097385646)) (node (node (lf 1433745) (lf 16913129596) (lf 1433745) (lf 1433745)) (lf 62125695672361) (lf 4501428942933745877018) (lf 69826438225983)) (node (lf 51129237069845) (lf 103916399665325) (lf 141302345490641) (lf 3195179)) (node (lf 1351717) (lf 811075) (lf 1925227) (lf 11274616856))) (node (node (node (lf 13221666949) (lf 123157785346106) (lf 13221666949) (lf 13221666949)) (lf 486415151055273996) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 14026940557) (lf 139654083887216) (lf 14026940557) (lf 14026940557)) (lf 132504104607919) (lf 53332555702301) (lf 141304358904033)) (node (lf 8117414157133615939724) (lf 1564735) (lf 6913024035) (lf 3227973)) (node (lf 810742502202319010) (lf 1630279) (lf 8389501035) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 13423370312) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 679987)) (node (lf 46731190509587) (lf 3959840787) (lf 123709890928797) (lf 3252619)) (node (lf 53330676293663) (lf 140200686117039) (lf 130857454854310) (lf 3277149)) (node (lf 1035923583082487970) (lf 8560262142083443769480) (lf 139104127639725) (lf 94569274638376))) (node (node (node (lf 112710479126669) (lf 13422420040) (lf 112710479126669) (lf 112710479126669)) (lf 11745452199) (lf 14967054535) (lf 8255266875)) (node (lf 1677885448) (lf 279255615845777434) (lf 12913153249393756454942) (lf 3326223)) (node (lf 105563922071696) (lf 141300197744817) (lf 7584161865) (lf 11274616839)) (node (lf 8560118009301034123400) (lf 1053962173398220994) (lf 61030076833839) (lf 102266124582956)))) (node (node (node (node (lf 4630618117) (lf 14228553812) (lf 4630618117) (lf 4630618117)) (lf 1053944578930204834) (lf 663631) (lf 62129856913457)) (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (lf 35737416572945) (lf 122060556427418) (lf 572024230268092478)) (node (lf 414348759850500116) (lf 139100906021037) (lf 123709890896033) (lf 3178801)) (node (lf 24741763391493) (lf 5167980613) (lf 8255299691) (lf 12885426200))) (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 95119232770189) (lf 101553310987325458780586000) (lf 9445818464107209818288)) (node (lf 11879587985) (lf 106114751766673) (lf 68725718556701) (lf 141304224686273)) (node (lf 4228128799) (lf 69823350956079) (lf 59380608024644) (lf 3162443)) (node (lf 25841275035683) (lf 1035941177416278210) (lf 7584194637) (lf 105563585773596))) (node (node (node (lf 109960827576452) (lf 14227767363) (lf 109960827576452) (lf 109960827576452)) (lf 4228259887) (lf 6107586579) (lf 1745077)) (node (lf 46731190509573) (lf 846777897163456660) (lf 121510330736797) (lf 3350935)) (node (lf 35736342732817) (lf 17114325167) (lf 1908841) (lf 3342687)) (node (lf 26940786663433) (lf 876621) (lf 139104127393965) (lf 11274838056))) (node (node (node (lf 918820095555379332) (lf 131954818023496) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040452263) (lf 15101272277) (lf 68727664902236)) (node (lf 32437539397651) (lf 549471593488007194) (lf 17114603743) (lf 3326235)) (node (lf 1335331) (lf 106115557105825) (lf 7047028777) (lf 12885426183)) (node (lf 32438613270563) (lf 7315529805) (lf 110621361578709332567638062) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 126455380754476) (lf 286739) (lf 286739)) (lf 10994736881380318601250) (lf 14832771277) (lf 140203907735783)) (node (node (lf 647185) (lf 15033172047) (lf 647185) (lf 647185)) (lf 35737416622125) (lf 1794139) (lf 17249050861)) (node (lf 10404368998033204142098) (lf 855787295844155546) (lf 53332690051105) (lf 3178789)) (node (lf 3422871587) (lf 9445602264933595480224) (lf 132506789404873) (lf 14227767303))) (node (node (node (lf 10000343173) (lf 17047126142) (lf 10000343173) (lf 10000343173)) (lf 59926672416805) (lf 1695943) (lf 508967238281003056)) (node (node (lf 5435957257) (lf 131956428636256) (lf 5435957257) (lf 5435957257)) (lf 91882494582086001678942224) (lf 68725718605909) (lf 140754603065534)) (node (lf 121506840682651) (lf 106115557073053) (lf 9445746397716005126304) (lf 3309875)) (node (lf 95119098552483) (lf 97926090784102505085681668) (lf 15906726059) (lf 1695768))) (node (node (node (lf 22541666230281) (lf 13893107776) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 132506252353741) (lf 974931)) (node (lf 3422724115) (lf 132503030800529) (lf 105181121531399715324264476) (lf 1157564759124213952)) (node (lf 423372451981025306) (lf 11732696719620923834398) (lf 61029808365607) (lf 3342667)) (node (lf 11342766243) (lf 468418346611163204) (lf 8389501005) (lf 13892812828))) (node (node (node (lf 24740957888517) (lf 15436636262) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 50583239802948) (lf 8523849851)) (node (lf 117110136283269) (lf 12752191654) (lf 9298154428528259072156) (lf 3178765)) (node (lf 53330676293657) (lf 4362584096) (lf 7584161895) (lf 3309935)) (node (lf 468400752277372936) (lf 1695949) (lf 62129856929895) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 12483723322) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 15906480325) (lf 140203773452463)) (node (node (lf 647199) (lf 16107044943) (lf 647199) (lf 647199)) (lf 62126769446959) (lf 6241869851) (lf 2089087)) (node (lf 14631256219) (lf 106115557187757) (lf 436900847076114464) (lf 3227943)) (node (lf 11476967587) (lf 565315) (lf 131957033582792) (lf 16912449543))) (node (node (node (lf 11074117765) (lf 12482895930) (lf 11074117765) (lf 11074117765)) (lf 3984712917445207425036) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 2951695242168969035784) (lf 138553901154406) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 132503030849709) (lf 68725987057749) (lf 141304359002353)) (node (lf 121506572181645) (lf 139100905971885) (lf 876643) (lf 3350935)) (node (lf 95119098552453) (lf 954875284611965122) (lf 7584194667) (lf 16107044888))) (node (node (node (lf 79790579942186610048679940) (lf 131954281152576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8707655931444491223180) (lf 123709085524113) (lf 1007667)) (node (lf 1220629) (lf 8855301943827497287824) (lf 139103053766813) (lf 3187075)) (node (lf 53328528793629) (lf 140200686117051) (lf 4353900032388126785574) (lf 3293521)) (node (lf 11745419427) (lf 8560262142083443769540) (lf 110016824881924623630434348) (lf 131951865233436))) (node (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 50583239688212) (lf 8523833451)) (node (lf 18143619751945) (lf 106115288703145) (lf 53332690034719) (lf 3244303)) (node (lf 123705863938193) (lf 106115691421873) (lf 7047274537) (lf 3219847)) (node (lf 6789194545579406164104) (lf 1925327) (lf 62129856897071) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 13423247432) (lf 2483101701) (lf 2483101701)) (lf 129205167022243) (lf 15906480269) (lf 9372022478413690945710)) (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 35737416605713) (lf 14967087323) (lf 572024230805094494)) (node (lf 51129237069837) (lf 103916399665309) (lf 123710025113761) (lf 3244331)) (node (lf 24741763391523) (lf 1614019) (lf 7449976939) (lf 11543085080))) (node (node (node (lf 13221798021) (lf 126456320278586) (lf 13221798021) (lf 13221798021)) (lf 97318390292645) (lf 53331750363153) (lf 9445818464107210014928)) (node (node (lf 10805715081) (lf 139654889193596) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 68725987057693) (lf 141304358904001)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 7315677253) (lf 3211591)) (node (lf 810740302977712260) (lf 12027628456416746422278) (lf 7315742765) (lf 94568469331996))) (node (node (node (lf 110510650499205) (lf 1695811) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 8855378520966094717072) (lf 549504032302579762)) (node (lf 15944596496389) (lf 1378133375235407890) (lf 139103322218701) (lf 3285391)) (node (lf 18143888220177) (lf 12819325103) (lf 127558852591782) (lf 3211615)) (node (lf 1384489) (lf 8560262142083443753096) (lf 139104396091597) (lf 12080971816))) (node (node (node (lf 112711552868493) (lf 13893173320) (lf 112711552868493) (lf 112711552868493)) (lf 12819226795) (lf 1827033) (lf 8255135803)) (node (lf 2147688456) (lf 549473243359494186) (lf 12913288357382577569822) (lf 3227925)) (node (lf 123156108116112) (lf 141300197744801) (lf 7584161833) (lf 11543085063)) (node (lf 8560118009301034107016) (lf 1679437) (lf 69826438324271) (lf 105564659515436)))) (node (node (node (node (lf 2483200005) (lf 15033860192) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 647239) (lf 62129856716849)) (node (node (lf 2214731789) (lf 131955623329876) (lf 2214731789) (lf 2214731789)) (lf 62126769446953) (lf 1810525) (lf 572022031244836926)) (node (lf 414348759850500108) (lf 139100906021021) (lf 141302345441441) (lf 3211569)) (node (lf 3020234789) (lf 5704851525) (lf 7449960491) (lf 548888))) (node (node (node (lf 581639) (lf 12885450816) (lf 581639) (lf 581639)) (lf 130303739125925) (lf 101553901283135817486237712) (lf 9445818464106941382832)) (node (lf 14027071633) (lf 132504104607917) (lf 68725718491165) (lf 141304224555201)) (node (lf 6375612447) (lf 69823350956063) (lf 59380608024612) (lf 3195211)) (node (lf 56627600613411) (lf 1646665) (lf 7584194605) (lf 10469531676))) (node (node (node (lf 109962438189188) (lf 14228676692) (lf 109962438189188) (lf 109962438189188)) (lf 7449485359) (lf 1744981) (lf 16913170612)) (node (lf 10182981046450943836164) (lf 12819308711) (lf 139103053652125) (lf 3178761)) (node (lf 53328528777233) (lf 1144019871287689390) (lf 7584161895) (lf 3309933)) (node (lf 26940786647049) (lf 745551) (lf 1135039063399416012) (lf 13087604776))) (node (node (node (lf 918828892453732493) (lf 138551887888456) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040583343) (lf 14564368585) (lf 8389607532)) (node (lf 50031738724379) (lf 4501284809600976371738) (lf 17114587355) (lf 3178785)) (node (lf 2617548835) (lf 141300197695665) (lf 7584161865) (lf 548871)) (node (lf 58827831877675) (lf 6241755205) (lf 110621361574202983892762670) (lf 11543371820))))))
set_option maxRecDepth 524288 in
private def p2289522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c263b587088def1dac37b47338ed61ce2377c76f0ddd1c9e3b789288da31dbc36847258ede1d4a379c76f0e651bae3b686ea87cb1d141f242d78e4e0b5a377c72505ad024e37980928dd71bac04946d98dde024a004c6d900111b6e36d80088e7b107439e473f88461cfa4d6c395135924c618d893091b300ec46c49d38696274a4e0c58d138127663f289d8905b20c441641db8076076a51ec561127523f617688fc838b00f40e241c3807a070a2fec4230bf910fe20e843e8bf7108c2fd45ff884617fa27bc42109ed13d621084f4874f0e3c1d340538076014a028c03b00a1013e01d804e877300fc1dc43b7807e0eda21ec41d0879110620e844094770d643564273885609ca4e3c4291295115e212845688ab109422a46138856184a280c4290a010ebe1cb83ae87630e5c1d846118856184230ac42b0c29185e2158616877b0e641de495384f2271a094c12912a528e61a986b7071128de2f6852d0a9928d64d4868094671b043e54a318b2e1a5a378c6f101251d9634c8627051a1a5c313814505420d163b2834491cb13d41f288e50ead1b463688008945f0e7c1e44a2d8c4a18b42f482a111cd28ae108824c945317942a64a27895e19f247fc0bd11fd289617882e6944713f42934a2189d61a6a50fc4af1211287620480c29437083c1814a198422064a39fc3e50bf61cfc3b78760942f104c20a8250942b199c509c49f0d012846305863c941f1ad448f4a0d86362822505c66d129928261098302940f199c33e4a058c161a9a155c2ab05720262501c6670b7619f2500c0b9007127fe16082af01312376188893f11b927f6086830493f7279423349f98d6e181c31c49f78bca189237fc0930dd61db437f494f8c1a1a9a3b2c94f01251bc63b286f091a70afc0b688d293eb104c27048d388a2234a4f9c5db0c790ece1cb83b293e30cd41c349ef861e23761a78386905b20b446e87ba93db161c303863e93d705241c344e78222139a4f4c6030ba618f24f3c91701320ab41c349e58ca2118c2a049e383960b9a4f0c3350bca1a624efc49708f525be330896e91bf162c46f49dd881a101c1e749db86a202624ecc7df11ba1ed24ebc2c311f527561ae809893a70c4418249d18d02193423349cf858602624e6c3f309c113a621a862c89cb13a41f484e49397199c34049c986b21aa24e3c5a9043527160d3820f0495270e0d381c9041e064a4e0c2c7137f016c0fa49bd8cce1a6a366c76d0d9a002239ac76b0e691b8e3b586e29377181c2a949b98cda26de25b8680936b0bbc16e47478e8e0f924d9c5a90c75267e2d685c9133d26c619182dc935f0d2c17349ad8a6614d446349ab895e11a24d4c64d08d126161cf8984934f10d41e649a5837e153a4d1c38113430af41568098854b0a94461c8c30125267e12a880c8ddb1bb4049499d853226324cdc52d0a9526660878134932f1204295499581261d243b686ea93270a641b6499185d6263e0e682e6931b05841b6498b8ca214fa4b9c0d912e5262621a85128e831d041f2498782b20d9a45ec87311792616296853c93070e7c2ba85429303059c0794975837625d24bfc4b112ed25f62a0865108d525ee14f836c92f3056c0794977873e11ba4bac33505cd25ce0ad8971809a03e24b7c663116125b603d813892d7043c099496980ea04d24b3c58d0c8125960e382e692c706740f447438eaa1b5e1f286d70e85258603d825492bf09d40c8821e92bb013407a495b8d062566325853e92af160c21a83ca92ab14fc325867e8e7b10c421d83e500d21cf43b686e683730d2c18241b5836a002c0dc4953893204324a8c0930692253e37887650e5525362dd867e929702f404c49498c0e13f435249478ba218da4a2c14906cd0ace159809891bf0eec46f49438c0e25061dd8552927f0b2415a8098927b0eec23d4273817a09cc04c46cf8d9e1cf41f2493b8a5a14fa49cc2a3126f10ec31649358cce19fa0edc1db02fe070a34fc3c9014e0f1a34ec69f0c861a72499c67305ed24c6039892c925f193c340492d813224961058924920b0bbc482492b8bda1892494c73f07c9249e18a8304924b0d5c18149238b420bfa490c6b1123f13f4354491d841e0c2248dc34d0131244e18289130611246611582350b32081a48bc35501312456107824c922709dc04c49118c160262487c6070d4d2436333890b8b9219fa484c66d0d01241e2588120920b0adc0d681f6920714b42b0854092030d4c35348ff84e2026247ec2b1039607d247dc2b1013123e61a7830491ef0eec2ab48f5896211ba37dc76f0df523ce15b81ad05de07ba478c8f1056e0aec42748f18fee0b1440447158ede1c5242fc85f002123be416801091db196c475c65d114123a6162863e91cf024c1f286ed11cb1dbc39f48e38962058428648e182b20db246fc1cd0aad237626c84cd07e9236e25e868091b3024c02986eb0eda1b7a46bc07304a91bd639d86dd81261b7437a48d5896e1432469c073018523460b68098831f0954128818f043d233e0b38366919b114c29348cb85de0e0a36ac00901261b443b786ec8da7002436a86d291930e8c463c00907ca1b4c3b58740918b19b433f48c38dd61db438e430186360c0412848c182de026245fc32702e20e1a45ec1a90362004245dc589039a07d245cc39f08cd12d621884b50a25) (q (ReplayFast.packedGroup 6 0x1bb42f587409603196c5804b4d836600425a5c1b310292cf60f480ef06d52cb65968b3d16930cec52f4b4781de07a25a2c25f0d312d0e02681e4968312842864b3f807603da59ec32506621ef259dc0790ed92ce6277850c966f10fc2894b35883a108c3154b33867205445924b318c5a2cbe1fd83f908dd2cb619783310f6d130e26187550de217ac36b4b25853e0daa396c16712e22c9437586f10e921d6421f84f70a210d1e55780930e5a0d1c56285af05ee167c31381df01e92cae146826504d2078c29d862696530a34315862d04ce14ec0f149239246195a593c7470db6219e1698866964b0a2c591c33706d52c8620e84210a212c7e133862a963b2b0c5168747145a1b6c0de819903c52c6e021802303d12be65578ac3145a1bb457c864d0cea2c5c3934af9955e1bb42c08a2d15f12c6621884ad0a152c5e23483ff08d52c5636b87550985295e5818a56961b1c340e24aef8b6e1c9a24ac45901fe12a458184948b4328b422d80fd08d2195c17e84a9097616843934a31960613d2516c393071e11aa0c0c15b0cc22abc582867315e22b9456185810dda28b41c986550df6116c08380f500862bbc0c082e9161928b65618af108d211ac25685090a0e0e3c5168a310e4d2c36003810705f20bf419a818507020a0c0f14b019602209c58686b10d5e207c4118b1382ce25ea588c15106720d9a587c28b066e0d92586c8270d662042582c673027e03ca580c6610ce62c0419d898714be1a6c3bc88130f721fcc1998b09160a033c06980db027201cc03c8b0b0da22c340a884f106d6207c14f86bb10452c3640d87790ce62bc4376825701312c2e0be87c0960b0cec5848b0716092c2614e816306d52c1e0a880f2960b1984339833b0d362c0c3bc8af11302207c35d882315ca295e3788a56960711642448468960319843398af10ef2204c40886bf0d7a15ec40f8823157e2b9457d86ed15ff011c57ec16501ed2bee57c80d301b62bac3684af995862b7a576c16515d92bde22c84a109da12520c0c2d303020bf257ac2d303ca061417e4af3808e03d209fc13d027e1a6a37fc6ff02d52bc621184210d2d2bbe56186ed0da2116c23484ad0a0e1c9c2f4869695db011c150843b015d2bae1698aea957f19cc2788abe95d7066429889e50cad2ba614a8a8b15cf16cc2e28726951718b4313843115152b9633983410be21a6256fcadf0caa0b4c16a8ae388d60e943684adf8a722b1456f897c8a7306640d086d108b6195c29c846a95c32b142a18adf87461c9a56ec95d10852b5e3f28ad695b716f43a04ad986761a6a56bc00d001e1daa4fbc5ad13ed2b5619d8a96959f0a0c14a8acf07152b4e4058ad1836606ac3fd4acf8642202a566c15901e518c61a983870c621a9a4cbc44d132d2b2e2f686650d2d2b2621e87390e21156e1dd855a81db03b409c4ac78a22187c34e4ac58b5e14bc29f4ac388b212842344ac18bd216bc3134abf86861a6a55ec4ff0d4925a60878968957703644c04ab980f6266252cc00d14b12ade19d8986956b08d4116806903fe2ace36786e6956326841c54a6d908e29b252dc00d14b52abe01d80f4955b0cf419f86d8955710fc36787489553110436d875094df206c5374aa7833e14fa552c0cf01e92a8e2d2861295430e7c1e64a9f86da0d940b383350676207c48f8826953b059c0ac87ca9537140423d4a9981b212c42344a978ce62a2254ac39f0a812a4e36d8a91894212b43a34a8f8bca189a546c4eb085a149a545c5e90e4d2a2633285ed0d312a1e296854e950b15f4541c39f12f92a0606c87d094bb003452e4a7f865229f62ec868c94f713b427888e694f3011c0b280f88b0701342c181e894ef07f429a818a94eb010c0f240658526019411a4a73900220242eb8a61801a2982538c45b08d129be007800d0f8129b6007800d0fbd124e249810694d716fc4c14a698ce61a6417f82630b3e299e04987670bf52996070813894c710c44734a61801e1d6a52fc29106c9297600788ee94b7003c3b74957809a255a52cc00f10bd295e3ac84f494ab0a543164a53883e1bd41dc4a51853218b2527c5ad0a7d29360cf81e8949715ec3f44a49863601cc12546d590c2221c3c486d4948f0a3c2d888e6948b0c6c46b4a438cce26f41b383650d0204fc24484f501521b743ae4a418c1a16aa51fc2bf0d820e1a4e9c359061524b62928523089a1b12494c243047e00e20f6c10913a507ae0f581ed05cd2376330896f03a21db2439c359060521be02a80c290d714bc32b48678a62195a431c5bb0fd9216e342867f095612fc334874090b322141078213001a217a42ac20b041e1d3c04c41b784a2092c2e9800f001a06da420c6b711b90fd618d892c877b109c1de43b9883e0ee21dbc41f076d0ee61c883b8876f0e441db400f801e0fd2006c00d07e900464358010902b218c00847fb90de00423d0c7a100211f7e42080108f832054008478190ce00423b7c7c100211db643980108ed71f7c008475b8ff600423a9c85500211d3e42d80108e8b2164008472f8f0200421f8c3f100210e661cc8010871b0e340084397872e004236dc72f0db51c8e39787228e371cbc38d47138e5e1c4a382c72f0e091bf639786fc8dd31cbc37446e58e5e1b921f2c75b07c9024e3ad809280131d6c00447398eb61d3a387c76b0e1d) (ReplayFast.packedGroup 6 0xd1e5618af916321924321834692d71ae44548acd090e11645618a99019e25ac3e84b198e4e13dc58c4b3d88b21984572867315e6295c2d0846b01261a5c29d85370e2217b40f1865705a6071256fc6d90dda2b7c570c0d301b62bac3694a69958a2b842de872688672b045348ac10cc22b940d0819915ce18b421985a101b22cf2219caf30866034c4634b3d8db2130c06986d2965b034c0794b1f8ec217fa58ec073122e2d9a566cacd03c606ec589c2e906a60b9a566c89310da1e3c0d0819915ce18b421d889310da1e3c313862d08622d3c22d80d308d214240794a8d80ca1ec441d88a1053e23843e8861906c21b2c3628b33112621b43c78a8d159a165455c898a959b18641b086c50d1e1b2c281883b0f622ccc14f889310da1e3c566858303c607a40238a5994b22c0622c80cc959b1e3c43688930f6220ec599861906c21b2c362829f11c22a343e8868f0a0606840cc8acd08b22c0429d846b019e25aa580c67716660a7c449886d0f1e189c316810303ce151c577c16301ed040e33b83db009a011c21e874d0e921b4c37582d502060cdc13182fe959b18641b086cb0a061b14449886d0f1e13f45664a8d8a060a7c24384fb151a2b360d08199159a2b9e2de85af0a761d1c36d845b01a611aa566c29f0c4e1794356833516120dac26180d301de1b4c0f382670db1033633b83e307b60a7c2c181e303d2010c02385470c5610f43a687490dd60cdc0de8b3d0da60b5408180cc8a8f099c04986d90ece17fc3318547037e195c55ac2d50da52a7e313862d04ce26564ca843c951f17942d54a8d958a29a62c181e303d2011c52cca590b7a1c9c3a586ed087a2c7a52cc62715c2099c37644c38c4e18b459784c314e22d3a4c5c895001e00343fd406580ca08a22c9c33516cd105e4428a58845323b440e406596a22c045b18417045215ec330806501b2262c59685930f71262e06d80d30ce62bc434685ad0cb61de440988230ba2175c2ec8a6f0fe6121c0cf854313ca14fc1d1852f164d08d614981e880cb196c11a85930f722adc408832900ca1fca11ac68d0b5a208c2ec87f3046a019633081570ce612545168aaf160a2bc40cf897d0c620e8c1d286ed15de01920abc04702ae03e2318c67306820a1434c826703c501960cf86610ce62bc451e853f00ca194c328852f0e4e2c9c37680fd068229a2201c5d90bba2244007800d002108d63308a2d155e2c143398af1033e25f451e853f07460e9432885310a5e11a411a8b530d2e1a6c1a085fb0ec61da438786dd038a0a4c0f14235955e128453c87270e8e1bb4374828503f601a41174229882e08a42bd80db01a60364067865b104e1de440988190f7208d4195833310221fcc5878a5f05220ce4547423590461a3409985ad0ba2175c2ec8a6f0fe6126c0cf86a5147a181c41042298af6105c11a865b104e208c201881106520cac3f9819f150a205c114881f08eb113451142298fe6067c4be83a507461ee440c8a2d155e12c40ad8a7915862a644c58121023a143422d85b70452050c3938b1d0dd9100e56687b906661fcc1488a9e846b15ec346865b104e08d44088631104508d651685ad16c2208c40c85d10bae176453787f3090e0a440cf836d03d208d44be81590086100c55a44178b02105c3308ae7019e0364589865b0f72207c23a859386560ccc4088b490fe511d640d868d027216b4546881108ea0a0c14a83870fe601cc4ed44758c3218b4313842d0bca17b429585271042120423a85930aa52a36339829f067618b4546869a9627036406786610b0219cc5788ae5157e196c3bc88130f722c4c09c806315da2bec3764b47808e07a2573c6610b0219cc5788ae515e62abc5828a2d0dda1b743ae865b168e178419a833b16de2044194832b0fe61ee414a8ae696df1a342d688110b420a0c1c34b478cc216045828673155e2b945788af30dda28b457d4ae7892a2b9c2d045e194621a6a2d0caaf0dba1d443768a2d0ce618b43138b2f087a17a44b88727092a1bfa20bc5810b42033c06c85e10cb6209c3dc841706560ccc4088b6b0fe60db40cf8b46882f207c34681390b5a2ddc20b8811120217942d2862514de10b427d8526951f0db40b180ef0dda07a40cb86d08bc3160430c865b1036209c3dc8b130d1a04e42d68417151e204448085e50b4a189c2f0828300e6245c1c34b1386562c4c40845a18b022abc516865b16de20645bc8b7b10220ca419587f30f7216fc14a819f0c5a07a42c181e3045a14fc0328b2f008610f40c286530c8a192c3a585a10da12dee14f8a9e96f31604589881106520cac3f985bf13171fcc3dc819f13162a625b9c16706d92dbe32d85810d1a16b44138b6f16ee204448085e516e6189a5bbc5ad053e18b4313881f085a179429386a709f60cd452f8b758fe617742ea8a6e96df209c547881116de2dce1418b7186a60e1a5b7c581151e204441386270bca2402547c581053e2a3c0b38827164a2db619a86a696d70a5414f87f696032c045b14b69833214fa5b3c2e907012d9607088ee96c7196c4074b61808e058c07c4b0196022d425afc11101d1057e0af851296bb06540f14a8b8c5a2a2c21d86ec96b706341734b5982c20d9a5abc1ab12c2003a5aac29f06c92d4e5818469162b2c5c58a4b518cb61e6200bc1e3002e079a5a7c6d10da6))) (q (q (ReplayFast.packedGroup 6 0xba441240cd80ca1ec44508143107603340818b110f62036c069889310da1e3c38b88b70cc219cc19d869b09d62c243d8836b02ce17dc45447178f62036c069889310da1e3c4968b090f6225ac38b88a88bef17dc2934a2382c61b624b5c7b101b6034c449886d0f1e059c57c8af5008e03da496c7b101b6034c30c8895112621b43c786450cc622bc30383471152059c496829d05161bac36c87490da606642cc8540925b2db41b5410380ca1ec458381028e5b0edc2a7410380ca22840a180cd0f6220ec449878f02061cb4339833b0d361a64275892d0516099c57c81e711520134293844d10fd24b6339833b0d362d844c08a568e5b019445087b1028603344c088a9116e1c5e51185f7885a113443f85eb809a2a822a3c4fb013201cc4cc4103912a198433188b7115e181c081897102ce22a41a3c4fd119a27543554103916e181c4b540cd8f6220ec41288b3053e23843e880cd065a040c40540cd8f6220ec459829f11c21f44599889310da1e3c06680cf01a6036c09c8433068e202c03987b101b6034c44a889310da1e3c04c825715ea118e0238aee868f198445b806311660a7c47087d11666224c436878f0866202c03d807300f20d1c45484fd0a4e14942408456868f0a7c599889310da1e3c5768af90bee1b62066c7b1107622cc59988930f1e2d8406686610ce62b9419d89810e5903363d8883b1166224c436878f08c60332081c8930f1e0d1a066c981053e033408184c3808606840f4410392ba2d8414f88e11666040c5628a5903c5040e14f819909860f6c22c846b165214ec3138a9f0206079a261cae7098503364c08b6116661b742f58adf0a8e11640d080cc8bd7193433a8677162e1d1a2a3cb6116661bb436c898115be17ac5804463916e2d8414f8b33112621b43c786430c8e11ac58d8981115213f42938525085a1204315862d10fe165c026854703cd050e2bd80650f62228441d814308c614e458888508a73209419187d101b2052c0794463904a118c459853910a21b0419188a90fa219260ad859381b203ca29cc4631166209429c829110160cb454088b313022b3229cc36d06ca059c19d88a90d6a22da231c825112621b43c7846310a20c84219880a88c72094449878f053e23843e8832d068e202a149c1e902fe079a0a1c065114220ec0a188b30526118c42886c10d6e22a445b8661157d118e3d882930b26033c06c87d1026603ec09c8083011a22cc44a83610672054429c8a5f0506202c03980790132192423188b70d8e19cc34d80f709d6013443f84811259118e07d80db01a622cc449886d0f1e1ad445484630c9a19d433b85f70e9a1d042cc84ad08cd118e06d80d310da1e3c57586d30e2e1d3423186530b321504491c1df01ed16661d1839f08ca2cda231c2ff04061664297892308c614f2324c8950c92190c330866305fe22dc45781f913aa182c0e982808b2722cc2ad88b70d6a1adc454898110a1156e3308b048a730ce40a8836a852720943d885390ab6033c06c80d301b61f44099813901f61f4414188b3112621b43c78afb1612214435b88b70ce6164c57586990da6097c38b86d905260bec2cf820296130a741458af495f722cc449886d0f1e198445b86b710a20a4414e828b10161b6403c85f78bee1b4a2adc8b30ab62b36449878f11521b0435a8851116e2d8414586610ce60cec396ca570d35156e14188b3158629e42ad898110a21adc45b86730e5a164c5a2453991661ec4449886d0f1e14e406980db159a22a436086b510a222dc330867306762c241b5869915ea03bc13381e6959b1ec45668aff01b6034c067889310da1e3c57a8af910a21adc45b867306821a64174826716ba0b7257cc16716452bd636e86d90da614c40cc8aeb0a8219d433b83a30e8d2b3633088b70d6e2dcc4284a8d838a079a2fbc17d0ff514e6459889310da1e3c54688a90d821ad442888b711c22d84330867306761a6c34c8b0314ae099c2fb81e316a613d432a85390ead2a364598ac314f2156c4c088510d6e22dc339872d06821a642f285f904ce22bc0f3804d12d721fc2c389408e5b19cc449886d0f1e1b7436c86ed0e5a06842f5472d8ce6224c436897d07461d1c297853f0b6e165c4058699057e164a2f5c199156a14e22adcac31166224c3c786470cc22c5c45b872d0d6e21420a1c065104a01943d8814310160a542df819f0c4e160c0f18a3d0bca21fc0dd855b115d17162f5862688670a542df819f0c4e160c0f181e90a7e150c13380470c8a192c1d186ed15f62a7a1a3c29506da058c5878b331692024c3b3834686ff17145984347852a16fc0cf8627147a2b142ff414380ca1ec4450883b10da1e3c1108a8d10a20d1c046837f116e19843398343160a2bac34d869901a6036c36981430bd21c5c10182fa86ff22544d086b91152054c07980cf01b21f4458e8138868f214411086191076224c436878f068e22dc36186610ce62b94281837f05060a842c98adf0db21a6c5708b0286ff1984572867310a2224c436878f158210cc59e80cf01b2034c06d8aeb0fa21b4c09987170db203ec101804705f607a42c9819506fe0b721a3c8511076224c436878f0d1e1ae4454896b051a0a8437886d90dda1d641a380cf01b2034c06d87d10da604cc298819901f629a429f86770942188c57a80ef0a25) (ReplayFast.packedGroup 6 0x19b42318b0f16221c142a38005065a1f4c56e85971631001633685470b6a00122a3c4231632225a002cb11161e118c25c84a7095e12f43368add0ffe2cf40678661067604cc07d80050efe290a23ac181095e12f42f585bb010a11d4423884f0f7a212c3fb832d0b32033c2a349498e8214c436944758972129c25e8463161e2c443828475065a1f142da8adc8e0b12e425385b5086511d62318b0f16221c1425c84a7097a16ec33685b508ea033c4a4841b111e151c3e249499666252456ec7730f7e239a4a4c13301f6001442b8547827201cc4ea86a90d4e182c2a3400591ce1d1c01d803d000a2cfc38d81e704060d8c17d44758ffe223c4a484749573181c1a349498846107c32386510a962524445447588d60e7c23a887493d30d8c07c47058972129c25788870b6a2cc22f5c8c50301166642385990e0a10b422685eb10851c1629389e9055e151a2ccc5990a4e113456e459989f62ae45364085810a20cc0c085990e0a20e436086b7106a18c441e47058b7624d4342883d095e1ae441a45998e0a0214414879b10660604231882f105616ec2da85c710722db44e5868113a220f433586b50e4e20d43a581670b322d725b6c463105e20ac3bd84af094e20d435a883d16cb2c24585c8e702a20cfc1b34b0985160cf41b24aef8e821ccc1db4705810a20cc0c08705107224d4342883d095e1ad441a4ab58b0e25aa519cb65027201e4477496b83a21552382c8290f3620bc415877b05ef0a7c31384630cfe1a141b683650cd219ac25c815104d2239a042c181010a1ea438282f691a725ac1c04743874a06844be470594161ebc36086b70f561ecc318c4af13950bde3ce87a50ee21e7c3368b0f0cfe1a042578405094e1eac50587af0d6a1ecc330833b16320d9c1b28597027e0a7447340858302021440e866d141619fc34088230ef2204c40c84af080a129c40f86c10d6a20444138b0f1622118c58c859711cd067617b80cf01a6036c09c807903390bde3308ae50e4e2bbc382419d90261de458586da810b06043368b09010a1e1c42e8883113e28cc36086b71136228c3308abf118a1a0420284b709461f2419187430e8e1d044698803033a2bfc36e419d868218c40fd8197033a2ad417b48d38646221446947438cda16e42cb88030e861a62469cb6d057e2afc44188850f0e29e436e83410d36141c07c8041009a21e446982e913b60e025b6c0cf031128ce441885d0f0e19b44248b0f1622118c33f86810dba101451987470946122444d86b51146198419d89bc946719b4083c5b50cfd02163368107118a1a0425e84af080a129c2da8085064628cc3e7408586c202145b786c10d6e1e2444388610f9622ac5b6874696df0d843c68869111e1f3c45387470d7222d45b6cb4f019e034c06d81330db603ec5b4c2d303fa0bf25a2c72105512c8e1f2875e81171d1c39186db007600f4040808b0552079a122c66111321f4c0c4880c810b021406780d301b609143c4888710c21f2c40287410da604e40be86fd80f22052042c361155e28b437e86c10d72223c45a8727010a1d0237eca2d155e0d8444388a70e4e1d0435b88ab010b19843828085008e03e40548293168a079a122c6c111221f3c4048189848a04e2083c66d1646213c422883f0efa19fc34084bd095e1014253884b0d6a214c33085b50e8e1bf45a780d301b6118436d82d30cae062417e82f70282041a5b3c45908cd2d765618a7912ee1c9c3a58757087e144c285815309ed2d3e5798704968b130c36982d508b6195c2968b0c8e0b1d1c382855b02d603ca591c66d161e19fc34084af080a129c2da8b111646118c5988b330d6a2cf4330833b0d36290c3bf88e4967b1e4443888e696671e3443488e696631e2443088e69653058c1b64b238846221c4478b190d6a225a58ec7cf065a202258dc7cb065a201258cc66106761a62584ca0b03012c060ab855b0db9091603982e913b6091257dc5e90d311d0e442833505d2268a260c74309812be619183210f6d2bd63e580e110292bbe02382a101f20a4c0f380ab0c5617b45864aed81de0a4a122c9b1048a0e02574c4b915bf170433e4acf827a04ec17f4acd883a10842854aa187260e3c2334a81883a108c3124a598a622da23ffcaaf145a239a219c7ff0eee1fe4473418180ca040a0a1c16501e5040e3f7865b0fad03362f3854a80cb15ec0a180650f62228441d80cd030210cc081882492d7235c4ed410390a2040c428889501b21f444b1c3230b41040e3398661112a168419187d112f222a4081892d866a276c34d84eb119917de58b88c68bc30b4c55a45a185d224fc1c54433916e10cc42845398086258a219c89506a6040e49f810283031ec445088b308661984339818106862afc09f869b115203dc275804d0a4a120443f4181904a19844288181125a03643e880db01a6033c5728851112621b43c78af5008e07a40ca837f85d226c20c0c66115ca19cc428889310da1e3c57986ed03020c8c19087d11016125414a837f15d21c9c2d985a08303224c3c7866115ca2bcc37887590ce621440c085e1066a17da0c0caf310a20604079443391421ec442888b7086614e438b8824925b0ba45674433916e209445988510f6210cc450471786a617de174838488672254449886d0f1e10cc405832113ce0af45b841038712)) (q (ReplayFast.packedGroup 6 0x9ce1a9838504e60e0a5dac14901e52e5e5cb867e976713f435a86a48147029c051851097630aec31c4baf8cd216e433f4bad8dae1d6427b4bab8b921fd2523c2a30b82291a5d4c4af0a192e9e2da8199118d2e962dd86269747034c06d86d09743129c4734b9f89462e76335868097371a0433f840509461d025ccc29d02d20db25cbc64b0a792e0e0b689db17052e565c2853c9727079c231836d06ca09940a889509723127c2344b8f867a0cfc4734b8b8b622e2a5c6c28f148e239c5c5c6690cfd2e262f885e911cd15a621a8569125523560ad88d4970f157c33285ed133528de2af8a36970b192c33e4b8393420e0a5c0c4350a212dfe37586e700d12dbe3378b6e96fb1cec39986dd155a17c434e4b7b867a0a3c1b54adb8b5e2b6a5bcc5ed15122dde34e866f14f52dbe33888e696db19c434b4a638876298a5b4c5bf0c4d2d960b3836a96bb013407b48fb96ba276c47d838296bb05b4161838a969f06c40d488ee966301341e64b1982aa0d9a580c64708b6153c3688aed8e6e0eda28dc51b09c92ac613a8ab09573286c3fd4ab18322086a159c2c705651bd62a6854b03821bd41db49f38086035c07c46538b6e194a370c3a70de61b82225c2c1089627ca51fc3230f7528ce15f8321071527a62e48aa693cf14f43288466932f129c340434786420d1a4b1c805064e1f2a496c7b9064e1fca488c7cd01c21e0246bc29f11c1166e2cd8656919306cc0d58010800b15ec00248bf897a272a38dc6dd0b9a16e425387468e0312bc34042f7910e2cc208bc8ab132e2202042c3bb10f50016002880f000a1e6c41980850302045c17b83230f76151e06c84bd14690bde41882f70a8e1fd42e187008e0b0af446b42f7926a1c1208bc0050f3620cc417882b0ef60604414871b0c9a19a4335811705ee19ec4e884690802008406c80d30e8e1eec36d832d11910bde231882f10561dec34284bd09721eec367832d0dce22fa08bc1810e3619ac334864d000a20a43cd8833105e20ac3bd81170cf6274423484010042034c3a386db05ee23263fa829115da0db217bc0050ef620cc0c0879b0e36193408b867b08d22744010882f105619ac33484010e8e034c36d817d01b228cc3dd4117800a060438d8667107a1e6c4198829105e20ac3bd8685095e20d417b8117107122fe3fa829106da0d9429c815100d2239c13082308e3700140c088330f361a0425788350972129c33f8829105e20ac3bd85b50e2e20f408b894d10711c5e2318b648e0b1c5c41e47018b4220e2329c52f154d151e41885468bc301cc09c419d94b2232208bc005010a20c427e88cd13aa1aa2040c6050c7900160028799000a20740c08085000a0204336855b0d021ee4257881f022e208c2cc87f3064e06722ccc66d1215067640d8a3f06a6209c330892c822f19b434084af103e12e4253855b0f72206c33f85b10b861fcc193819d022e209a1a3c38507160af448b419d8f721fcc193881910261d1c1b0819c827701e43e0411786a6045c45f4081903a19b4340867f0ef2204c40c8811094e12e42318b0f162216d447340058302021400280810f4e1ea409d87af0ab6258c3c9413b8f4e19b433f85c30b321e5a08bc2bd13cd02063d4879d0cda1a0425c84a7095e19fc50587af0b6a2c3c3d2879f0e8e1c6c08b83390102297c1b382d3040604ec17d41178f4a1e7c3d58b0f0ee2239c04d829d06ca0cec3d987a712220d1a040c33916ba0d9a002c085030200140408653110621743c3866d118a045c380832306421a043e48803080a035c06884ab022a16e43a38b690db5045e462889f110621743c3866d0e020c8c19086810f92200c20284ab0b721d1c3a082e90e0a0a1408b85390bc11c1644188850f0e2c04451893f1471045e0fd828505fa14e407e81170da6065c1154701913e22142d04653918a22142e188030b330c842a3c2e91561020600280850302282c424889f1622118c587866d0cfe0204340448f81c2217a040c7871106024c38c86d90dee101442e866d0b6a172447384ab0946122c247889b0102219c101854705fa194c16a80df0042007c2a0454784060bec17e82d50da6010c4f484c281032214330866311462ae444e40058302021400288c50b760202122c2d508b6195a040c55b0a8e19b446280810d010626133825f03c502062e48af90b8e16d433684af094e2db457c80cf0312036c06983610e4e1d04380824515d61b4c040808902d62cfa2adc66d11b5151e46285c70b6a17243368b4f08d211bc2cc86470ca211641cf8547083e108c0478091159a2bc42a58b188a8f11a422c859915f228b455787410a8e1ffc2ad8704969f23142e48af90b8e16d425784a7169e2db620d85a1111d2d3e57c8a2d06c22d3c382424595f21c5c1224b5d82760be2599c25f0e7d2c663ff8433110e223c44b887511160afc22689ec95c314bc29e470585d21c5c1c5880d057e22d20c4c8570ff206243df45c5851a1712002c1810cda001434045eb8c061a922ccc04708de03e429d80a903d1151e550854701a6036c369820185a6066429882008a8f2a84234846f0e861954328845b0a761b4c100c1bd0402062a002c1810bd61724002447581c21d12002c1810972129c25784bd0bd619b423a8005108a20fc3be88530cc216d43a08ae1169d001625c84a7097a) (ReplayFast.packedGroup 6 0x1a3c49d42cf8636247450d820f1262065412588ff001e0c2462683610ba60b3c060819311ba208c2388247113e16b419a867910e60b7c45a86c505ba199c3308129186a229c510852691bb247400785d3063624c46268a1b08e2237432f8335041e21cc6204c3990e6311246ec65f123a003c18d8931189a286c2388679048e311c2e9855f06c216b4107831b06120cd433c81ab0496064c16780bd0182026c43982df0d8a0b74094829f001623741b5862d0c4e30dc2ca8c390cce281c34d85f1027e0fec284848905ed30e64518c35115530de293852b09d626f424088a31162158c4404c358cf2140c25789cd0272033c5e742cf8496064c13782ce8cbf083c0e88193048e06ac23886790cbd2a6e18d834b143529262bd87e6944b0cd450d461590e61852238c91d08e2289461b8b5311652896238820f12620c6c12981ab1492208a238c31b041e21cc18d891d041e24c42388283187206ac0d3818d153630d419a8a24986b0a0c1b28c3498730c6c48e820f1262094c2d68c37116e15cc31385ed115e07440c94c3595360c6c48e820f1262214461b82530356204254dc31b123a083c49889a108e3094412581ab186e2092123c65d0cb2209418d891d041e24c462489c30cba091c0db84711045290643988b488e30c6c1078931048e09442d689351892270c4988c4f0636083c6288335069621cc6214247841e3124629819318a2270c49886590cba0c6c48e82831342091c47f8271187202644ff80c118aa0cd42388139093e137454d8a41001d2a6e1b288531406213a238c193032a04a42388a41001e10641cd83a9186911c636284710a562a6c1dd8c3a98ab31444d08283066a19641b2885098a707446244c518636286a627c20f0cb21fbc62886590fde0c6c10782510b5a313a628c31b13fe218c627c93510e61fc2624c31b1892286a626c2ab1389312e128824b0b5a065429f4c498cba19645248823188f0cd4412882117e60d64413493b988e24ec4564c47988a2d544264c4597e6310e5aa885297c71fbc3f68be30fd531063f687f117e61faa61fc823053e1f5a524c20f06360c0c498891d13fe29240db4c3d8fd20a7c4534c3b8f32208c40b85830fad30e6107831b0611292610781a7149209ec04c4c378bba175400741b784a2176c0db455f8abe15942bb88ac8abf1fb42af87ea986b30d43f087ed0aea30ca61acc350aee15f443e4c35904630ce2dd8542939b0fac4e6491d8636042448e474381b61d0a538c0d314e12c363688b0c970b12bc5c28bcf0a7e033c0ca89b098630d3c181473d869a0c1a117c73d045d30be168854a985b18fc2048638985715e4614c39f1795309e257846e984b17443464c2380f20952610c69b04d21a5a60fc0930ecd2f962e48682977f082c1254bbd82120c125c6c5c709661a125c4c667020e24d434085c70946239a1afc2e7032609dc1af4a4d8afa29325a9c5db0ba6262a54fc03d153d2c065168b5295df0bb45f2439387262c02168c39115dd0b2e165809505a12c9e1c78b268ecb2bc43b24b3585462e3254fcb35153d295e2108a5696a710845a94b018ca22c02595c57716552e0e1938b8296af108c5c44a63883a298a33bc32d16ad125633b849494f7108453d4aef88422bba4e7c2ed139d23ee17688fa8d9b0e3c3664ab986362ae259ec89716792b763e28adc80cb075c03242b185da0ac257cc5db177d29de3358996930b0b4c53b45638ac62612502c6b714092bde3388af68e0b0c9c3824a53807e294a539c40314e529fe2c38bbc925b2be4496448f81ca123a201c5d50805298635e8a7e94bb200453048319062297260ec31b167604e211dc899001a08ea066c45908b61b6c0664c1b83220752066c73b0e8e0edc0664c198ad60a7c0f14c1784160c0a60ac213061108ee44c800f0ed908de0388037005208ec11b823f060a030c20c8127021911e623c847707a1234e19388d298270e7c23548f78b1623da577c4ed15dd0a262df82890c4d0ac647e81cb0562304c01481f09827025402e88fc9823072c1ab82e697c316fc5f041f7858601540fb4c0f81b225fa543c563150d30360d88814952b158c2968a94981710dc0b485129813041c5cd4c07921a1ec2602c6670d2d300e1ac86a698030e2c1c1835511a12ffe01581ee97fb06a40d887fa97f706a40d8801097f3072c1ae82e697d707c401481f4939f0d2c17381cb139e2faa5fbc1bb17b12fd6332833d0bf21a625f9c66715112fc60d481b10f412fbe2dd893497db212414c880297d70c44468838097d31c8c3a34be786960e0a5f2c35305ce0e240e588d0940b0d545024be38b762f86296855f0a7d2f7e3328a3697bb10ac21486a497b7169430b4bd98a5a2f5e2af854c97ab016c0fb4bd380560eca5e8c10d0611296e33389b68f8f1f1c52d45598b16156213dc27704f6064a515c5d314552f3e4d4867c979b1adc1a98382820f19a40834bcb88d62f26328853c978f06440f749498a5e25225ddc5ed0a9927b635b89ed0c0e11445dd4b9d873e12f44e844ab89562e72252c4a509da142a366c6cd0e620e9a5e2c60f06aa1a9a078c04101e12f0e12f825b0a99243e357890e843f095412585d3043d2f0616282ef03e12efe15d8960977b18044a04559877615625ddc6b7122e1a9a5dcc47f08f52ede05280a70c59)))) (q (q (ReplayFast.packedGroup 6 0x16245d84c51899a262a599c5971665313e35886a4989b253444f42b9857217745224c498d6609ca623c65910a1276e2c489da988b15cc2bc887c9887042461b4c41863e0c12541c579150530ee067895c98730af41fa4c37801a003c40a4c35852a160a611c43f0a15300600783969203183448047058e0a0fd249ec48112792f1e35886b511652e7642c88729377161c4dd49438b0e250a5c1c00f0ea5110e2eb84430c6d2bbe48e8a418d4e182c04c4a17877a11ea4ffc643129909ce139890093db158c45249db8c0e15524ebc16701ed03b608388e68117022c07641b7811606da4eac08b1801234e04588d29297022c4a549cf811627b24d5c08b139d23ee04588fa9347022c57749a181162e0a468c08b11a10d1e04583468567022c1594677811619da49fc08b1345168604585a0801b022c00642ab81160aaa007c08b001d24c604589da91ff022c47f491d8116275248bc08b122d210604588409237022c4ff4913811624fa472c08b12612306045891287eb022c1fa48998116246a04cc08b0131225604588c0912304c409c8499021d222603d824b142e00cc09c402b835e07cc015802708e507d604589d6817702ec06081f48e470aa4391873a910b15dc29f43d18116268201ac03507a11b26364868c87f714341fd851090ef2d7421f465f80322362045c08b0cbd215e0b38992908f07342ac481b8bd2168a400c16905460db20afc43b02bd1f9617682e68e17002438581a48f4f0bac16e478580ba07ba3a7c5c10d0918560708079026d022e30a894d01151c5e2e084bf0d0910ae13281e2884f170c33f44258cde19c41fe88e4880714c40c543e78292060204bc5bd0e8d022e213842b084a100c448808b0c6e18ec04b83e711121e9c14182bf16e6211a1f3c8890f4e225440083e7108e1adc44c881b0cce1974442841b8b92289a1f3c28316e5025e3d38427112a10ac21284031122022c31b863b0506215c3c2841b0d821ad44238899012e20044e5836d02c605441b28935175e0cf42e683e711cd025e2018891084a10ac045863b05761f9421388950c6e1ad444c86670d82211c48e85030f4e0a0c42b87850836272c1b68b09126a118c202813f0dba1bb43ae8097094e308c393442997461bb2213c08b08062244212842b0c7618dc35e86bb1112211c1418b730f4d0fbe26d831f0d19022e045865e87db11942a0408b8116206a1f3c4a7012f2214213842908fa11ea045c9ab01161854448840307da025c1f783e70e2e1f942c682eb10ee29044858801035a30d45e387c7173a2214073805d00fa1d3c0f78191049d2f1e0d6809701c20cb402e874f178e093261ac3ed07de0f9c16e832d0cba1f1c5ce888494830aec4858800923b198448e86b511311c5e30a867f0d02197444284a71112290444c86150d02101442b8785083616d438b87a69847165c27a86969483100c4488425085210ac35a863d0d560a0c52049ab811610a421589ab11321ab419a836702ce1e9a5eec1690db92e162578a25873e27424d5c503011619e41b0840311221094215868f0d8e18f4141890d10020aec3f288570f0a106c1b68b0902d205545c4408b88062244212842b108e022c3f282c50c7a1adc36086bd1132222444a86670e022f7249dc1af184522360d7802d04a911c60d689b48117157442387a7127622242018891084a10ac238888510360ba45c28801057e0c8431e8bcd0d7a22643a188950cc2185451385c70b6a022c0678a2505b9022e4238891084a100c2158801057e18f435e8895095e29c42ae885708362b0c4bb89ab01161c9c43b86510e6e161c1db89a511192e1644287a7186a0ba41f683ef07ce03643e3865b112a17245c24c35910a196c44a84af0b922f3a49dc891084a100c21586c10c7a24ec32fc65f112924ee36082bf100224ec4868898923b198448e4bf3833e28f25f1c39f0a8524ee214842b12752f762388884944b06cc0d5874e90630cec1b3461587da0fbc21483e7085619b43338615106124ee1a986aa8807224451283ed08062d4c2d6893b126a226249dc3ed07de10a41f3842b127619fa54dc29711cd289632f8a2494830cd41b24a2587de0f9c2f1493b8cda28ec418491d97ba226232fc65b1035185651d88988c2316b449a44718cba206a16fc66d059f16b433f40ed8cbe03b2138c57b0fd9091e2bd87d681db0c6c107893104e2091c51280ec848f27fc2ed825081db0c6c498820f189a21cc13883eb08e219e4123861101da0b3c0d5824b04a60a0c2d6841308121b1430a82df113e22b445a86650cce289c4538c3711bb05241b542df85be228c4b7836b029204e461b80cf115612bc5e742df8cce2a2444e896f06d6289c0a48c3711490b3e16782de8c2b21344298bf3109d0b3e18d81951046092c1678b5511b90b7e33c8be305be2d5441140ed869603b216fc84d188a213a076c20f063624c44d0824b035606341388a17048e002c14088d101d90b3e4ff8c4084e30c6c48e820f1262003c50d82cf04a216ac4ff82710cbe1852167c31b1262313416782df15361f6a46ec31b032a092c4d0881085bf0b7c167831b14360cd4238820f1536197c61c884c85bf0b3c48e800f0ba60c6c50d834b109d0b3e48e800f0ba616b418d8931189a286c1b088dd0fda0b3c18d820f0af60cd42388a410cbe) (q (ReplayFast.packedGroup 6 0x25f41d18681094e239c29785b50a7d00561b0868f0012025c45487ab03ae292c3a188610f12221c06980150972129c591401586c21a3c0048097139622a2004c0a70c623104412879902ce233c19d8009101e0c7418f836d0fe61ee411280d9120d0026620879902ce03cc62080a7032a18c44128c9d0fae0cd419d880f0f321de440c830501f600743dc811b0fe6059c5a0881301a6036c00a84ad08c2066c4a486d300120b5c6328656802b036c06981950fae0cd419d880f02361fcc18281090606059c40c88130ef21a3c00a882307f6205c6058aad03361b4a08dc30514120ae200ec16701b212c408d88f5003a32ca15cc10907ea0ae45374c9d98821e640b38c9d014d310662088cf0c62328a531ca630fa131060538631188132ce0b38015195532c617587ee9947196c3d84c4186760cd4651865b0f6231043f74caf8cb620ea651c65b0f62059c64ec0f703be0db2053c68f06c2029a648c1ab0ed52dee06d8ca296ef06bc3e041b7841606da053c09716ee029c5bd8335067632743188c4190760bac4b289810ff6033c06c81b10fa20c5c16e4a6381c21fea053c0971882327405383ed0c621fba1f6c29116e50816026858503d1029e0b38b3f067a0cfc10287ef0fba1f8c2578513014e298a102c167167e0fb41024a63895e199c5a085b111ce21de2da867c8b63171c33e43ed895e199c0b3833d067e289c5788aa11682144c1fe83ed15fe0cf419f86dd0ea221da1f6c5b114c508160b38b3f067a0cfc4368893040a12b42508b9911ce15ec1f64c41812e2dee4678c9c96ef18c44124b1582b2164a563cb1513512aee15981ee952703840084a738f6a1f5404580e10ed5004e0098b7e840b059c28980a702ce144c5908aa1067a0cfc19d80930dda1c644c080f706da2e8c54988c314e607741ee83f9040a119c32a865103152a4e0b3897b002929ce36e87511186013421f40978cb6025a364c465074a236407c40a7814e03da2d1c57d13f5091e1488a4c812f025c5a8881f02ce091c1b3836d0676203c18f831d0f721fcc06c84b111ea048414c801d1955091e40f8b5102ce2d0404b881910261de4123882316f63244539833506760cfc407830303f2005424f86c90b5a15cc49c85a2802b0cfc0b38b7b0a26262421d80f701e6005446c4a7386d60a8c5634247903e2d4404b81670c32091c3dc80d9136712c447a80f9003232aa123c81f16a2025c3eb8167048e205c1b383350676203c1818c4102120fec40b87d711be2084481846501e50fee159858d0a2610b41fd8a6f11be175c31d869184f2185a1fdc5d11365091e40f881910261de464a839f0af215044be85310a5e036c0698a92812f2d4440f816715761ee404b8c69185d025e0eb82f116a2207c0b38679048e025c2568691164a0fec4114691895a059c5a0881910261de419f833d1732239c1f6c9810a5e0fb21fdc81910261de45b2869107f60a2c14e88171042161c4a085e516ee1a6204bc74302ce2d040eb881910261de46308513192a205c5398c3f104607a45bd843b012d29ce0b38513085a1ee40eb8619119e0cd419d880f18de0b9c181830518d229fc0c881d302121fcc3e0809914de29cc11b82c0991f137c2eb868c8d230e7c64785410c961a6a1fdc69107f5308e36e8a7b0ea2308a656c2650a9932ae237851301f2029c59783c5087e014c372875095372ebc54d4ca9814603da653c4050b2e0bde25382f6994b22fc3e542c187ea0b045224ca3808603e2650c735074d025e36e8ca115162b0404b4ca18aea15dc46c48c391860a9a64fc3a308dd324625684310a252b1e5bd836b192213c456345a396de239c5ab852f0b45327631887b0960319343378b009937029407b4c998ce213b434d4c6b98d629ba64bc0cf05b929462ba85bf086a29424cdc561133532562bc89fa98c313c463044218846108434e4c6b863e31aa646c5ed191932465ab8b6f0d3131d634e869b0ce22d5a53ec33314f91dbe0d5876e985f0cc419987f2964711944a48540922b06ac48a46918a5a15842768903073e0e8c3488699151231d42f98b2302d20a5c1b546918cde1a446174c538342314a00bc01700a12c8e51e890307462c8c2e743fb8d361a74326866f0ce217e42f683fb02aa32425eec15517b90ec601883b09927199c5748b56992305a436e8b6f1522142c1fc846698d704246354c838152320a533c42314cd314e1d28540893301e409c8131007212646294c8f89e213b41cf854113f6192c29784ad0a0e1a64393836b03120a743764c8d8a9a192c5654c8b863a1fca644c3151015321e04d83f4990b0a443fa45658a5a15944f44c83815a14425a0c4ed168132063b085fc98ff05fc2a74c7d834e0aac0f74c0d83523032633c2dd0cb60c5463388a898f71b4438681c298f306a40d887de98ef06a40d8885e98eb1a645fa85f314f531ce32586910a992b663398ad898e3246c12a4c6f86060b9c60dc27518350fee1b583fb0a220a745554c6d8bae29ba635c4cf026531a6148836c98cf24344024b19867e2c62632c66f0e81318e03c885e93f70e7c4fd897698c305542864c5f98421cfc34b4c5d85d607340d4835e8d3f00a401b83d2809f0f2434f804e98b7202c19387d098b301d409c4c57801a003c3d04c5585921902629c40d09c130e661c8be69763) (ReplayFast.packedGroup 6 0x159c5f08661001200d42af8421019e034c06d87b9063e136c21c87f3013a249444a44398ef2204c59182990b7e0dac0a885730c2a17c436c86d3033614c429f4035866a2f845be8bd50f7200d421c87f30116046e5bb811a887300d40eb8bd50ae61de440c8813067a0cfc2b382990b7e185431685e50bda20840e6865f0ab2205c5358439033610a201acbd516fa19840048be10f72136c18f83350ae60c0c3bc8819067a159c30c836105e230fc3eb82e70376306c13a819103ce2f7c44a80990f822f24020806f102e04e424083bb089e00d25f0cb150acd2f5632d8b7c8abf159c5578a2d0ace198459184210012140c199855e8cbf03cc07a8bcb1852058c32f4bc9809a2f222f0c8950bc12f2607b8a8d0e1e288a5bec6190cc21092597c5bb117212e45e445678cc2159a4a4c01505b918c61d185bd0c61159e30c8566846f0fa411b402581ae009208dc65b023500ee2bc8be2802700ec009473f959a308a066c64701990cce333873e804b0e84012411b8666046a1fdc1d707f504ee18d8b2e813b0c6c09d4013813a004a1cac39512912d4e0458c1c800b075c0024b0b8c8631ca48ac315122911c61908470960f17645a943b188220ec2580c31919152b562df862c945f00ec01e8775053e26562c081e691ef189c31583fd0879159e5a8842482bb05741b6455f960e2652212cb0b084a2092217c45909e910962af8b0b11662f542b382eb15aa22bc0e68b150fa22c041b58151115e2c8c449886d0f1e0024212869b0d3a31d45be864d0bca2c5c1dc855901de21fc2b9842f07951096457889310da140c47b887f0afe28bc34c8627084a18aa517c57f0f1e17c45298a5701de28ba580c2830532202c0d6832d03de0b740208aa495ab157c1758b0b11662f542b380090a0617b45448ad50d3a20ec1b28367053205644058097160206b464b456783ae0024281833506760cf419f883b1962263c4578567131e22bc2f6889310da1e3c60882e7013206ec04d854d191a1bc437685350eb22e8c5184bd58f622c2e5f7882317de223c3c68b0b1487199c34c80090a060d9412f8a4296172fbc004833b107222fc3e78317161624344044ba1835a1e9a591c16305460daa563c6670d322c8c33f473f8cde19c439f49958d321a6c2f88a568e7f1934563455f8abe1cfc4598ba10fde2d54412833b10760cfc19e83350b020a7c449878f0012140c46b846306da2ab40a4870f12da202c2df899492db1f4418b808b1412298c52384d912d9265652c862d038a26540f34ba18f621cfe2af8bef0fda208c45f87cf10d2199c004890d10122c74585873f0d312cbe0458b2e8e7f199c2d8810713962c24253873e96170cd419d883901162ef45048a93124a004403c8be09597014c07b4a3785262e8a4fec4631742272a2afcbd5161615142af80090a061fbc3c7886d112622cc14f85ed0e8628dc560862b0c4e07040df83fd13fa19c43a087270da60b0459649fd87fa2a24565833f13fa14ec57384590912119a585c66717de1fb43c6888f10d22fd45854b4d969a0b725f0c89500cd16c625c85b09617199c33f89cb08c6041c2e384a716152f563d887af0a8a157c2f68795053e2e923b7c76f0f6d2f261cf8575179614f406980db12910b060a882c0808b0e7c4c183cd0a7a2f2c022853101a61c2a5c1c4db07cd2da60068b8296c3136c199868c9683321c5c746ef88c62c2437686ef0306061c0f24a2382a2288a546c29315192cbe09c807900212c8e30d836495370e3c1ca853c932b00ec0778b2f132904ee045813b0271297e02681e6948f2ef44c549fd8ad60a7c60c81e903822656023804d1329019e00684d90271009603381a3008a0092483c58d056623940e581f091cb16341598bd501311b560e381f08c632f24236461585322da21fdc195002a2f845fd4331832a325a197cab105ef0fcc4fe40a7833e2f8204bc3191911005600a801d835a06a40d8875a802b1f540d98c908013002400a881f003a22a43d58331012e029a00ec0090f56207c00a8097003a20144308789110e329418b8835139612e4253836516220b5e1438a9a812f0cec04b8834814f2a741b34015802a002440f890d02f50056004881f02f6002440f80150fd220143d580a710c21e2444386670d320b5c41a8b11139619fc1b28367094e291c054825f11850b5e00480150fd2207c40281ad117e32940458af50f4d029e0d68335067620d4175865b18ce22a445f896515e90056004881f002a029c00e8a5f10090b060b186ec803b0cbc196801c814f005452f8009103e2014053817b8cb622a2053c0090f56005440f8667194a22fc34c80a7106a272c5888b0908c6329c33f40a78bca1a3c1b086790d8e075c0458af502f6127c0538a0682f7022c1b08815036601e430a8139021205240bd836b017a30f412a844b0573174c61b40a7811616b42dd88a716960b0200ac009103e0cec41a8015012f0c6418b801d994a22a200ac009103e1eac00a865b00390056004881f067620d43d58015067e0cf458a819503ae1eac4308789110e1f2c0458af5149623943a1819907ea205404d86ed0daa2e8c22d8a7108d6127c1cd8139016e00e200ec8a9067e0cf440289cb08c62ebc25c82f6802b0d843478009012e22a43d58667067e0cf40eb88610f12221c525801516c2))) (q (q (ReplayFast.packedGroup 6 0x1f6436d81831322240c41b401383fa06dc41281b70cc2004c1b3815102b205241b280a903fa078433389cb126a1a6424f84a70972097c2cb87ff013a1de41ee41b78cc2004c1b3815102b20d9405481fd03c210940048503036e1e3c3e8886d062e08ac3f78b0905220fbc511880b01a6036c369808b0ff615ec0cc8531149e2f52115c1fd0cc2004c1b38159036e1f4418b878f02a20d9405484250012140c0eb822b10160a1c1f780cf19620c72115c7d1062e06b457c885507e6174c5f041b78cc2004c1b3815102b205241b280a9050607f40f080090cce272c49a8699093e129c25c85ad04be165c3ff8add019e034c06d8465062e04e40db822b121a10ca115c91500f21dac1c6872f0af62e9a0dbc90d03ae0c5c1418433002a24ec2f0824c8027004c1f388bf067e0cf400983e71396129c24f8661126a07f40f081b70292058c115809d0ef2204c36e85b88457058c19f833d07ce272c25c84a70cc224d433381fd03c2265c00441b780260f9c11589cb093e0cd433081fd03c2109400484290842033c3dc8a470fe62ef40db807b141a29ba1f3c1fd104908ae009833f0cc207f40f089cb094e12e41158baf07ce058c3bc8813171d0f9e4e584b9094e19840fe81e106da2cfc1eec81305ad08ae3308935139612e4253849f0cce004c19e833f03fa07840048503045605240b18933013b033c3dc809d0fe508ae49a85ad00260db414187b9148e1fcc0458bc880270cd433081fd03c2004c58a81d704561f44658833312ca298a199c317063b2ff416e422b921a2c5433081fd03c2004c19e833f066a0024523822b0292058c18e89cb094e12e41998ba1019e0f9a199c107086508ae33081fd03c2004c0eb833d067e00d41b68b3f1936230a0f0caf10cce224a009c1e1121a0784214836302c60cf419f82f3162a19840fe80090a0600d43c7886d0fde288c1608733002603bc5d1857b0525004e04987670e2a19841998a570d2e004c1ee8b170bf6194422d856f0a7225744d286d0802708ac00980f4845715ec0cf822b03c6061448c4429867a0cfc0fe836d167e31a414b87ef0fc61f744e5871b1269078619a8b1503fa198400481e102920c743338af10cc200240fe82f3162a0cd40f08149063a272c25c84a7093e199c1b18a470dde033c06980db01de11845188429007a15ec0f34a318f6a1f545de8a0d027201ec56b46ef8cc200240fe8b15066a07840a4831d139612e425389350cce1bbc19e833f132f140c499caaf0ffe1bc42cb875914621a5a18ec96d101507863308b15066a1bbc0fe842506da0a0c18e866715e20782377c09b08c6197e3da83f50fa9078633081fd084a2c5419a836d050603cc18e89cb08ca12e425380db01a62cfc19e833f006a230c07b81df83be07842afc3950a8110a619f86610af60e54377431d948e1f444058a0d063910864e584b90cc20db407c80a5145a0cf419f80090a060ccc4cb83e7820e1ffa18ecad10cbd07f633080090a0600d418e865b1266203c19d8673162210841b283670d321de4409855f0152097c1f381fd085124ce32d831d166507f616981fd12650fbe2108a2d07cd0c7633080090cb60c7458a8b6106ca0d9c054814902a230643f982870d761084281877910261ee41f384db063e0fbc0678c250bae31aa5b0cb150cb61984004803516c10c7632d831d03ae198400480350442157c01a815901b20d9c1b68b3f01f20cfc19e80a51032230a1f3c6610666295c34d431d8cc2002401a845f063a0f9c110865b0abe2cce55b880e87cf19e459983e70f6a1f6426d833b128a06021f3c67907ce0cec5a4836717061eda1f3c6790f761fd426d83e718d12cce0ac8ab706da32143ec431d8cb61f5c18e865b183a2ccc1b24c1d8cc2002401a865b183a2d8619a8b60983b0c7432d87d702b20db4599c2910fe50c7632d8661001200d4110855f063a196c330800902b203641b3833518321aec2ec868d093e2ccc1824c19806a208a603c05b01853006175890684ef09dc04c4ba796ce0e542a08ba70a7921560458a6313161334084885497c3022c4c58ad10ff6084c03c825290ab04dc03988c08bc3082c2f0885497ab01e40d98c70979324ec3e0455f8abe208a0dbc09d026e2254084891b036d2df63bf87269487290c3d44ac78cc22b1a2afc6bb0f72157c3f94b67894e2d9a521cb5114852dde2c6863e9683158c1138a94948719845a087710f4a290c3d84b6190461ee435d84db063e0fbc5de8c2518d92d065a887a9180e0cec3b8879f0f4a1e6c3d887970cce22fc33f8a770f26171c2da8b40966703ec08e49a5876e2692591c3a91801291e46e87b906361fca46ec317062a1eda423c935139610142448b328b7317342dc87468ed31bac3a484408ddf1bbc32b471383762f7a32fcbbd148e2c1c4b0461f8b8e2e3a1e4c53b0791187614e815c8acf1364006455f8bb22d8221cc65d0f5110be01f803d0a9d0dae3898768808b171c29e4035887200d45ea8567102620643bc880f0ce61984004850315ca1a6c5918ab70abe01140a882c10dba2e8c3ae842f10cd011622f86190ace2df433c8bd5006a10e43308009101e2adc3dc84db0cbe075c33986990bca2a24410877910260dac14c861b0c3e18740228847102d197e61f88dd030110e601a8bd50676203a01acbd516fa) (ReplayFast.packedGroup 6 0x5ec0b3865b0fa20c5c5de82310fde0db4148880b160e2f5455c423185d60cca08ec009000608c441288190ef2207c357816715de026c1b6825d023908c6001898102f5085e3018c8f14dd020e5e3891e800700240018083104d047609d89508107000c08e881f143e000c08e881f1032020a09dc13d01e50476001811d10460cd427e86ad0bca085c0018823066a0a0c12e8299187e1fcc2a387b902760ce44078a4707ea28240458bbd02de01cc53787c1089221ba09dc00310261de440c808e823b0cd450740918292001202fc91b0c79004e44a84d91199000e00983350012000c41e83370672002441e866d10e2225c3c8808f116a29dc34084b90122203441e866d0cfe16b4340849f0ab61f4c22f811d06da052400287f10576017a08ec83d0ab61f4c336867f0b5a21c444b87910506017c11887f080bf0cb4175896512761db2001c013066a047433683370672000c02f8701110e21843c4808f114d017e336845f0ab629dc340867f093e12bc25c85ad110e21843c48091100a04ec1b68149000a1fa415d805e82771e2443088870506017c11887e880bf2c6c40287cb03ae0bac4b2893b15ea017a001c00302c605640a48a0f0cda253422f888f0f1a21a43e786dd14ee1a0433f849f0b7200144048b1d02761fb2001c00306d904ee1758965035a2a4c16e4003941e19b42ad86810cfe12e459f8003129a223a001c5ad02760a8c047897b0c42188c375839100060e3c36f83c7159504ee53b828310d21f3c16b8b1d02761fb4118c29d045504ee40481d705d6259449d8a9300bd0476009882f023a20d4041c16716e6097404181451751020e25780090692020c395411d866a004c09d811d04d209745078839042f15cc5d2413b80260cd409e85470f76247c27e86b50d5a20e44bd87d913220bac4b28bf90132184c5a788ef06da264c2d285a900de0a0c12787f4823b004c417877b066a00244a8809b01da20e4415882f0ef6023a076c6b5148102465d782d71652239a047ca77171602744738b351651021e1598c0680cf13644b4401380260cd4033888702ce2c82033c009112e0f841ef83d90122023c0438423083a13f448f86ad0d6a223c076843300ce249c3e280fb02b2036425e811c80cf0c5c5de830304f216a404c8895143601cc23a80670e8903b614c85c30c5102e618286a900eb126c0864069842a085c00788950132136462c405f802a1e9c3b5401b8bb62f52009c3350012004c0a4815902ce006c46e830300d20cd40048013029205640b3801b06c6058c0a882f30462254412b8269029205640b3800904622374181816305e6117c1b0805f153a1efc3db821309fa247c51d86b50f9e184c53b8b8b013a264439387b50e9616045c9804d11ed017e46e83030cf22ef402f8a1b07ea01cc03a8af5102a04e40d989f5093202e4522407591ba2ef450d83030426247c03a86b5174a2a4c0088567027501d646e84fd123e28ec35a8613132209c42c089d914e628c202fc80501da186427e86ad01320a9c2d4895305ce297400582eb09b2112403a82cb0a46030c240805e8463237418187770ee61e2450d821307ea2ef4397807301c2019a00dc01306c6059c0b1815102b20bcc19a800904660c5c18e87bf0ee6170c4a8826114ee2ebc118801a8467004c1b1816302b20cd4004830303f20e344388232871b0cd418181f900260d8c0b3816302b205241c68a9d0f7e247c35a87cf14ee2ebc11885c300371d1c374801a871b0cd418181f9071a2184119ca77175e08c4119438d977a0c0c0fc822109fa1ab413c85a912a6003c04c83f709b201d409c80cf145a29dc5d782338e8e1ba42e4801a846312e4119422d81c21db2034c8ab101a1f4c50d8213177a08ec3b684d900f6299200dc231045a006c03442a78b522ac2009c547002508ce2e6868480270a9c1b6801300120a6414b823305f317243424233975e29dc179833509720be404480f3097212bc53b80d301b62ebc18e838d121619ec119438d90c221c4507886884671d0436786d30dce01a4119431d862e1f4c3e78a0f0f9508ce18181f9033608ca17cc34912a22df439440138a8e004c153c25d06d908ae53b810703fa239a0efc5c70d09004e00980f2830729dc497818b118d020e53b86810d0a2744550866908021b5a009c33500260224041814501b6034c004836d01ee2ea40fe818314ee23740ef89d10d0224bc55086850cd20f943a083030e421b4c0fc822b0c320a7c431422b854e14ec0ee840283bf033c24f846503be23743da865f0fd205bc5184183830607f625c81b7874627420c1c0cf14ee060c0db85bb08ca1a120dbc3950b7615cc29e418391ba2e84076c80d100a283c404401380260bcc0048b3f12a1027625c874e8027326c1b6400981da198404e836702a205641b280a9002607f40f080090a061e3c41d886d0ce61a6434d825f07de288c16080d301b61b4c37d82d309260be2076c661013a0d9c0a8814906ca02a400981fd03c200d422f8667139624d434c849f094e12e412f8597000a243446182a70efe2fa204ec0130676203c0fe8013067620ec4e584b9094e22fc415877b067a0cfc33081e1013a10840b180ec813b004c19d81fd1076272c25c84a70cce20ac3bd833d067e0cd433081e101a6036c2328461020e0e544fe87470cae)) (q (ReplayFast.packedGroup 6 0x6ec60d8a8f0a99168e2be87430b462a1406981368ae315c452f461f862e1ef22f0c2a1051a239a2e6c5c30d0916e633488768b531cd43a6459f860601bc3534567891e1f222afc4510c7d151e19d85398cce19844de869906ca24d430d884689cb197452144998cba1e621a6c34d182d124e255836506ce053459a447584260f44128446186362344105873c889315cc6194433895e10e2214c32d17a9109645180030f6510862e483f58cda1a0a08dc29502350fbe5ef897515110c2e34b869d04ba2dba120c30b04820c121f3c1c718f90f860b384b713962dcc12e8b3f137223542898b21028a02b44a843df81a203e21eec6670c3a12ac30f867e87b321443fb859910510f262e4895487231a04342866d17550e3617482e686c706d4019802f064e04c209ec13d01ed0d260018851019e03644d887d0863f108c60f85fc811f000c1b0880311420d24047889b0d9620740b3800311420d8c175835913220b9c44e8c770376198c60088790ada0c7c07b852d150e0f0c29e408f8d6a000c40e84fd1006227c2e182eb17f219fc336883306b228ec4c889650c26254c1f9808e8693000c40e80031142200c175834906c720cc336831f0cfd0d261ac86a90d4e0b9c27f82a7011d0cce2e9800c863f1724450426b8e8219ac5cd424f8cb622da09bc4ad094211942af413387720f22076c04101e902764ae887e80d323942ef4055826e02cc0994013893e2f3a004c055035e00e2001c0090026085c004801310e2225c3c888b7000601a445a40038026002445b86190012004c00187f110e2225c3c8833311620d2446f8880800700240098871112e1e44001836706ca118c0a8828b0455023e4e98303062e0432043c485142d0216457865b1041004e0018013010a021c41188250ae60d9c1b2814902b2059c14c87b9103e136c61784fd0d62149c627868d085a27da043c0870026093c40f4087810a004c27e86b51766182c04c8825162a1ee444a84db1199019e22880868027000c32d8085002622cc5aa87ef19622fe404c836706ca05240ac816705060a643e888a910160cb403981ad05ba092c12a8a630b4e177c10780668027196c0428013049e22a2009c6b509fa2ecc07685eb0c16114c58a87d102de004c6288526810b0214047824f114e2184443878900d1023e04284fd013a09ac49e8c45063e25342dd864b153614f41cf808e863f21a4447834910f909ae456888b0f162194034409d8006198c296856104d60544217836514ee0c7c2dd809d15022a6c59a431f8cc61584296842f10d2223c19940858c320c7c1278861110e1e2419988a5069221ec04289ba8693093c001839f0af229dc4e884b906ce041c0b187410d9e1ccc3a483b908820f1a199c0030cc614b42b0826b02a2058c1b28bc304550c7e35a891f06b22ecc30584fd0bd602642a3826b0292233424f890910590c762dd868485e711444b342d78132247430786a681db247407642cb895a327a135c00306cd07ee0fd826a831726b42a6859f03150a3e228809880d3000c034408f80060d9c0a8836510ea1e0c43e828f011d0b060cc86d085470d64173429397462b8a127c003119d08ce01680e880cf0fa4033406986ce0d940a8809d14ee2cd2001c0690012000c118c8b7042f196c41341978876144a08ec18f00e60262037c5a904f2184a034c00900de01a419c8337066a248432d88190ef2204c40f8167032e25ec40086dd0ae61d7408e84a1152213dc5c085af0d922b8208ec9890a1a13dc08e8ac2832f0cd4490881f02ce1de440c8339066e208c357890f15de1aa43538821013613ac27f86030dba29bc3a883f706da238c288850d0f7210fc24f8a7d16821fca0bcc45908d1047607b80db11b1046e2bb819f03c5025e0cb81bf1309020e3e884d9115101be001882500d20ce419b82f3066a0d84037850302ce025c30c86cb01061a9a04bc2f3066e0ce403781670a06000c19a845f06c2025c3f7836d0522202c08e832d023504760bc84e50301046e00187ef1166224c3c78339066e0a7414886ed10161fbc436878f0af603cc5d1817d14b21fec2d68bd4812f22cc449878f03ae26441758bf9013222bc5fe809b18020db443f8b41118501be001886d11261e3c19a845f1152247c27e8bc70d6a1ab42f2806f010605240ac816306c60b043e886eb065a1d2440580970fde06042c0849f0a7229c447b86d1009a0a4a04bc99105d622bc173866317ed020e4bd87ef196226444b28bf90132184c3fd8bfd0b5216944c9836d10160a0c038824e80df0cd400188a909fa1ab42f2891f178e21b4449878f010605240ac816306c60b04375874900de1fbc2c088f7009a28dc4ae406f8fa20bac4b28bf90ff6298c04c806f1121020e4bd87ef196203cc5fe8c9680d3020c001833500d220944078921103e059c4bd87d710ae2c043f98a1b162a046c3dc4069800632bc04180690cb6000c19a88a902ce047442b8096823b0c0c30c83610d9625ec35387ef0b5209e44c8861280d3000c19a891f09fa1ac43568069012e0c5c14c88e10fa101a630c83030b5209e430989910fde25ec0a4815912da1f444a982a7177a0b9c16c806881070cd40018083023a05ee459865b10450476001811d16c620ea08ec003066a047406780d902f620943dc86af063e2ef410b86a682f7) (ReplayFast.packedGroup 6 0x22b433e8627094e06243298a69163d23de0ca8c0d149625621bfc37f1152229c40285c30f56238c44d88ef81b212f45e748e38cba207a1bfc8e3103e1f2c57a881f11b2207c3d5800306fe212a471c8a711c61fa44028295103e160445485c3110e2184313865d1136067c3298565115a256c0c485ff094e29a43b048e3914e22a440f88050b861eac33c89350cfe22ac33688350cba023c29b884a91c315cc33f864b0a7a14fc342871710b6008c25e8ca091bf15cc12c400b801626d432e80e891bb01bc35648d98cba226a197c32f0dd521064688840919f073417689c112621faa466c2690bf922ee30386a6916312f434248af897a2f92454c8a90cb6207a456c581033e16fc2a183a3052a1604316819f0f122184330803b03c607a4553854314b22edc32583a5153e10f409f874d0dc61b4c59680508ab307342ac40e7902a3034073426d85da09b2452c6010b5522762c486bd058a17443008638912b084c375488b835e069c40a4881867205341b3486f90de212a43bc899060909b6189834b0606021c5f3826d12951c4e17387130fd521be00187aa8e7b074439e89e105cd21961c2826f1295218e107808b17a121561e8824a909b12bc34244078e86115c53888c6846f16ec44f41278636101c2098079024e0f4444482550602082c11b8098908f13c409f850c906f1e84417c00310be19743e0482d852a189a415c4eb0d411cbe30583550d551bbe25785bb0e5e193433e45458a8a1bba1e4c54507911a462a2869080d31514034406f8a8a01ba310c5450c41167e2a2859e810b276c04248218a8a2a8a16bc2d70109206e4c88084900f1514637480198ba02123f5c98f01091f8e2a289ec8fbb2ec404247d9929e02123e6c90101091f164a180848f5b151460d47a791be02123c5c9c3010915662ac80848f032f14042477f939e02123bdc94101091dae53f80848e9f27e40424745956a021239ec96b0109074e0e980848393072404241d183a202121ddc3bb0109182630480848c1f183c042460d8c1a0212300c601010907360e680848b131624042458b8b1602122c8c5450b21161e2c3808483ab15140ea46138a8a184a2aac5550109155e2ab80848aa7154c04246078c0e021230bc5450c2d163e2a2858e877b15141de473991760212397c4af11711cae18688f888af129c0bc440b8816115a394c1e3014a0792390c5730c551c760b28ca88e37000c521436b86d617fa380c07513a5109e33684268ddf09fc30b46eb86960c0a364c43b054218b2318c4ad0c611a76257831c8cf716ec5e7465f83ea0e020a7c4b1029d0c2e5ab830b0c4d048e09184608a6f0d2c29b4085810a2082210c38507160b2444c43c988a202542c6863f17b60bca17bc8d108c2082c092825085b719ac251867c8437170c52a41b1897a280a073c0e705b9053e0a7850c810f07d41c5408587920ba404286c9010e2d6c3c081b10cf61faa043c3c905d21b241c68085010e1fac10d81cf01320b6c3e6832302da24fc34e42db810a1b241e4838d010e306c10d865f106e002c174865d113a044425e80e905ba0c8421088068437021c1e486c9071a306c042865d113a075413e82db043620dc186830285b70f2417487cd122226c210dc66d097a272c4a688b1115a1adc353408787920ba4364838d010a196c32e896503961e0437782db1222038401686eb00d302640fa838102e625940dc830305ee043403a821b07d2021c03482548ddf0f241748085136226d43e6830d0dd71bac41b46c9810a197444e83c905d20d2c41b86c90dde26c42ad87cc8ddf0f24042835311620d2c41b866d12de0cd43808a210ddd1c061e4834b106e1bac04246ef85b60f2437787eb03ea1b24498865d05d21f3448888fb038e07c40f7805b010e1b042c746ef8d9202141e4835311620d2c41b866d12de24c419a87ad0cba2274174888b10ca1e2c2bd8743137a156c2d887cd136205b40678911000a2c0c0be849f14e216e446346c9810a0f241a588370cda24c432e889d0d921fac2ad87cd02da284c00246eb8cba156c44e46e98b922e5a36fc3e116b11b260d481b10f010f261e4865d113919ee33d869d900e1a0e2bd82588cf706cc0d587808cbf0c0c18688208a6f0bb44b2443f838e064a215c31b08c204d21e4c84d00061eb212cc19f079106762dd85750a79060e0c1885107662124257877d108a20fc3ce8a270c9a19a43358bcf14e2119c06d857b0339060e42881830b921fda0c1c851076621245c288510b7621442da82590b8e060a12cc57b076621240d083a50f3a06f606d897c830710ac347822107662124428877d108a20fc3ce84af0af629c45d385370a7617bc0c181bd055207a412c843f15561d2456186eb01de2ce212cc51302a6197a0dec71d0e421bac39c8153166d060e2578a71037a096412d81828cbf142c28980ef15862eb20dec5ef14e2078c0f481bd118e1b4c561874d01de2cda215c85107662124257877d108a20fc42986610cce1e74538857b0e8616c42dc85bb08222e9c29d85ef0cbe062434c825d0855197e257873f14f6054c5d445ef82ca011c28980ad03d110462d8839f174d0ece32e881083ff19cc0ff881a806300c420883b282bb2e2c255871711ce2cd40ae43ab87562c8a2a8c5ef03821542314c2a103cd188e0248afc8c43))))) (q (q (q (ReplayFast.packedGroup 6 0xd8e1dd848108f5069e0d387891106103420786370c8218241b18875090214ac4e3852090331fa440ac44d0b0e08fe1dd8481079d078627e847a834f1b2c0d387e9047e18140f047e98d961e2444183471125069e36588930f12220c3218661112e069c257867d047e1adc2dd888e847f1e2411f41a78cc2225c3c488830c0a069a3f1c78906c6220a0f0c1e1112d1dee2c3877a825b158409644238d96224c211841d0b7615cc31247cb8b0e113423a84f907761dac1d583ce825b14b409647ab888e134429047a588a6245a3c4c65d10311e061dd8bb88e5f149405f85208bd713f42f5472d89ae1a32395c44d0c811c162d0817312261bf649883828d97196c40c463f82e6026448986090c7d0c2e540830a8317001c0c546c78b762382361c03d18f51b061a788408aa315ac2a8408785da021a35fc6b70e5d140e28186c28d77140c36344858a0612120bbc50302ed138e28184e289c3140c27045298a061b2a22ac50308a914062818500806b14a401a45238a4600d2293c5270069149629280348a43148401a452b8a5600d20b9c173006913e627c8034899b133401a44cb899600d2264c4c9006911f623e80348a3f147c01a4481890200d228ec51d0069114e22980348a2f145c01a444f889e00d2226c44d0069146628c80348a2b145401a44fb89f600d227ec4fd0069111e223803489a3134401a44d989b200d226bc4d700691ad635a803489ab135401a416f82de00d226dc4db00691ae6360803489a7134c01a46b18d7600d2310c6b10069181635c803482e305c401a44838d7e00d223ac483006911b6300894686ff0eec2ab4363883e107415cc57905710d1e2578acc864f161402683ca85730e7c1e341a7834e211211fc7a5108a000c44141a780061e92096c41f0846152a073cbed113d00d6471803480d7082404c4035913621bc454889b006a1f2c25e806b114e19ec06c87aa806b04b441a837f01ce1c14096883506fe00d4455830f069e286c40a807901ce08fc1058213036222a433c8239034e07b44fa423f861e21520d8c30f11a20f445df40e7825a20d401a88ab06fe0c3c1a78a1b102a039c11f887281cf0dfc01983d1036601e418780e705ee04e41b18127068d069e1bf8079061e04e421580270212026450e8c36806b207c0d3806b114e226c01a82e91095069e454889b00d6229c34786790d8604b441a837f006a212c0d381b10f95069e1878c38825b01ac4538a0b115101ae0d38835025a01ac44d87ab0006212c3e588a901ce1fa444388610f120ae40a488d1064e22ac5bd80f30cda16c42bd80d3174e11944e5441196f625c40698410864f000c42586b70f010ae644d837f044201ac3d580031096258c15f832711561adc5b841a791361eac00182b8825b207c07387e9034e22ac44d87ab00060ae4425806b0f960c9c46883510ade198c1bf82bf0a5a04b42e9820d0c0a1884140412d86fe088417487cb11a20d444b1846d00f204b416e81ab102911b61bf8c4b12be0b9a193c89b0f56000c45482b906fe0884035884b12c60afc3e580e70fd219e4002849f139a207c50385ad05d20e041a8811c85730dfc110806b1096258c15f87cb115219e40458327103e2bd415c846d026204e408484e088db0dfc04586fc868f0dfc098847518850ae61bf808b0bb62d2c4b041a791361eac1bf822100d6000c4258963057e1f2c35b89d50006212c174881e833b11a4328845708de16e41cf84070e4e06fc39b872c80d7226c40f87ab00d6065445484bd01b20dfc001884b06420afc0d3806304aa16b45e7406b915212f406c819d0aba000c42580e70fd20dfc110888710c225f41d183a5034e256c0ab84570b6a2acc03541a79152272c45586b706fe0c8409081490b410676001884b1152272c45586b706fe0afc07387e9110e21843c48a4b033a181c3a78abd185a0ae20cec6630a5a11bc5e784010b5a16d42038639037e28a2076c39f08da19440ce40e7915203b445380e7141620d2076c37f11161f8c42580ed05de207a076c72b012a069c3f1884b0d6e039c076837f056e207c19083470016087e059821e8e57069c3f1884b140a0262308c2b70642232a0d3c8ab01da1f2c45488e3117e226a073c37f0fc6212c15b830f01ce069c1078c31049a22ac30888a881cf1f8c425837f061e03b43e582b7115219e440f81ad08e20bbc07380cf11360d3425e872b07160e041a786c311ca25dc43d472b8fc6212c1bf82b7061e207c17781ad069a026445480ed0f96039c44d84bd0cf202dc059890504aa092c2d68213140e22ac395834f0706043431983e90bbd10fe5fc8098864f0dfc19382f708c2176c2e98c4281db1eac1bf87e31096044440f8471019e2bd421f819101da23ca21fc37f0fc6212c0d68471022210fc57a480585da0e023f1c7e30f55015602a88c08b3f0d642cf47e38fc6207a1bfc81f0f560dfc42587e3800623621bfc8051152172447c837f17e61fa21bfc8f9103e0ba445488050b92238c44d837f0fc628f443d8195120d23e61bf881f11f216240e68c0d178123e645488050d061fa2420c6b7140a210405c48f7835207242c48bc0810b072404248ad83a22c4a1bfc81f06fe23622d4c3f9074e16a421e437f86fe207c60687e9103e229c2b988a9100a170c1bf88f7032a221c430829517e6) (q (ReplayFast.packedGroup 6 0x9da10fc21f11d90f761f483f30bbd087e03188c51065002e15d81ad06421684308800b12620d4410f40f5865a0ba407a42418776277a031c06300ee2122094c4810a4101de1a5831505d20f441c1406380ee228c03188ed046e24d2031c8ed00ee228c18a878710ba199c52180630fce03ec3e4808b00aa127c33e85ad17aa217a07dc3dd130d018e18a81ad057610343e481590252261c12a833500c6090407d8ba1019e0462206c667062a015424f867d0b5a24ec045885e825316b42ec8935114101de4e4807709fa228c47684eb02520f8418a833506090f8633089bc80ef23b4206807709d6228c4248661137a1ea40b383e10a1a1f2424f8054881b04a418a81b887db05cc04c412980ee23b427588a30252199c129c661066a1a6a094c49b0a0223b409484eb062a0fb404c840d1092228c18a8ba10cc2290c3c3885d0fce26f41ee87c904a60152206c3d102e60e1a1f6c315182d04a60948055021901de60186a300ed084e2dd867d0c96221203bc315143601dc0d9885e80ef0c54182849b0606084c20b820b013201dc50d810d10be015424783ed081a28021f6c31500aa104c42f81b304a90f6e244867107b60444521885b0eaa0fb4263485b852215ec3308787033e1a6c61081e9067e107c0238a4290ab196c450484b8b9228f2422c913070521062f2893108a618f2395c913061a2f9a207c58d0e550cce27e86a886371b7c3d441f380b607ca02ac08b0636123c02a884110be06cc03c8333108a0954125840f041624a405b8098908b23fc60b894a86670c6c20b8859141a23fc125401b80360ccc5ea48418116318c09c4835958e227a1eec10707b90156084805484a713642668252903f196c40e48198c1218ea400c44d0c7d0f5619181710b4108fe226858709020eec31f823f0a560f544ee8bd28c7f1ae431f47cb87761f2c5dc47ff904e1fde32e88a28e6b0e9c370c735080d014e37080528de71bcc1d34253862e105c24f808b10b23054417812b0366094c3fb85ad140e228a3fbc32d173909ae36983e6825b04b41354411825a10420cec12d03391b1e09686c68fd304b456d45e1825a17823f1c12d1555168e09685a282bb04b40ae4493825a124a1eec12d07b9062e096818a826f04b409b4789825a2e9a3b4c12d118d08ae096822a8e8f04b43b44741825a2e3a396c12d165d1c9e09688c2872b04b41ca4703825a2f721a2c12d0689033609680cc854b04b415246ff825a2e2237ac12d18111bc60968a908ddb04b45bc46dd825a2dfa36cc12d0de91b5e0968ae68d9f04b454546cb825a2ab233bc12d11cd191e0968b26898304b42604631825a29a22fbc12d0ffd0f9609683e48beb04b4367458f825a1b5a2b8c12d0e4d113e0968746884704b436e441f825a1bc220ec12d0dd9024e0968092880f04b43a043e7825a1b620eac12d10b506360c681d48727111c2954363951220221afc4830e590d260b9893085b30a542c1879883f329b40e4c00f001a20da0b5c12d0af612bc4d485b90b62101a097c08b11a60e0449880730496084420e40f5934201ae1e8838a802703841a3832d025e1f7c0d5806b0fb60b6432d88510306033c00986470cc2198c2358853073e13f41b18842802704b4067879d08ae15ec3a1877d107e022c414866d02fa2bcc009808d04ae03d40dd81d10a5a09145e1854d0ae217d41c985f681eb05f441f879d0efa0444067835f013213f40b780f501e601340b588430e06120422786d30a46127c5384013825a033c3ce81110efa022c4148af30cda004c0c9835f03f2082404c84fd02de03d4079804d0dfe210c5678481089e19545c885228027022c0c881cf013201cc0b782530b5a117c0098004810b06ac1968a2b0ced01ae0978347010a16b407087df03560cb432d88510b7623c412a824d00e601aa042c12f068e03843ef80cf0cb62144042808b105219b40eb817d107e1df42b98349065a021430c808b0356072450c819304120bac04c82ab07ce047403980b7083b177c1f4841313310216045882910a219b40eb884f010a20040be883f0efa1072042c08b105219b40eb817d107e1df4042841d8ac20d262968663147a2f2c12280230e1504be1a38003194604bc2d6800301c21e8404588c50f3504be1a482ab0006117c3ca8349050603843d0808b03560cb41b2836d066a0524002812f04a6064416c82e68693000c07087a1011606ac196824d0412084408e43478f2e000c3fb401186a607d400841f7895e28d2008c12d083a15841c681bb038e0bbc5fc8663068e1acc1a484af15421a7429685b90132153c3d7801117f607dc2c783bf076e1cdc1fd8457179e11bc200872687f7033c06c89b10f9d0d26096841d0ac20e340dd81c705de2fe4331886d0f6222cc04c8bd90a5a0fec3fd85e70a9e0d240fb8ac30b1e0efc1db87370c621c9a1a3c2ef0c221aa41c48383134613ac0a48325061a0d1c3e884b10a1910761778bf90d6e0b145e6861113460c9418683470f622ff43e888e5181e21fa1a3c4af07210ae622781730069069e17581a9038e259449881f500b607ba096c1a70cc604b20d3c1a70846223a0d3c7891106107c20e81a7057221d20d3c1a70f12220c3658893068e11320d3c1a70fc6206443a41a78fd2069c2c387e310e9069e3c481a7075e2f4c24083bb07a9) (ReplayFast.packedGroup 6 0x117c1a387f90eee196c405872b05ba033c17382730f6e03843cb875b12ca07440e787d50cc615bc40388d10fea0014336849f0b620672139c65b10161cac16e80cf0bf612f413988bf101909ce2fd834704e61adc33d88088e570d1c32d880b0bf60c343fa866d0e03236c49646c18ac2112a2fdc5fb0fe5112e0e6858b08951afe423873f0bf21b62351c40107fa0f32343c1cd0fc9193e30283328adb2fe40fa856c8c531adc35f83ed0a4d187e2a5854f04ce070a1a3c7f3068e17ee32e880286ff07442c3837e88ff11fc23945df8d6a0cca2e0c6b51175167e0ec86268adb18142b645978d7215b61f68388854724c41b982a289eb0bb421f406792620ddc03344c788fa11ea249c68704a9123e280847a88c30c9407f4037806e2ffa225c2ed126207d44df442b88a21a7a17dc4fb0996149a17ac2f50c9e0bea214c3b50a9d01d61ac8303060a01d446e41e188fa0782204c47d08e50bde1ac8bbc847b11d4226852a84771ccc203422d8cba1f9a108c211061a187a108ca3f105107b63ce82ef0f2902ae055850c8143165c2fd409f813e028428840ab8156142a07fc2ed090603fc10841b185da0b140d886b9070506c635c80fe82630bb40e689ae824f16e452c867d0c9614f462983a30ed1048e1878895061e049c1e88131024606c411d8109085601cc43b41b1811601ec3b680331112009c12a820b0812030c04c4131824e022c5a98461024a06c43b681b3104d049e093841303da08ea093c127061e0f4411641278696049c1878307047a04c2093c109024e08ea098c30f07a20bdc09841278116049c3b64131811604c4019876c845b022c59d825483df068453a40b1808e18a2005c7b30016000c3fb400b85d6214c00583230cb623ec4d588b7107a10a44d8822d12ca071c21f837503de02c44cf88c48853214c00589ab107a196c45b81ad0b322032005c8530cb622dc00582eb06961fac186865d0a6e0b9c0e588bd0eda01a401682dc8017214c3e9883d137219b450588b50d72002c214443f9262278c04c4429901a22bc3fb44178d7228ca202c5cb0b6e1012206c579073e14f4614854315c21944298801f01aa119c36d84a90976113a185c58906150376233846f08b2116c06e89e5080b066c3b443db8ae232021e4c06310390c6e0b7809881cf127c002408585d21caa031c063100623b433c80851092243445187a9011e1a0c3f3408591da018c4018085121a228a042c8ed01ce021403189130c0e200c33c86830fce16243a78c2d0f9a178a18cc30d0d810c2e30082cd839a155208ec7e30a25039e07380631006067c425885481cf02143f380e7059a0c2c42482ef1472268c5e68bf90cb61f24186809911420474419430b81ce1f9c3d480630cb6023a166c7e705660212151c2c70791091e031880305460ba417588490fce1ea402682468547018c40188ed0b92243433f8685114619b4419835918060a8c19982a7096e0c0c18b87c881cf228c4768063121a200a05ec4fd02e61afc04c4085810a20cc031831901ce0d2c1748be7070a02f40fa82cd04de0b9a073c0851066227c2b98063100616fc3c3885d1092039c18d87e70c5a189c2f28c031146198452181eb121a2d944ce893902ce10c434a833f0f920c2c1ed850c8637018c18c80851066200c18d88a3121a215218dc3590b3e206a18cc0851066227c031880306320c5c18688a11092237c3f3831b066a0d6441a88a28637227c40d8bef1146300c354806f0e010b5e48b81f502e60e2a07fc93102e6021a07ec0fd01fe1da20f5c57303d5087e177821183ea0e0a0f5c5bf033e0a540f485430c5a2edc00c83c50b51021644f80631006109c476406391da087c0318833010a0c8407a82e90f9201ac11b82bf070624c408ec9b902e50216424831b065a021433c821f0b5a018c419823703d6181c45d891b05ae017c1ae80b50896114c05f811d04a20fcc10884e1091e04e218dc7c9043e08dc0428063106619b410f85ad03d6181c35289b709f6017c2298447082e24743ec41eb90ba151c4514091835a0bac0e68589057607c2042c21f0b5a02143f381ad03d608dc15d82551742223418d80e905d606b42478073038e1e12042c063106619b410f85ad01221a0424f8405081a02143e4440d843e018c24988328637018c419866d043e1e1c42e831b0fce2c3c3408405081a1f24440861d095610fa206c06310660c6c3f3821f0cda1a042028091093e16b4042c5b5010a10a442f408590662c3c3c3885d0f5200145888463029219dc1b6848705060212048c8330cda1a0424f889f012225ea18dc21f035a300411b41eb865a1f24206889f03d6131c18d844c898f07ac206889f065a1f2403188330cda087c2d6878710ba107c3f38881161e1874255868108461014083844e883f0aec4b341eb881a227c19687c90cc6087c2d68063106621e42b6841f09261f9c0d682eb05761ea4320863d130e179429683350a9a07ac0dd8aba892719b43408405095622043c3885d161e187421fc1070ced107e10f8063106619b43318681080a0cb43e484ab110226e4206889f0f0e2174229843f0fce2c3c30e841f0cee1d642cb84f50d2e2bbc451443f88a6018c41982eb0f522adc21f88a2881b0cb43e480631066087c3c3885d0b8222040ae8337092509de12a824d0166))) (q (q (ReplayFast.packedGroup 6 0x70a025c6630af20f4c296804b0a960f0c1cf8154863f0da4289415593ae123a04fc4ed16d9012e1e983a1073a0e3c29685790cc610bc528809f033e194c14881e3149a15240df804b078a0d8c288815502d20c7c36e87151692246204fc3d3073e027c0c38167091d061e1e98a5106ce028e331857907b60f8c296842f08521c3c051831f0d2a1a4c286851109160f0432b8a87030e187a051c6630af214b427780a30a1a1444246848b0782195c0c38a8688531d8c36585fc87b7302c21b836989121442051c145014614420b4c15502d2107204fca510cc615e41e9838f073a0f6c1cf852d085e0da42db8a510cc615e4296842f07a60e3c1cf839d07b60da42f98a3d0336027c39284c508ba0554214850c88bb302c21785f308460f9c3ae870f09ee142c051c3c10c3d027e331842f0e1a1d5c22e84f7083a027c14b8169086e028c057445d8cc6055430f83c10a2210a60a2836686d315c42c783690ec21d5414b85fd098a318433b43db8b92243416d810707b50da62b8858f089e1d843aa87030bfa13141b48c0b0e810f4e29685790cc610bc2a0853d0346066c11385b70b960f4c21481670a3615c4368845d091e160e25084668a3705a40aa8663085e1074270c42b06c9134e233845b08b21da2247c4390f3110ae1348cac885314b42bc853d0a82089c1b643d784ca070a1e9c5c906eb21b432d881286c714b42178a870a96099c53d85fd063e1d842778570868f172c2db8579073e2a8406e4333853624da164cbf30fad0ae614a8ad484e70bb4139834b0cbd094e56187688483120427e83330572245a109c6bd09a6200411e419d8b7615cc5cb414d829a19da056c0ad0fc5065e35a85ea831b16742cd40ed82d2065a00bc017132903061d38021003203e2050c4830d19026e2dc867d0b8e113a033c53d15c214b42ff405b8cd219ac20340458ca2116c0228788805313ac2914015802a0d1c17487f2802b00a43fe85790136005401487fd018206542fd834700b61f540d880ff1012202c1cf8c3280b7016c406866100ce0cd41a3834b0fea19cc2fd80290ffa1a643cb809b002a0d441f680c1032a117c0028205093e0a0c1c584830d72202c404861b140d019e3cb80670137016c40685fb068e1fcc49683250e7d019e00a80290ffa03040ca83470f0a202404d8483101602840338380814317ec01487fd002a0d1c0b887b701b212f4076409b8f0a20241c18067850607d42c187d480b71fcc3cb834706a60054302838d0e5624b42fd80d900521ff40608195150617ea018c5851685005606080290ffa06542fd8777002a1f542d18796802b03040eb8014805300a412980c1032a17ec5ad875b00620eec3d387d505ce074c04c81b50cb6202c25782131012161c21540318cc600a41df80c1032a0d1c1b0803103ae15bc17381bb031a078c39482570a5a28f42a6854f0c361c8c1db40318182005600a87f280530d1c3cb89310bf61d64014814902da0672014c34704a600a41a9880d06961fd43398931066a03041c5809b05920d8a014c34706ee0d4c406834b0fea19cc129866112620cd406085fb08be00a404d8a891012114405086c100ce016c2c689c10a5a00c41e981bb085102861a38353101a0d2c3fa83350ce617ec54488090d7a1e5c1ba837306ee24c422f87d5091e0014061851b00822a94448409b8f2e0d1c1a9880d06961fd433986611262026c19a81950bf6117c3fc877708961f54002849f0d321a6c55f8a7109da15ec3a1818907ce024c20e86d30ece18c40508a5880530d1c1bb83530696094c2fd845f0052112c12087d480530d1c1bb802906ea0d4c406834b0fea19cc498833504a617ec22f8a8910121af422880c3091e163401883d6891f0304017834706a620341a587f50bf6202c25787970ce6117c3fc87770faa00142b784150eb613840be848714e216c43a1826f8b721da2014c3470f2e0d4c406834b0fea19cc12986611262026c19a80c1032a17ec22f87f90eee00a402d87d5048200142b7849f0eb605f434c8abf14e21d0c369818907cd09061dd80050482123a129c0c1032a0d1c137833506a60d2c40687f50ce6094c1b984830d72202c4048a890f9a112c24f82130fa9094e1a3826f1262120415c84eb068e0d4c406834b0fea19cc129426f868e09bc327880c84df0d1c13784830d72202c5f7880884df17ec1a387d91016199c3808347070a0e0c1f6826f071a1fca3ecc7970bf60d1c3ec8385029205c40ce47d9868e0c943f947cd8bf6117c1a3833506a60d441a5880d07da1fd400286730faa112c0d883628eb317ec1a3834b0eb21fd23c2c6b9108906762c987b6818317ec1a3819d06961fd406087598fe624b432d855b10151d3e2f2882b0a4d03060ce80c10fe60d1c1a9880d126205b43db85fb0cb61cfe45f880a81830d1c0ce8353101a0d2c3fa86730cc224c404d83350bf61fe43bb80c10e9e0e2c48988090d361a6455f84ed19261cfc405474f868e06741a985fb0e9e1af440587f305ba033c0fb474f8a061cfe32d87f281830d1c0ce8353101a0d2c3fa86730182120c35c880b129a2022060c347033a0d4c406834b0fea19cc3308931066a17ec1c589130182202434d84eb0a4e127c3f9865b05ba202c067867a833b06743f9472b90ca0e0a139c6eb11a209d44d7419d8bf6) (ReplayFast.packedGroup 6 0x4de562854312fa15042de81370a62134a0dec3a50379004e2ad80130f79005615f80148433088410c40a381460052091c1230029015602a801480bf017c00a441f883e005207ac0f50029006e00d801480ef01dc00a40918122005213bc2770029023e110808e8ad7218c00a42ab85560052035c06b0029154630880148a971e2c00a45498fba0052143c28700290e4611083908a73286400a43d984420f62299cba10029002600480148a37305400a42a784420a9a045c08b002911c623880148a1f223400a402b8056005227bcb07002913c6625801488d7286c00a443b94560052215c221156110a649f8014884708845b543fb90b200521e8c3d100290f065308014865b271400a432193de005218ac91b00290c065048014857b283400a42bb924a005215bc90500290abe479801480e701cc00a407180e20052106c20d0029090e12180148413082400a423984720052156c2af00290aa615680148517175400a42858442178a03cc0790029083e107801484df0adc00a407f844201fa0c7c18f00290946128801480f701ec00a42558bba00520dac22103690876110821c849b093400a424b84aa0052124c301002909062e98014846b176c00a42278bb2005210fc2490029082e18a8014835f06bc00a41ab835600520d9c1b3002907ee15d801483cf0af400a41b7865a00520d6c321002904b61a589af061a1caa028c4af0b7206dc5c2868513a22e6453b812d0fc614ec1d285710dc6144c0b48051051607a2022c7af008a07da097c0470469011601687ed113e000c42788690f1a01143e780d9097a0da443e812f12f20902097c8bf1169011601687ed113e000c4278045035a00542bd87430cf221a43c680f503ce22d428186670b6207ec0678a93025e115c0be8a7104dd07ee427801505d20c844d881ab0851079e19082e9115a10a20d6c02d0d061fb2022c02d0fda1594022417b83120a140e0842b03f5011600a88c9008905ae1a58806808b227c001884f05d2005401687ed0cc615bc0228a3d0b8e16d43a1852d10d20fec22b8af30ae21c7c0b581bf0a9a078c0c482a882d7227c001884f05d20fec22b832105ba00b43f688690f1a05ac3b4812f14e1011601687ed0ade227c001884f05d21d0c19088690f1a06540cc83fb05ba05ac022853b179e04be44f8003109e00b43f6849f097a1f3c549817101160012022c04508d501a6026803103ce089c33f402d805a05ec2118131109d00b63d78823005a0f04427402d82f606b409782ef17f60d2c18682dd0cba03a4608802d00d106b60bd81ad0232213a0bdc8230cba227c41c84f1025e1f3c0bd820b116a19cc411865b11b622ca105c2ed06a615b20bdc17b0f5d07de32d88b282f704bc3e780d903ee05ea097c7af025e213c0d6c003049504be10f88230646196c097850311f504be0b888230cb60c8c1b0820b087600544788471035a04bc549443b843e208c32d88b3121a22d210fc8230f5e10ec44f8003109e0d4c10587af0876227c001884f0646087c008881a89e3213c211c423104510ee22f824b8496208a211c7af0783000c125c65d113d082e17588228227082c00a410584960052054c43b0c5602a4287402188b213b433886610d2e17c457b884707822b0c2c180ab0a1a0f9c37d80210226031436988670209105e3378afa868f105c00a409381262d1216bc4230ea1087e302821e81bb15e41cf80dd068e2b8208cc313023107ce0ca81f2843f0b5c10f44ef891a1e72274c4f90a491396397827f0131138622685870c7d0a8e151844a898f0e1c170838a898b2d443d8449389fa18a2247c66717ea0cf429c448d89ca1e62245c4890981097e316825f0c4910c6331899a861f15ac2f684350862027c18786970c9619bc2a5857115d90c3e2b585ed086a10ec21884f10db214cc53d82d10aa10afe15f830f070d020e266808288bb003c006839888532a4c5a640838852135c04144299316136c3e343e38b86189a014c14900510f6e2bc881687a712cc56f42418c0a09021e0cc21015610721d0c535037e2eea1b4c57d073e1d0c022846686c716ec274434d85322072197c2bf00290ca62e88c6c863f0c3c00a406780ce189a14cc0030f310a1e187834c824f19f4335812684eb12bc53882db024d09ce2f787e28433254c10c82750aa909b61948014848f14b41cf83a3019906360c38a0b0fa1061e32d87b882ab0bb4624814082330bb41a581b905ce072c13682730a6e02641618381021a0cbc05983f1035e124a051c30f065220ea025c04b16820db2025cc6906da0d9c19a829900960efc1de80a309fa131c2ef889e81470a6405181190283002c413411980962434064889f11421ac4123881c81931964063c65d1049028e3f387f1121a19643f7404b80962d641b4828700960584331857918d20f4c1d0839d071e294429680a302aa2c640a281410a220f04543854b018e28f42db85710ec22332063c19b044a070c36181190e1a031c064818d0ae1028e33185790a5a0c7c051836282ab14b42bc8663085e0f4c1c78369050e0a5c1f3870f009605846348187073a055433b41878a5a15e4331842f06d20a5c14384230eba012c0b08c6907a62a1c2a683c1030e144434a84f686d3263402543638782152a025c6630af2012c143852d09c105562db8a3d0336)) (q (ReplayFast.packedGroup 6 0x1ee44098779101e0fdc2238393033e19cc293863d16a213ac2f286a1025e194c1a083430cee093c23e881c849f036424a42478782084626b8210846708c410b821109ae111c1af819700161ac4192831307821984407867304660cd41b783710e9e18f2119c19f0d620b9c0dd81e3050618f413e85968463196c10b81970d6229bc22387d7058a190431e85890a8a185c13e87e4843703644bb42178cb60ca2108c65b14dd065e27e819703ca1ac431487a50d51065e34481e5032e114c48b85de832f079432d81970d6208441f682fb0926135c5374211856a2842102c7db00061f9a0f2c1e50403196c40841e58b361ac432c83c883c3011441140838222020a0eec2910846213a0c1c1830fb5071632e87d681cb0394008412382461e54001822c82470ba43ed40f583c2002e005882681cf1354008400b81ce214c32d800a8177035405d409b82e20042005c00b0fe2026c3fb40e78cba109204dc0e7116a026c3d940e7916e15ec12c845f0c3216ec07388b10021039e45b80f50246140c41e81710cda039c33e4189833e15ec2df8295147a189c093c5bf033e046c0c4865314b20dac0e240bb8b7612f40934011802202ec3e4418d8d720fb400a41878d7210843c2411789d611f429240bb8cba1ee205cc53f0a7a068c0cd86cc80d30ffc2604011830e02ec0088bef0fa100463e9811701760634008892d030e1f4405d8c3102261a7430283ed07a20c82008c7b9030e1f4405d84270f761e4c00187bd0422077400880b90fa500460c387d10176109c3dd879300061ef410081e503ba170c00887bf0ee6199c3308a0715d2129c09889af0f6a06ec10d8765016201a421e85e90bea1d22100c573017507963dc879300060ba43de40b9869e181405c41dd830e1f4405d84270f721e4c00182110f7a170c2578a27179e033c17487b901760b740ca857312b106ae2b98983066230a205dc117030e1f440d587b50f9e0b1400885890262073446782ed0f762fac3e1873903e2017405d81dd0d720b7c32041dd832a061c3e884af192906ae2bd81170f721f3c0c387d100221efc3b981dd03560794100814902e613843c989170f861f4c333841084031ae410081ad0b4108062bd818704b21f420f2c49f12261ae4008845f03ca1f0c2708387061a00120f2c1870fa207940f4c19f0b9200ea0f2c6b90af6061c3e887bf0ee606b40f48387029210443c941ab8f9e045c0ee86b90af61ee40c387d100221efc3b9824f035a0cbc0f2838709c206aa0f2c0110f9e045c0ee81870fa215ec127832f03ca16b410087d30cc207a435c833510821a62100c32f0d72181c2e087a50c7907a60c387d10022199c33687d30f760d3c2e041e5830e1f44008867d172a199c1cf87d30efe1f0a0eec1870fa212bc3e781dd13961f4a0eec1870fa212bc00887bf0ee61f140d5c79306d21f0a028c57b00060142096c5cb0ed103a633a886a8023004408b40bd83f6103a008c7b905d202f40c387d1126a004205ec7b9030e1f4405e85c9035902f60c387d1017a16ec3e740bd8b5a061c3e887b90b9202f416e81b30edd02f63dc845f01d20cbc22f8233049500463c981ab0fa602f40c387d10f721efc3b9801106a62c4c3da856f03ba24b439586b7025907763e980bd030e1f443dc884d0b861f3c18c8a1f0f7504b63e785bb04e902f63dc82e9017a1f3c30287b9030e1f441a98b13025a1cac3dd8427035902f63dc82e906a6244c30280bd0711062e2968c5310ce2bac52c82d3037e066422c897d080226140c585cf07ca1d7a0c6c18d0f7506ae17487b88283158433185ed17be0c3c04f81c10e4224ac15081dd0b5e16f4376813d0ced045e12387bc812710dc018820504b6024a077cc830125026e11881ab022e059c4298217116e05242bd88270136190c32289e905d20cbc2ad409b842e22dc08b81ab02a605940b3885302b61f4c413857b10e21e4404d866b05b61724091883d0cba228c22b8b6701de2bac29d81e5174607a412d841c8137209c2bd88710f22026c2e485d48137214c4388791024620f4336865d114612bc3a18a710b6216e404d86db04022cf208bc8270356085c45b81410fe212444298149022e127c2bd82e9068e093e0cf85c912b5045e12787d30fee06ac10b88b702821fc424888530d7205244388791097a0da408b424f849e124600187fe87ab0d2c00a427389f2149a127c8530d720f52118c1410fe106ae118824f0356164c259851307fa0fe433e864d08ce1ffa127c8270fee164c10b88b7095e16e20d5c619104e164c00587f110e21e440d587ff042e2dec45b84af0a2629c43b484af0af60da40cc82728357093c2c98827042e22dc251850d09221974451800308ae2a6442980cf0fa60ba44d881ab03661db2127c8270bb2172412745db81a203ca2ecc8270b26093c00587f10af621c43c885d584ea1fda2c9c8270cba209c451800310a61ae42c983d50fa5174e12e897101f204ec0248726884322640b984208b3b1bd45c6805a8b37000c5a845858f62000c450457d8f46000c43c456d8da6054c1f3455b916e156c1c0834b107a209c32e8a1f1145156e34084b70fa60c8c4134469805a1fb215ec8cd07ae1532124c51b057a04ac18a8248857f15ec1cf878881ab116c06a8468848f000c3c940e9836603a2110c3a5048d) (ReplayFast.packedGroup 6 0x196c40b865b103a1af400680dd0ba20fac30083f70cb6227464a81950fae067c1e0826d065e092c0ba863d00e6115206ec65b01b91056195840b0d190fde24f84b106561a3206ec00d0ef2204c40e8a6f102e0ca41fb841504da0cac25880dc882b0fdc35e868d093e10542058c9501ba0654197824a89ab161c2af401b8006006c2a58659121a2092269c84f001a2142267c39f0b7615e441f877d16ce14f4328872d0f39058e03980108237067c2bd8661025e1d0c2df8a6b052a046c15c895914b2058c21e8a9f0e9a04fc59686d2899b198455f857b0b7e0a5457280210d9d132e23b80730271065e0b78196898f022c1f8406f8116128403783028613291c107856b02120c22250c08b00150ff62f284eb07f9127632c82fa8927291c0458806892301fc1fe448f89d60fea245c07b049511de07087de88db0ecc17d42b385662dda21fc24100bd109e1bd83f082ef0dec04c4111822205da0bac11109c504d6088817480fb044403e410d82220432008c135002106de0db801082df05bc008442589b60042211c4d900211086266801080e701cc008407980f20042071c0e300210386070801082db05b4008431186220042195c32b00210c8e191801080f701ec008441189ba0042205c4df002104260848010825704ac0084125824a0042202c68f0a05100634786ba87ff1a3c280400b8d5a002a1fec6a500150fee354800a87e31a9c00543e98d56002a1d7c60500150e86306800a86b70d6c005435586aa002a1aec35d00150e5e307800a869f0d3c005435386a6002a1bdc60b00150de6301800a86e7181c00543718d6e002a1b7c6b30015033632880cc802f160400b436b9542134a1b2c42f0db10d8e3308696842b0dcc10a435f8b0220b21acc66317ad0cde3e58230866315fc4d34321871e1cd218dc57506c50ae62bb82b8863319941d042f388b2160a151c3530545014e00c805284ef199c34c41ff8b6607fa11fc01d047d01c647f8276801301c400442c7858e0bca18bc5d111490c3e1368c5a84e300b413840b5816a102a186c71b00350bee00d884885ef18f431b82b30b210b7e00681e0859f0c6c00842b589f6002a03ac07500150a4632c859b00350926310800a84530ba4395838c82a3198456c408f89fe002a02ac3170021006e00d822903c2023c3f380550d06228202ac15100aa002a047c22903c2006c0a8800b0f5201540474229803608a43f3881f02a2002c04787a88453006c2df857302a218540cf820b947a049a00dc01b0f5101d61ac83008037006c11440558d5e0f2200dc01b03c20154505883280ab19e41e483610a5220741058249060601d45de805507f501d60f0881d02a2002c008807511ae1f9a03ac20b00ea206a02ac4d900a909260a8808b86b2002a00dc3c9103a054400586b50dbe00441248833011606dc17b801b10bd09261e4815100161ad40b38367103a0f240a8800b0d6a1b7c00881b702ce21743c38339066e2dcc0838b9f171a19dc23180a50fce03e4067853282a30544486822882a30d8411486790d1e0f2436286190d7609240a842738a0e122a0b1c3f907fa150a0a8c833067619cc340849f02a225140024151891a0d841e4868f0cf21b1430c8833067621743c38367091e058c0a8872706c909260f083c90d6a002c00688a10cce0b3c0f083c90d6a002c24681e1103a09240088159001a228410583c90d6a002c42e8787130e0db413988790ba6033c29980fb0fcd09ce0f0800d11420f2435a800b0cce20742268a4304e61a02124c20b00aa133426c8249039109ce105800b10ba1e1c24f80550022056407d898706da1f9c19a82830b1a007404883010c761a4412642598d6a002a010c4a1004108fe0d6826f020908ce5de8010827304e400842318d7208fa10ec28701310856498836f08a61902109c48109f200d2108c2e90d721c120f2c45118a906d62678010832f0c5440c80988107020c0084187861a061a0b8c2af04de257c082412d8a6a31fa085c58510a103ae10685aa80ff13f40054061843a0a02006c12d001a0fa426581e5078205c4229807f0cb2065c1d7865b01d6042c18986eb0232026410a81b500c200e41f8410b801a132c27c849d025a042a0b8c6b1001a132c32c8273029204b40088b510cb605c40794197801a132c358844d09f204a20b8c0d9103904b6358800d0996079419581710d1a09cc229863512620e1a040c2e703a60262007c1a3080900360f280810ac20034040800f0d6215ec2bc823f0fc1003e2ae8561042615ec2bc87e0801b0204096889d032e175c007800d072e15e440a8752832f04b444e82c50102157435882310c82111c2bc8b68825b1584040c2110ba209640088b510102196435882310cb60f2440b80d912ee127c176843f08a605cc29384770a5502060cb800b16a208cc040826d0626198412c80110cb21ac432d85950cf218643eb83c910261de44078673049e067c2968bf3037a062c122812c84fb067c54a4233810209b412c80110cb21ac432d889d04661f5c1e4881701b2096e0cf8a8484671ac4119408192261ac42e8868d098e0fb428e808084b31ac426d832b1849091e1d183a50c8d08ce226858708d908c6162840e842f14bc2db853e8423065c00586b10cc2085c1188233048e08443468313064a0cac1bc837b14de)))) (q (q (q (ReplayFast.packedGroup 6 0x3d401a805f0cba0534124c659104905360a68823026b096409a420b8b0e1552102cb0f0ced077e25f81de829b041c255861d033a2d544bd8a2f0e2e204c595814c806b03d417d800300be07a43d784c5097a28942be844d04b201fc240803502920ac41b341e9800613140eec4bd063903d640880f502ef196c42840f580be20443ce80f509b104d603f847d0f5613740fc84c90a4a1cbc09a4127846a07e207ac4bd01b219ec427825900fe20fc3be83691086120433d884f107e1df41b48843089a2ed401a405f80be037e3ca80c3838a081202fc05f01861a0c262800301be003409040df8186017c34184c500060bec32e857b104616fc30a82c9024d030e02f879d01862144124800d084a07741fa807f0922210c1fd848109c9030e02f80c30766172417d8bf306e607a43bd884281870774427857b033e0f8c2e4820a80bf0d7406182fb0cb20a7432e882504b2186406182fb01ce1e643bc80df148e118c40788c5161e2c442d685c70e8e03d440b823d089a05bc02f40f58af601341e583b501e9037e12c8177029205bc18a809906f60a144078367118a0cd42d680df07d105de06182fb01ce096411e881702ee30ec3cc417781ce04e41d8840880bf05dc02f429d86ba030c17d865902420d7406182fb0cba039c41185bb045723144078a47050a0264039816f0272038c25040c388be000c5a8879f0ee2042c26587af09b61e640db80c3029205bc04c8257050a1e6c1b3836d06720a7411540c3836e001418484d5062a01cc22980c30272009c41b44db8006132c3d782590842108c26e81c88997117c0018b51021616ec3cc81b7118a1e6c26a807302de132c184813901c220da265c00308be2d4408585bb118a1e6c3cc81b70842108c03a81c886bb080442884db1022136412c84cb02de02641bd835c8997137c22f84ca86bb01fc1ae83e889bf0964210842303f213761bc849089b7213c40884d9102216ec22f8685093e136c265816f01320d740ec83f10a32002a0ecc57b0bca0e5c313866303b22f62265c1b7000a0c2426584d489b715ec2dd895489b3197417d401f873e15e461585430a7a2b8400f85310bea1c1c0d244d5836e122a250c3090f810cf61b884d50679125e176834b063e112c60883ec875f0d1c29042a9875e0aa2161c09902da0b0c1c0421d82da0872245c2850131112e1378804881716b40c74243866a2a5c225403380e605b42058243006604e2121c255091500460848163002222641218306891f0d3c1f844118bca018211cc2870dd60d2c1f68239070d0e1624d83d102c60b941c3420d865e0934125820d00e602621a4c34f091d0aa603f81e480d701ac1a482a8864b0c941b7822881bf145c31e4007882201ec09c40018002001c06f437d8896206a1adc44d08ea08f4290837d09d618f42f2836284530d4c114430380d605b41e886fc85cf05b404c42a987060e1415483ec85630cd41fd42a786ba0b9a02ac0550116128418182a705cd0a161ad828480fb1e641f68149077e0ac45ae87d6805f0944126802f00f9045e3308335022e26f211dc3270a160ee4276823a88a3114431e446786a60de41f8445d82b6143219ec2e50679110e063858488270edc21843f9809a0cc21fac04d1499015e02b844501850cf61b9837107e10c3e0d68ad305b90a160898302844b0c3c039807911320892109c213050a209214bc3f906410a1632c830c844b11ac3fd42198ff606a60d486d484271974186412191da209208fc49f001a16b410c8213068e1e3c43684f707ea0a14428830d01ce13bc0ac87cb147a0d9c1b6819b03460cf419f8297044a0f9c08f8121018a1b4a142c347001a0a1441243f5801a0d1c2d6849f08860d4600680c6868f08642d6849f140d084e10c85ad093e003426482130d720d1c17d4213899208642d6849f001a084c50384428427132410c85ad093e00341098a071141084e10c85ad093e00341a38213050a1e62109c42101b211345da82128433003420984c904320fd42c2421984b20864209849706a20794408441384320d442d2841314dd110e43f88a10af20e7c4f343f3877a03d2142c413001a197414283f309ce0372142c413001a0a141ca43f58b5a127c342434789de000c1a34351801a0d4420985a505090d461a88395835a08421a8c00d0b4a18bc20985ad093e07e424b84c906a2214450383fb01160fd441443518d0a16121a3ca0710a10c5e1f683468627026c191838a85cb0d5404c42e38b1a113435c88e883e316240e681f08433096424841e586a60fea06ec323042101861a983f0809f1af4027858702ea0c4c13680dd088601842c3874503ca11742a941e584320c5a030c0dd02ea09b4189804f0d7a0fcc48984d50132074c3a2835100c103760ba868b0c12013c2c386bd01b905d602783bb009e161c2ab86bd05ca0b8c39540dd83ca0262027c659009e00340ba86bd079203744bf84550b5a30aa027c6bd079213640ba80dd009e196c1ed404f801a121c35e84dd08aa196c2d6877910260e7c2a18ae10a7a007c3288467095a1bc41ca84070dca034c39983b9009d13660ba80dd0d7a15ec1e484db09b2137606c8b5089b71af40da8455078216b40cf8be289b3003435e897f07911156195845489af0fdc4fd4455836a1a321f5c109037105d632d881681bb) (ReplayFast.packedGroup 6 0x25c05c8b5d0bb61b32053c19f028a212c029c0a71165005e06f80390006008c0a6846900a6005c016c78f0f6221b40168c0f11d9014e01180030072037c0a684690b7e05544258599032a014c0b0c84d0459014e19189b5109a0394029883282ab0c8c2df87ef05de28f40ca89b501ca298c45081ab034e21fa0a6c37100aa053400b87ef05de005c1b8828b0132058416385ad02a9058643f8c0f02bb19740314155920e065451e414d86e2015400b87b0823b0bbc0fa811c828b0dc402a411d8646030e1c180c30715037e01c80d5864a000a061c16d05c900e600180230072209442580170b32067c40787d700a70c441a782ed18220b0a01cc6630ac214b4001802306de014c0eb877910261e640538823059216b42e585b70072056c4f980610bca15340df808f017312c406c80d504a500e61b7841508aa196453783c906f20fc413e8039102d014e001836f0ac2008c03f877910261e640ad805308d216fc061802c80a7014c047c6591039014e001802300fe1e64029836f0fae079404c8c0f102e0b1c047832880ff0cac0aa87d680a70dbc025c355084d00e6172891308a100b629685730b7e056c51e819b0a7a12d4199802d0172014c1ef402d84422a6200bc5c901bd000e00182010006005c32e859b05f5005e0a280038006005c011814d005a00e422185c902c217241a6845f00960efc03f852d0ac2212c33f8685034619ac33484b3023901fe1b9855900971e640b38817009601fa01cc0030046204432e88510b9200e20a6c003004605340ae81690cba16120b4c15d0b7e058632e803882bb215c3cc414d8046000c428879d1022197441f877d0ae60bec25782b0828b19641a640ad8a5a10ba001c0ad0522000a09ac39f05e6279c256801e815b080400140a5809219da00cc573073e10d41798331078e01241dc8a530e661fa412f40098746279a001c0ad00120064412800309b1002600c80ad00060bec0118167002e075c09a802d0dbe19743bc881300fe14b42b086630012203c5b98367020e2e7c2ce8b1117861bdc3878b8d0ae219dc3b080a5057a000407c40098612291c153805b01c601d453784a1075a002203fc58900fd04d600c8023015a000c17d8167002e18642dd86df0ae614a432e8813118a203c52382a7050a0aac26380750186184c40b80ed039a162c0f940c3886a2e041fe8624815b1ec400c80170046030c24c80ac823b0c8429e40df896e1a12056c2fb069a00e42d685b50b8e007401681fb143e2e1405681b70f36092c03984d4815b12bc5508161131a144c5cf80ac8187008c24c85bb0073213417d401990a21e741d98023002e075c17d869d0072056c06c84af01f232ac00c8c268073037c17d403780f206bc01b803880bf095402f408b8af6067c06c897d074612c44b9815b02ae2b0c10b811c802f022c00b820100061272045cb51002d016e0458232802f005c061805b025b110c428405b802e016c09686df004504b600b805b00060bec011865d02ce2cfc341800305f60bc4409812d101e118c5cf8107171a2c44102412d948e0a9c249808b00ea0c1407b8109008201340e48817088a0ea423c878081c7038c417410b85b6144c2dc8297172903b616d895b0a8614fc259852f0dc2030202dc1830045014625b815b0a2616e406c8973025207f422b81570fc5005e24c87950f3a0bec011810b095e005c550877100a1005e14f8577095e1bbc2dd81fd145e2a842dc8a2705b603b4313805b0ae21b8c00b82670cee05a428681451649043e1cb83f0820b15cc13840f5813624b41c340c787420fc205ec4d1072501a60d6822880470aa40114055864608a201ac10f07ba092a011c0550cb2015406380f5020a015401a806902b2008c09a82b2804719740eb8023026a00b2011c15906da261c12e84ab020e1de440985bb0ae61c5c0ce89ff02ba07544aa83e5004607a409e87090ece0f141e181a50c4a04b42ff406980aa197405e805508be00d403485730ac209c414c83da817b015401a865d045616b42dd802d04b202f41f9814c8457039c11542b3932600b214cc44d04b20dcc15940698b9219fc33582f9175e2a6c03486e883d306741c786c6820b126402a407f86e60b3202ac0f505f6000c5a880f505f6000c01a8105098a1e640f4857d00fe0bac5f88c01005a0a6400184c500aa16643cd4299897a17320f4c579073e1ba2082c0f505f6000c01a807f098a0414016825905320074175828b11ca02642be8453144a127c25e82cf0a4d041607a82fb000600d430c8299003a0bac14582ab013207a40db82cf00e614cc125810501c20f742d387a118ae0c24211810f02c50ad622683af081d0a9e523848a81eb0ecc15a80f5006a0bec14e879d102204a442782a7108631e460042b5840203d401a881105d60f6403f8054856307f42e48a7113ce256c2dc867d074a066c3358768854f12f4457864d117103d607a829d8402214207ac8110cba03d2145c1cb054d04a62dd88ee81eb0bec07a84bd006a04a412c829d005904a617d80f5006a0a2c42782b11086113405e8347048208d453682b502510ac625e839f0f3a0364237428b85f60a2c07a429d8f3a036433d428b907e133c363414d86e6152207ac2fb006a037e4088013836e14cc23b8013061220a201ac03501bd017e1458ad6806b)) (q (ReplayFast.packedGroup 6 0x196c3f74041801623b4024800f09622a8404580408093000c48684c4808303640ad89b2801f002c007804100920c8c029805500ae014432e884b0006199c2e48661149221743f38a07094612cc32985430ae217d462f87370e6209cc28283b9064e030202bc00b0b92039407087e710be067c42588c510660ba40e889ae80ab002c024804100aa19741918c771369015600580490082003c07280e110be166429b883280a7002c32e80410f51012602082fb0cba002a020c003001e199c20d400f801623b4005804906460104028804100060124007804f0f1e002c19184c50cc20ba416e8bfd0fde168c43f80530ce620ec37589af0ed610aa029c587009e1cf43fd83bb0ef61a7c304828e80830124007804f0016033c53188f70fde096c1bf887e801f002c0248323001e0104028c195033e015c16e4041801e014443685610006198429684c5085e002c0248323037a0ba416e8bfd0081003e028886d0ac2000c330852d098a10bc0058049019e298c5618053033e1fbc0d3887f0ac6304c22d800e80a7002c53180030cc21584436852d085e0c8c0de8a9510fe0ba40d3804182d61fbc41d812f0081014632d800a8093000c1098177001501063398097157e05ec122826a806f2434001400b8006243400540238ac2233c1ed401782ca012421b80ae8017208c40987790006198410988251022003435e804f0cb214b42b0881d0012002c3eb819f0ca62a9c6298a950b5a0fdc3cc8a71025e1afc33887e30ed2142c0df8b0a8017000c10988111046209435e800d009e158432c881d00121de40058195002e205c1768906802f068c0cd839f0ac616b42db83f706d5002625685cb0011002e1628003009e158400686bd147a2a5410b85ad0b96205c1fb858d0c8218e421685e50a160b4421840038046000c00b800b006e0104028857b00a612dc0ad89f300aa16ec094805a80ab1974033804480a7010401180510016000c00b8037035a014c2dd884d00aa15ec2dd82db06a60ba41c6868505ba06ec259819503de11245628031064101562bd85bb109a2a6c06780e501c22abc42f830910662574079815300c1014e001803700aa0dc401c40518006005c01b800b004601440338469096e0c72028c0230006002c01b8057002e06b402884690b762134029805981ca2522029c7e708e20384029885e80af0bbc091405186e2016408e81228083000c00b80370016008c02880570f3e1dc403387af008210e2033c37100d1015e0058023002e00dc001806700ae11a2033c37101521e52028c023001600dc028805788660c72028c037000605143d7404b81ca11c201bc00b0006008c3cc8813006e12dc0ad804b0af627cc02888d509d6015c41185bb00b72624085405786e20792025c00b004600dc25b801700061f5c02580571212203a02bc31f026206e4037849b0219012e00183710016008c01b84b70f32242446a8349101d00de011800b0f32005c001804b0ae616ec01b82db0d92015c1fc84350636255c1ce825f0c4a016c0a98b5c80b7204c3bc85e10bce294a02bc04b0ae61de440985bb04ea2074496881700ce203c02d8075054e29bc25081e700e605b402b40678b7615cc16d82750cda0f4c33e849f00c2054c076806715c20e6c07980cf08fd019e0d0808d0ae20c843b0892300cd01862b985bb0cda19f41e986c905b6296413a8061034202cc053828d0b8a189c3b4826304d20b5417f80c501e502ce0b2850904be029e33b841d0de62b8201bc003002e1e643eb826f125a0d4c1768053089605240b68099039603cc07b80370f8101862dd857305b603b40538ac502ca097c33b404b925a208c1a98371065e0e1c0b6804b013101664968371065e030a020c4b70af602ea005c0170006008c02080d500160164030815b01e60364476406191da0d4c1c6806905d20dc4459830f08be15ec0dd81ef03ae21b43c780cf14c60b2c4ae80f302fa0c240e880cd02922e440c04059808203543d8400b802e010406a8003035a008c3f782ef04de11c4067865d11421ec403080a906e2303c43f8353034e05a4225828b11ea1fec1cd80590a1e044441080bf001502a600e826f05de06b42a8838b069e0b9403880b3016e08fc2d3817080c3010406a87ef002e000c23882ef14c6014e1a98964808309240294037819e010401b4053904a2074029802300060dbc2588b5103ca13ac22e4053904a005c001836f00c20d4c0f280c7021e01fc1b7892d036a014a03fcb75082a29ba030c07f103a14b42bd800306de005c011877910261e643a180df0c3201840f285e509d60d640e081bf01520fdc2d6882103b228f2054ca71015215b428640df86de208c113841508aa119c537407f80fe000a029c2e70709005e00b818900a5002e23c800a802f037c00b80398cba011200bc0230072037c00b800306e20dcc2478055096e0e4201cc0df000600e419288b28073014c00b8003009e1ec40cf80df007221fc1a9838d037600c2029c0df0046053402987ef0b9205820b4c3531035053606a80df802e000c06f814d0d0620920a6c36f009e208c2df841106bd037e02987d6814f256c28480ec80a7005c00183530d0d00e61b989130679005e00180230072037c00b856500a60dc4053878f0f6221b40a68085107505360ad89f317e616dc2e5819f1206) (ReplayFast.packedGroup 6 0x12400ac65d01920144014801508ea000c333800910461e644098779065e1ae42268031009e203c4628a150b5a11cc11e835b0c7a0ea41f6817304f200ba018c00700061ae40048661019e055c027880f09562c140ef8107142a19dc11e825707d900a60048003125a039c04d865d10460cbc35c8117070d005602880c90cba1e6400380030cce208c4098779102e015406880d7002a203c255890903be041c3b4811503320b4c17e81850061005635c8009065e205c00381d70696063400a80290b2201f202ac95d000d014e2bd80030bda28f42cf8bde80a300ec064404f86960a1c0c640498006084c6234007800e0322020c26d01fd00f609c80790fbd001e003803b97de000a014c60903a6012200dc003118a0cec0a88ab71396171c1398366800f07142348007008200f4004803b0f961584296858d08ea11341df80030cc200240fd881110262854014801b000624d4255810703be16b4203863b0e6600ae2f284128053203c027802902a1006e5238051066a0c0400d83b50a9e06ec01583090731014600186610cce002413b869b0bca13ac29182cf0396012200dc47517720f3c27c83aa800f010401e800908d207ec00d8007001202442c481fb08fa073400180091022204c2a3880f0a96285401587c0800f01440018661077a199c23e847b09d613e41b189bd184217cc32e8053066a000c2778661001220444098817067e0154523830103f201ec003832d01c501562b0852d085e05640ef80f709560292029c003101e0cec4084051877a147c28c847a8037010401e846900a60c2c00d847d017a07e426484e8803711a401e8041003501261ab8050803711f40a48053039a00240488589000613bc0fd86671022013c024801b142a00ac1cc40538006199c1de80530006002423e80bd08f613ac27c836303f21794120843f08a603ac04c405380060ef400481fb0cce0122028c1130501013e4088831101d0126004800308fa11ec275851709f20d8c2f2863d087e049a020c4690d7200240fd8003007a199c020847505c60ad42f284eb06c5010601e8469000600240fd866705da010433f85ad077a000c33086b908fa11ec27583630d36179419a82f70a2e0e22020c1b103f6162434381f1043e085201ec35108d100ee00e8c00806f12bc016c9cb0005009623480030012009445082fb0fce0f04027802d077a12144ef83ff08f500b617d86bd00120f0424f822704da00b2012c003061a040c234800911e200dc1df829d00721ec44128025181e06b4238801d0b5a298c070824b049a0644039805d055d00e61cf8579001209b411383c10d7a135c24f865b032a11bc3cc80d9036a083403f4037801223c4234829d006e21fc412858d08e20bbc15b8027043100de004826d044e0f0435e849f0cb6205c016c41f085a144c0a48086804b15e40048a9b0269002e60882e70895002601b800b001200940cf8c35098900960048025001616fc01680390f1e21b43f782ef11da103419181aa8013002c0018619020a16fc004803b033e0a5426281eb03c62a6c01e811a80770094024802d0012009401d887f06fa23ac2968003001617b430c81050b7e28f40cd8bdf0a7a189c312828903860e8c14d8ac880770094016800908c100b60128003042605da004c0250016000c30c802d0cb61e3c436840500120572016c0250006084c005803910a21fbc43f837d005a055201cc65b004b002c01280390fae067c16c40398006084c0128811104a00e44098779011e120c1df800b0006186408286610b7e0e7c4f3849f1796103429e80cf0656026c3258139016a149c275869b03ea27c201cc8130ef2002c0018619020a19842df84350ad20ccc15c825f0c5a18943eb82830bd204c4176880f157e00e41ce8a53078d00e653d867718ea1444252833502920cac1c04025801600e401281eb0ef2204c005800302361e62012c81700721f5c01d87a70006002c30c81050b7e17b42968a3d0c4e0094312403b8fae000c1098811102e209440980390016186408285bf023203fc40784c506560364020849517960e8c203870f0f4e002c00185bf147a2a5c5ef819b07ad00e601c877910262094047800980160a540cf80030c3204142df80210012133452c86530a860f941af833305720e9438c85f116ae29ec103814f045d00e640b803b0016000c30c81050cc216fc3bc87d7104a04644078abf15ca0ccc1f3870f0072066c0e18bdf0f4d00e600585bf0071010600580030a5e07fa01dc0030426204201cca3d0f4d009629e81a3053616a2005c0370015003e49a8002801b1ae417782c50625002e00581f7001623b4007800d004a1fbc2bd819f098a21b43c7812f007221fc026839f04b600ec1e6854101a627942e584410a620a4c3a540398072003c0018213066e134a01cc00f001a00943f7857b098a000c33086530e86067c436878f0426134c35c800b0a5a28f42e5808501ba20ec339818b049e09143b44025801623b4007800b0006084c26982ef001a0b140128bfd03e1009600780030426134c00582ef0d720b1418984c5001a061c41d886d0f1e00e443f802509ea0e7c04a8597066a1584296853d1206172c2db819b044603f417a403984220bbc35c82c5062603642c682a30b2e0e2447e814901e1003e00580390006003c52d80408093))) (q (q (ReplayFast.packedGroup 6 0x3400988a1005208dc503849f0037207418485670035004e4968483084a08e4050400d801a0054003801105f6026c00180131142001424f83c9140e1ae411b401385f6026c2128004801b004400387e7001a0024009401b85f624b409c807910bd004e24b82fa801b001c008881d000e00443f3801b0026228417d80150136000c0068a07093e009a00dc011000e004c450801505f6002449681b1046d004e00a800700220bec004892d01fd00460018007061a004c00a80090022006c0158031140e127c4088309005d00c60018007061a004c00d802b002a004401d81e10012291c2d68811061200bc211842103f2146c3ef812b062a06cc125402f948e11dc01e402b800e004c00a8011003600ec0f08009148e05bc0158235048207e408488c08057002400a82cf000e004400d803b03c20ab40898a4704a204941ab83068023000c0088007003600ac50a80048057004c0018007061a00ac0f0801b002215ec2778661105220fc3be801503fa19cc3a18149059e095c01788430062281c52c80350a5a14f412284650da62c1407c804707cd00d60e98609041500c60098003000e0c34008883f0efa13bc2bd86610e86006c0fe8149005e210c00a82cf04ae00ac0f088290ce600242d685b5006214b412287890a7600d453b8768806b000c339857b0cc206fc4338aeb0e52116458285f6806311342c38196805f0afc06989708057000c003830d002620a400d86731299006e0098003000e0c3414e40138026006c00381e10053005404d80090d720f52009c01b0026000c0088015013600243308007000a078408f832f0d7203d419a884104ed006e01d80138026001c16f80070026005404d8009125a22cc35c85a10051004e00a809b0022001c004801b00ca004c212886c8037026c496834b0602020c00d82e90851004e00180110af613143a18015013619840038065093e10940418a710f1e209441d85950ce62b94009805314b2279c58686d10db60e8c058844f083a0d0c09f84f30202051a009c2e90f1e0024009801f819e0c3a009c5bd00061984572857b160a11bc0bc85f70bc214ec5a340118022000c003830d00262042008c015001224b4009801108d206c43eb40118006004400985bb140e129c25c87d7002216ec2b98a9b0006005404d8009125a004c2258497101e090c00f88168023005404d8009125a001c01587ef084a028402f8011030100ae00a8009125a004c07f88248037026c4968825014200445ba40138006001c186801b0056134c00a800900261f6a015c00300362fbc0018007061a05da00dc0090036016a013c009036e09bc00e844b126201cc01a81628037000c5f78009002a196c04d81b7000e1fbc137800d08e20bbc00e8381008a033c531805704f60c2449881c7009e01cc29c840b18550056003801b103a006c003801500c6120c45086b9113e000c11b802700a6281c24f8009035a0ba4015802e804f006c003881d0006006c00380271142199c00a80630d723132013c0150012001c00d80410fcd006e00a8007001200c401381dd003500be2148173010100ae1a583770009006e0188015000e002400d8027872a011200dc051098a036400a8031003626a4237839b05d200240d68061001206b4003800309020fbc03583bb061e2d7c23d80270a2a11e200dc015006200ac174801a805712ec254800300a20efc26280d9005615ec5168157155e1d0c017401b893e000c26280d9005615ec0038a2d0e8600540048031035a16bc0358055085212ec25480d902ae2abc1f6817304ae020433b8319003501561a5837700c9014626280d9005615ec5168157155e1d0c018804f073e013454289771856304c1e686a30332014422d8aa880a3131406c802b0af628b45578743006212a40278a85081a066436b402b80aa014400a8009006206b40018007061a00ac3ca81ed03ba0172015c055077e014425e8003002a001c00480d9140e16b42dd85b50b8e11a45508457065e1ae422685710c7a08c439b802a80ab014425e8031002a000c0048a070b5a16ec23486b900aa1e5410d87e080c3120c03540578012000c02b87ee80b70e5423440518062196c00480150062131406c805112ee013c0d687ef05de017401887ef002a0bbc00184c501b201444bb804f13520fbc1be4051802a002401881ad00a2196c3f7805b05de01762348785062e09fc171405b8006014400a800900621fbc1778057892e20ec121871280ab007413782ef035a1544038838a80a300c4027849f098a036400a8009006206b40038aaf145a10342d680a10fde11c4137850f16bd013e32d887e806300c445f80028063131406c801500122094136848300d60f4417089eb01e500be52c801b16ae1894313843d051a0b5a014c2df104900560018007061a20440018007061a00540bb401b81b219840a5813b165a105c3b440158006001c45f82fa800f00c4014804f08be000c00a84ef001219744098007148e041c00d880e800f197400380310052013c22f8779102600bc00a8823000613bc2bd80e7001224d458489cb020e118c2d685c70982006c2438489101e0f8419a833f06021d1c0e4807b088e10641cd83ab1662205a027c0150765012633083410bf209da018c007002a00a400184ef0cba000c40888130ef203ea017c03b0053) (ReplayFast.packedGroup 5 0x1c2bd800909d613b400d8407009a08ec39981330125007e08380070966128c00186610cce101c399801f129a317a00fc00709d614141dc832700371e0440b4019808603da000c0090cba000c33380070cc224b400c87d705da0c0c20280230036002c4078abf0092041c00f8a070b8e00040038009000613b464c850d066a0524225401f8006198400387d700460024005880f020e012455f84a30966000629680030cc2004c00380110cee163c1f281650df21c4407986230e3a0004168861e80170bb4496834b0015006e00482ed04de000c33081cd0b121cf45f587c080331dd40258778802b0044004821d0035004e24c87a90023000c22f830d0026004414e401380220064004801310da21a4550849f0781004e0038013002a196c3248798802b001c00986490029004e0018661000e117c0088019004a15ec004892d00261e3c3c680ad02e9004e004892d00061984003845f00220064012857b0026196c5a8874303c200c40ba80390ce62afc296818b048a1b6c368873b076e2bfc2a781c10839004e0018661000e117c0088019004a15ec3d88743104a0ba4010883b0ce62afc013852d0316091436d801f05962b0c53c895d0026113a013c00708be004400c80250f6220944598009003e0274174837f14c60c3a00fc01105d2002400f40218012006400888b3065e24b4003845f004a15ec0eb834b044a26bc1c0816d010214b43d684f08033000c008845f061a0dd414e802b004e000c0038021007e02243ba8b870f4e00643c14021804e000c33080070ae6117c1868021005212c40ad80d9153223d40af89a9096a19541d28847006a2d5c34c834504ca09741308ac10c4e02e429d8402805300bc32d8007001200bc019802700520b2c0a18035800619840038573157e2b94010802b08be0c3400482a5158219da014c02b0fae000c3308007001200bc0198abf004e036c06980290e1605fc5ef80190f4e205a014c02701a6036c0018673000e15cc0108661005100ce4968032805f0024496802b0c3200440038003080a1fbc17683028057000c008845f061a0a74008802f00561e3c32d8778805f00441ba402b800e009c30c8011001200ac051802f0c9200ce32d8031901e0d2c15d830108d60fac04c83d10f8200cc537402f8022001c0048003080a209403b883a8057000c33080070ae6009c0a080210e862b9455f802f0c6200ac0cc86d708b6034c16a86c901d20b2c2fb402f8e1a107402382a1151900ae160863080532b144f28247026d009e5a8801580221ec2009c5f306c9004601b8006801b24c404c81cf0719001e00a800700220bec04d80030012)) (q (ReplayFast.packedGroup 4 0x34000812d000600242778003000e059c59f8b0917322c6437f4009800204b42dd846900220bec004800b012206dc09180588017001c0068003091a059c3308b3f000204b42dd84690b8e16d42d6840100121f5c2a4800b0bca09dc04f86230e810036000801108d9002e00186610022000417d80090a92179460284eb0cba006a000c01100022174002c65d102500060088005103e0002002c6590003004409080010022002c3f3802d0022000c3308013000e1e1c24f84a309660054002883302da2afc04c8257020e2bfc33b400b80220004004892d000e000c1768303080a2074004892d05da0c0c005826f002211c400e80e110be071c0d4800d0876064c104863300e6063a000c001005a002432e8013000e000c330877906c2007c0a08823065e199c4968011094612cc08385f50dce00644de8c21004201b40118321009a04f433b8c83002d008e00384b309460f9438c852d0ef215ec00186670cc20024481819503321da4101853d0b5a092c12680790f82083c40782d505fa032c32b4021800e15ec0048043098604f40774019800e141c2fa83e50e621c4400c8b5d0006001c29686610af6004416883a70a9e240c0e081db01ed007e3bc80030cc2001c333801f063a19f42dc88470b8e00841b18c210156299a010c7790006) (ReplayFast.packedGroup 2 0x44000881d0cb6004400080051141000632c8003000e000432e8a5b10490016003800314b6000600080090022001417d40098022000417d865900120004007812c8013000409680090ac214b400680030cce1984246842f17ea001c001816716e62c6464d86fe8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2289522 : (runProg 6 (evenMask 217) (s2289522,get4 s2289522 0) p2289522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h58 h60 h64 h75 h91 h107 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2289522 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1034,(R u37 Z1911 37),Z2833⟩,⟨⟨(R u7 Z303 7),Z4113,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1177,(R u107 Z2254 107),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z615,Z1487,(R Z2432 u79 79),Z3470⟩,⟨(R u1 Z817 1),Z1653,(R u60 Z2665 60),Z3912⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4029 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),Z2872⟩,⟨⟨(R u7 Z338 7),Z4138,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1201,Z2330,(R Z3237 u191 191)⟩,⟨(R (R Z678 u30 30) u142 142),Z1537,Z2482,Z3550⟩,⟨(R u50 Z880 50),(R u50 Z1728 50),(R u37 Z2719 37),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z141,Z4066,Z141,Z141⟩,Z1110,Z2035,Z2911⟩,⟨(R u71 Z370 71),Z1224,Z2351,Z3310⟩,⟨(R u7 Z719 7),Z1568,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3665⟩,⟨Z924,Z1819,Z2767,Z3967⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4089,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,(R u7 Z1143 7),Z2124,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z483,(R u91 (R u75 Z1373 75) 91),Z2376,Z3352⟩,⟨Z774,Z1606,(R u60 (R u50 Z2649 50) 60),Z3820⟩,⟨Z989,(R u37 Z1880 37),(R Z2802 u114 114),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4013,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1050,(R u101 Z1934 101),Z2839⟩,⟨⟨(R u7 Z311 7),Z4119,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1186,(R u37 Z2278 37),(R u122 Z3201 122)⟩,⟨Z635,(R (R Z1498 u89 89) u125 125),Z2450,Z3491⟩,⟨(R u1 Z830 1),Z1657,Z2680,Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1092,(R u101 (R u71 Z1999 71) 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z342 7),Z4151,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1206,Z2336,(R (R Z3260 u123 123) u125 125)⟩,⟨Z685,Z1541,Z2486,Z3608⟩,⟨Z892,Z1749,(R u101 Z2742 101),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z159,Z4070,Z159,Z159⟩,Z1120,Z2052,(R u57 Z2922 57)⟩,⟨(R u1 Z396 1),Z1228,Z2356,(R Z3315 u124 124)⟩,⟨Z758,(R Z1579 u27 27),Z2613,Z3689⟩,⟨Z947,(R (R Z1842 u44 44) u164 164),(R u50 Z2771 50),Z3971⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4095,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1149 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3110 57)⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1421 91),Z2381,Z3380⟩,⟨Z778,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2653,Z3825⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z1891 101),Z2808,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z4019 u26 26),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1056,(R u101 Z1938 101),Z2853⟩,⟨⟨(R u7 Z316 7),Z4125,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1193,(R u37 Z2287 37),Z3225⟩,⟨Z652,Z1529,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R (R Z2697 u114 114) u124 124),Z3937⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1100 u30 30) u150 150),Z2025,Z2889⟩,⟨⟨(R u71 Z361 71),Z4161,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1213,Z2342,Z3293⟩,⟨Z699,Z1545,(R u57 (R u50 Z2497 50) 57),Z3632⟩,⟨Z904,(R Z1761 u114 114),Z2755,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z163,Z4077,Z163,Z163⟩,Z1126,Z2056,(R u57 Z2926 57)⟩,⟨Z441,Z1234,Z2366,Z3319⟩,⟨Z764,(R u91 Z1584 91),(R Z2619 u179 179),Z3696⟩,⟨(R u91 Z958 91),Z1866,Z2781,Z3978⟩⟩,⟨⟨⟨Z285,Z4101,Z285,Z285⟩,(R u71 Z1163 71),(R u122 Z2159 122),(R u57 Z3117 57)⟩,⟨(R (R (R Z567 u11 11) u28 28) u140 140),(R (R Z1446 u76 76) u124 124),Z2392,Z3386⟩,⟨Z800,Z1635,Z2657,(R Z3895 u76 76)⟩,⟨Z1018,(R u101 Z1898 101),Z2815,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4023 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1070 u69 69),Z1957,Z2859⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4131,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1197,(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z673 u30 30) u142 142),Z1533,Z2471,Z3524⟩,⟨(R u50 Z868 50),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),(R (R Z3942 u26 26) u76 76)⟩⟩,⟨⟨⟨Z87,Z4061,Z87,Z87⟩,Z1106,Z2030,Z2907⟩,⟨(R u71 Z366 71),Z1220,Z2346,Z3300⟩,⟨Z704,Z1556,(R u50 Z2551 50),Z3645⟩,⟨(R Z916 u114 114),(R Z1791 u43 43),Z2762,(R Z3962 u26 26)⟩⟩,⟨⟨⟨Z183,Z4083,Z183,Z183⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z453,(R u122 Z1330 122),Z2370,Z3325⟩,⟨Z770,(R u91 Z1592 91),(R Z2645 u123 123),Z3754⟩,⟨Z971,(R u37 Z1873 37),Z2794,Z3983⟩⟩,⟨⟨⟨Z290,Z4105,Z290,Z290⟩,(R u71 Z1171 71),(R u107 (R u75 Z2214 75) 107),Z3158⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1470 u30 30) u157 157),(R u107 Z2409 107),Z3417⟩,⟨(R (R Z807 u76 76) u79 79),Z1643,(R u60 (R u50 Z2661 50) 60),(R Z3903 u26 26)⟩,⟨Z1023,(R u37 Z1906 37),Z2824,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1046 u5 5),(R u37 Z1912 37),Z2834⟩,⟨⟨(R u7 Z304 7),Z4114,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1182,Z2260,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z618,(R (R Z1495 u89 89) u125 125),Z2435,Z3471⟩,⟨(R u1 Z819 1),Z1654,Z2666,Z3915⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4030 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1083,(R u37 (R u7 Z1974 7) 37),Z2875⟩,⟨⟨(R u7 Z339 7),Z4139,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1202,Z2332,Z3257⟩,⟨Z679,Z1538,Z2483,Z3551⟩,⟨(R u50 Z883 50),(R u50 Z1729 50),(R Z2722 u181 181),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z155,Z4067,Z155,Z155⟩,Z1112,Z2049,(R u57 Z2919 57)⟩,⟨Z386,Z1225,Z2353,(R Z3311 u124 124)⟩,⟨(R u7 Z720 7),Z1569,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3666⟩,⟨(R Z938 u27 27),Z1822,Z2768,Z3968⟩⟩,⟨⟨⟨Z247,Z4090,Z247,Z247⟩,(R u7 Z1145 7),Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z484,(R u91 (R u75 Z1375 75) 91),Z2377,Z3353⟩,⟨Z775,Z1614,(R u50 Z2650 50),Z3821⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1885 37),(R Z2804 u114 114),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4015,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R u101 Z1935 101),Z2841⟩,⟨⟨(R u7 Z312 7),Z4122,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1187,(R u37 Z2281 37),(R u122 Z3202 122)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z1499 u89 89) u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩,⟨(R Z833 u145 145),Z1658,Z2683,Z3929⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4051,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1097 u30 30) u150 150),(R u101 (R u71 Z2000 71) 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z343 7),Z4152,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1209,Z2339,(R Z3262 u123 123)⟩,⟨Z687,Z1542,Z2487,Z3610⟩,⟨Z895,Z1753,(R (R Z2748 u113 113) u125 125),(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z160,Z4072,Z160,Z160⟩,Z1123,Z2053,(R u57 Z2923 57)⟩,⟨(R u1 Z405 1),Z1230,Z2358,(R Z3316 u124 124)⟩,⟨Z759,(R u91 Z1580 91),(R Z2615 u179 179),Z3690⟩,⟨(R u91 Z948 91),(R (R Z1843 u44 44) u164 164),(R u50 Z2772 50),Z3973⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4096,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1151 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R (R Z489 u73 73) u76 76),(R u91 Z1422 91),Z2382,Z3382⟩,⟨Z782,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2654,Z3854⟩,⟨Z1006,(R u101 Z1892 101),Z2810,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4020 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1058,(R u101 Z1939 101),Z2855⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4128,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1194,(R u37 Z2291 37),Z3226⟩,⟨Z653,Z1530,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3506⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1677 1) 37),(R (R Z2699 u114 114) u124 124),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1101 u30 30) u150 150),Z2027,Z2896⟩,⟨⟨(R u71 Z362 71),Z4163,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,Z2343,Z3294⟩,⟨Z701,Z1546,(R u57 Z2499 57),Z3633⟩,⟨Z907,(R Z1763 u114 114),Z2757,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,Z1127,Z2057,(R u57 Z2927 57)⟩,⟨Z444,(R u57 Z1253 57),Z2367,Z3321⟩,⟨Z765,(R u91 Z1586 91),(R (R Z2641 u113 113) u123 123),Z3743⟩,⟨(R u91 Z961 91),Z1867,Z2783,Z3979⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,(R u71 Z1165 71),(R Z2165 u105 105),(R u57 Z3118 57)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),Z1447,Z2398,Z3388⟩,⟨Z804,Z1636,(R u60 (R u50 Z2658 50) 60),Z3897⟩,⟨Z1019,(R u101 Z1901 101),Z2817,(R Z3999 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4024 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1072 u69 69),Z1958,Z2863⟩,⟨⟨Z334,Z4133,Z334,Z334⟩,Z1198,(R u101 Z2317 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z674 u142 142),Z1534,Z2473,Z3525⟩,⟨(R u50 Z871 50),Z1712,(R u37 Z2712 37),(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1107,Z2031,Z2908⟩,⟨(R u71 Z367 71),Z1221,Z2347,Z3304⟩,⟨(R u7 Z707 7),Z1557,(R u50 Z2560 50),Z3651⟩,⟨Z917,(R u107 Z1799 107),(R u50 Z2764 50),Z3964⟩⟩,⟨⟨⟨Z186,Z4084,Z186,Z186⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z455,(R u122 Z1333 122),Z2371,Z3327⟩,⟨Z771,Z1594,(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨Z973,(R u37 Z1875 37),Z2795,Z3984⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,(R u71 Z1172 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3166⟩,⟨Z599,(R (R Z1471 u30 30) u157 157),Z2411,Z3443⟩,⟨(R (R Z809 u76 76) u79 79),Z1644,(R u60 (R u50 Z2662 50) 60),Z3907⟩,⟨Z1025,(R u37 Z1907 37),Z2829,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4010,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1047 u5 5),(R u37 Z1913 37),Z2836⟩,⟨⟨(R u7 Z305 7),Z4115,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1183,(R (R Z2275 u76 76) u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z620 u5 5),(R (R Z1496 u89 89) u125 125),Z2437,Z3475⟩,⟨(R u1 Z823 1),Z1655,(R u60 Z2667 60),Z3918⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4032 u26 26),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1088,(R u101 (R u71 Z1988 71) 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1203,Z2333,(R (R Z3258 u123 123) u125 125)⟩,⟨Z680,Z1539,Z2484,Z3555⟩,⟨(R Z885 u26 26),(R u50 Z1732 50),(R u101 Z2729 101),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z156,Z4068,Z156,Z156⟩,Z1114,Z2050,(R u57 Z2920 57)⟩,⟨(R u1 Z392 1),Z1226,Z2354,(R Z3312 u124 124)⟩,⟨(R u7 Z725 7),(R Z1574 u27 27),Z2594,Z3668⟩,⟨(R Z943 u27 27),Z1831,Z2769,Z3969⟩⟩,⟨⟨⟨Z261,Z4093,Z261,Z261⟩,(R u7 Z1146 7),Z2135,(R u57 Z3010 57)⟩,⟨Z485,(R u91 (R u75 Z1384 75) 91),Z2378,Z3359⟩,⟨Z776,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u50 Z2651 50),Z3823⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2806,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4016,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1053,(R u101 Z1936 101),Z2843⟩,⟨⟨(R u7 Z314 7),Z4123,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1189,(R u37 Z2284 37),(R Z3208 u125 125)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1527,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u65 Z840 65),Z1659,Z2692,Z3931⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1098 u30 30) u150 150),Z2011,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z344 7),Z4158,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1210,Z2340,(R (R Z3263 u123 123) u125 125)⟩,⟨Z689,Z1543,(R u57 (R u50 Z2490 50) 57),Z3611⟩,⟨Z901,Z1756,Z2753,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z161,Z4074,Z161,Z161⟩,Z1124,Z2054,(R u57 Z2924 57)⟩,⟨(R (R Z410 u11 11) u137 137),Z1231,Z2359,Z3317⟩,⟨Z761,Z1581,(R Z2616 u179 179),Z3691⟩,⟨(R u91 Z952 91),(R (R Z1844 u44 44) u164 164),Z2773,Z3975⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4099,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u71 Z1158 71),(R (R Z2142 u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R (R Z490 u73 73) u76 76),(R u91 Z1425 91),Z2385,Z3384⟩,⟨Z798,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u60 Z2655 60),Z3866⟩,⟨Z1016,(R u101 Z1895 101),Z2811,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4021 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1060,(R u101 Z1940 101),Z2857⟩,⟨⟨(R u71 Z321 71),Z4129,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1195,(R Z2299 u173 173),Z3231⟩,⟨Z659,Z1531,Z2469,Z3519⟩,⟨Z864,(R u37 (R u1 Z1678 1) 37),Z2700,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1102 u30 30) u150 150),Z2028,Z2901⟩,⟨⟨(R u71 Z364 71),Z4164,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1217,Z2344,Z3298⟩,⟨Z702,Z1553,(R u57 Z2503 57),Z3635⟩,⟨(R Z912 u114 114),Z1765,(R u50 Z2758 50),Z3960⟩⟩,⟨⟨⟨Z179,Z4080,Z179,Z179⟩,Z1128,Z2059,(R u57 Z2928 57)⟩,⟨Z447,(R u57 Z1254 57),Z2368,Z3322⟩,⟨Z768,Z1588,(R (R Z2642 u113 113) u123 123),Z3746⟩,⟨(R Z966 u67 67),Z1869,Z2788,Z3980⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,(R u71 Z1167 71),(R u107 Z2201 107),(R u57 Z3123 57)⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),(R (R Z1468 u30 30) u157 157),(R Z2404 u43 43),Z3390⟩,⟨(R (R Z805 u76 76) u79 79),Z1641,(R u50 Z2659 50),Z3899⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2819,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4025 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1962 7) 37),Z2866⟩,⟨⟨(R u7 Z335 7),Z4135,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1199,(R (R Z2325 u105 105) u125 125),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z675 u30 30) u142 142),Z1535,Z2476,Z3545⟩,⟨Z876,(R u50 Z1724 50),(R u37 Z2714 37),(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1108,Z2033,Z2909⟩,⟨(R u71 Z368 71),Z1222,Z2348,Z3305⟩,⟨(R u7 Z713 7),Z1562,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3661⟩,⟨Z918,(R Z1814 u67 67),(R u50 Z2765 50),Z3965⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4085,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u7 Z1137 7),(R u57 Z2083 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z458,(R Z1335 u89 89),Z2373,Z3328⟩,⟨Z772,(R u91 Z1597 91),Z2647,Z3757⟩,⟨Z976,(R u37 Z1876 37),Z2799,Z3985⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4110,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1174 71),(R u107 Z2250 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z605,(R (R Z1472 u30 30) u157 157),(R u107 Z2414 107),Z3449⟩,⟨Z811,Z1646,(R u50 Z2663 50),Z3909⟩,⟨Z1028,(R u37 Z1908 37),Z2830,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1049 u5 5),(R u101 Z1933 101),Z2837⟩,⟨⟨(R u7 Z306 7),Z4118,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1184,Z2276,(R u122 Z3195 122)⟩,⟨(R Z621 u5 5),(R Z1497 u125 125),Z2439,Z3488⟩,⟨(R u1 Z825 1),Z1656,Z2679,Z3921⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4033 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1089,(R u101 (R u71 Z1997 71) 101),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z341 7),Z4149,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1205,Z2335,(R (R Z3259 u123 123) u125 125)⟩,⟨Z682,Z1540,Z2485,Z3560⟩,⟨Z891,Z1734,(R u101 Z2736 101),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z158,Z4069,Z158,Z158⟩,Z1115,Z2051,(R u57 Z2921 57)⟩,⟨(R u1 Z395 1),Z1227,Z2355,(R Z3313 u124 124)⟩,⟨(R (R Z728 u11 11) u143 143),(R Z1578 u27 27),Z2607,Z3670⟩,⟨(R u91 Z945 91),(R (R Z1839 u44 44) u164 164),(R u50 Z2770 50),Z3970⟩⟩,⟨⟨⟨Z264,Z4094,Z264,Z264⟩,(R u7 Z1148 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z486,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2380,Z3372⟩,⟨Z777,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u60 Z2652 60),Z3824⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1889 101),Z2807,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4018 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,(R u101 Z1937 101),Z2850⟩,⟨⟨(R u7 Z315 7),Z4124,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1191,(R u37 Z2285 37),Z3211⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1528,(R (R Z2459 u64 64) u176 176),Z3501⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1666 1) 37),(R (R Z2694 u114 114) u124 124),Z3935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1099 u150 150),Z2023,Z2887⟩,⟨⟨(R Z360 u136 136),Z4160,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1212,Z2341,Z3292⟩,⟨Z696,Z1544,(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨Z902,(R Z1759 u114 114),(R u50 Z2754 50),(R Z3956 u76 76)⟩⟩,⟨⟨⟨Z162,Z4075,Z162,Z162⟩,Z1125,Z2055,(R u57 Z2925 57)⟩,⟨Z440,Z1233,Z2365,Z3318⟩,⟨Z762,Z1583,(R Z2618 u179 179),Z3694⟩,⟨(R u91 Z954 91),Z1865,Z2777,Z3976⟩⟩,⟨⟨⟨Z284,Z4100,Z284,Z284⟩,(R u71 Z1161 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z557,Z1431,Z2386,Z3385⟩,⟨Z799,Z1634,(R u60 Z2656 60),Z3868⟩,⟨Z1017,(R u101 Z1896 101),Z2813,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4022 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1067,(R u101 Z1941 101),Z2858⟩,⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1196,(R u101 Z2304 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z661,Z1532,Z2470,Z3521⟩,⟨Z865,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1103,Z2029,Z2906⟩,⟨⟨(R u71 Z365 71),Z4167,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,Z2345,Z3299⟩,⟨Z703,Z1555,(R u50 Z2547 50),Z3644⟩,⟨(R Z914 u114 114),(R Z1787 u43 43),(R u50 Z2760 50),Z3961⟩⟩,⟨⟨⟨Z180,Z4082,Z180,Z180⟩,Z1129,Z2060,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z451,(R (R Z1256 u26 26) u27 27),Z2369,Z3324⟩,⟨Z769,(R u91 Z1590 91),(R (R Z2644 u113 113) u123 123),Z3752⟩,⟨Z970,Z1870,Z2793,(R Z3981 u26 26)⟩⟩,⟨⟨⟨Z289,Z4104,Z289,Z289⟩,(R u71 Z1169 71),(R u107 (R u75 Z2203 75) 107),(R u57 Z3124 57)⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R (R Z1469 u30 30) u157 157),(R Z2408 u43 43),Z3415⟩,⟨(R (R Z806 u76 76) u79 79),Z1642,(R u50 Z2660 50),Z3901⟩,⟨Z1022,Z1905,Z2821,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4027 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),Z2869⟩,⟨⟨(R u7 Z336 7),Z4136,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1200,Z2329,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),Z1536,Z2480,Z3546⟩,⟨(R u50 Z877 50),(R u50 Z1726 50),(R u37 Z2716 37),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1109,Z2034,Z2910⟩,⟨(R u71 Z369 71),Z1223,Z2349,Z3306⟩,⟨(R u7 Z714 7),Z1563,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3663⟩,⟨Z921,Z1818,(R u50 Z2766 50),Z3966⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4086,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u7 Z1139 7),Z2117,(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩,⟨(R Z465 u26 26),(R u91 Z1372 91),Z2375,Z3351⟩,⟨Z773,(R Z1603 u79 79),(R u50 Z2648 50),Z3816⟩,⟨Z982,(R u37 Z1879 37),(R Z2800 u114 114),Z3986⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4112,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1175 71),(R u107 Z2251 107),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z609,(R Z1473 u157 157),(R u107 Z2420 107),Z3469⟩,⟨(R u1 Z814 1),Z1650,(R u60 Z2664 60),Z3911⟩,⟨Z1032,(R u37 Z1910 37),Z2832,Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2289522 ok2289522)
