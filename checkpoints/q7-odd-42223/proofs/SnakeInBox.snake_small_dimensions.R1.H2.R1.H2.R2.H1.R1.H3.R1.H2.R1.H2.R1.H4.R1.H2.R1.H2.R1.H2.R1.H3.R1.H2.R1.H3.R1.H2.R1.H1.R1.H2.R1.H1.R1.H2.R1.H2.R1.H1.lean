import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2480832 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139652204838996) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 876635) (lf 128108474212521)) (node (lf 5436219409) (lf 16040583343) (lf 120960776315090) (lf 2023651)) (node (lf 119309428072601) (lf 106115288719541) (lf 14967087323) (lf 3350935)) (node (lf 15101075617) (lf 106115691389105) (lf 9445746397716005191840) (lf 3309933))) (node (node (lf 4630814725) (lf 92919941079177) (lf 14027432133) (lf 9224444023324234498218)) (node (lf 14161240211) (lf 1466419) (lf 122609976631447) (lf 8523800663)) (node (lf 14832378011) (lf 12013887643) (lf 123709890928845) (lf 3211543)) (node (lf 15235113123) (lf 55531042086981) (lf 1876069) (lf 1245208))) (node (node (lf 9740205143287027277828) (lf 11745452195) (lf 14027432137) (lf 16040943791)) (node (lf 47832446984211) (lf 33538661834773) (lf 5973401673) (lf 2089211)) (node (lf 10805829783) (lf 69823216672799) (lf 12913288357932669026334) (lf 3277119)) (node (lf 6778298373) (lf 1630279) (lf 61029808136231) (lf 125356405981236))) (node (node (lf 112159850864772) (lf 3288719399) (lf 14295916691) (lf 1071986469257216176)) (node (lf 1253401) (lf 34638307581975) (lf 123709622509721) (lf 9445881521099197104318)) (node (lf 53330676293657) (lf 17114325167) (lf 53332690051105) (lf 3244369)) (node (lf 56627600613411) (lf 3837319124235667931144) (lf 57731273498665) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 1753174) (lf 1335429) (lf 1335429)) (lf 1035923583082487970) (lf 1925339) (lf 7449976939)) (node (lf 10805715081) (lf 35737416622121) (lf 1761367) (lf 2056403)) (node (lf 972878685320454294) (lf 106115288719513) (lf 14967070875) (lf 3326217)) (node (lf 123708011454609) (lf 869299194036617376) (lf 1859683) (lf 3285391))) (node (node (lf 11074117765) (lf 101716705222821) (lf 15906480325) (lf 1639370194860933196)) (node (lf 46732801122323) (lf 3691405347) (lf 9076798002144061571222) (lf 7986667575)) (node (lf 14765211788) (lf 137451705548954) (lf 1008927827197329612) (lf 3277083)) (node (lf 29139809902627) (lf 117111747322053) (lf 468429893160960036) (lf 109962437656616))) (node (node (lf 110511187370117) (lf 4094042155) (lf 14027399313) (lf 140203773452463)) (node (lf 10256777044239291965458) (lf 29140413874196) (lf 53332287332377) (lf 69827243663455)) (node (lf 12819095707) (lf 12953575607) (lf 123710025195679) (lf 3211591)) (node (lf 125906229436579) (lf 179227241136199) (lf 4353927054535982366758) (lf 109963377180726))) (node (node (lf 1302673) (lf 4228243499) (lf 981902380739747986) (lf 1007735)) (node (lf 18143619751945) (lf 531454995955236886) (lf 119311307448473) (lf 17249067201)) (node (lf 10625756967207516225552) (lf 9371810785588483047582) (lf 436900846807679008) (lf 3293523)) (node (lf 30239724199971) (lf 114912455614601) (lf 7047258185) (lf 116561655005256)))) (node (node (node (node (lf 872488965) (lf 1835104) (lf 872488965) (lf 872488965)) (lf 26940786647049) (lf 6241787981) (lf 7449960491)) (node (lf 1204243) (lf 35737416572945) (lf 4353854988144777773126) (lf 1728691)) (node (lf 155037179559963) (lf 101716973658265) (lf 1810525) (lf 3162383)) (node (lf 3422871587) (lf 9445602264933327044768) (lf 7181492323) (lf 3187075))) (node (node (lf 1122313) (lf 6789194545579406164104) (lf 15906480269) (lf 1957999)) (node (lf 46732801122309) (lf 12148170915) (lf 1777753) (lf 16577781975)) (node (lf 6375612447) (lf 173727132655668) (lf 53332690034719) (lf 3260711)) (node (lf 3557105701) (lf 125907571875973) (lf 1062977070778040516) (lf 126455112319016))) (node (node (lf 110512261177481) (lf 7315365937) (lf 5839167571) (lf 17248936169)) (node (lf 118208171548823) (lf 12349513906) (lf 6510288969) (lf 572024230805094462)) (node (lf 14966841503) (lf 106115691372719) (lf 140202699612375) (lf 3342663)) (node (lf 125906229436549) (lf 15436792007) (lf 9076870068535266394278) (lf 125356540198966))) (node (node (lf 1187857) (lf 11879702695) (lf 414379549934633028) (lf 1007715)) (node (lf 396334361072533512) (lf 135802505322647) (lf 977398781112287384) (lf 3162371)) (node (lf 106113677910169) (lf 35738356162593) (lf 141302345490653) (lf 3277149)) (node (lf 10847144907794660253730) (lf 8560262142083443769540) (lf 15638257893) (lf 126457259802696)))) (node (node (node (node (lf 2483134469) (lf 1884262) (lf 2483134469) (lf 2483134469)) (lf 468400752277372936) (lf 7315497029) (lf 15906726059)) (node (lf 5570224147) (lf 106114751733905) (lf 119311441748167) (lf 974951)) (node (lf 10671579283) (lf 864792845495894168) (lf 1567303803656110156) (lf 3293455)) (node (lf 11476967587) (lf 55530505183301) (lf 15369789603) (lf 109961363914776))) (node (node (lf 40133852274697) (lf 8560118009301034123400) (lf 53331750395921) (lf 1648378493627318318)) (node (lf 47830433718291) (lf 12282388627) (lf 48934106603545) (lf 8523833451)) (node (lf 6375596055) (lf 69823350956087) (lf 69825364451415) (lf 3309867)) (node (lf 55528894308389) (lf 125908377182341) (lf 1062977070777794724) (lf 109963242962996))) (node (node (lf 1207006482650996740) (lf 486421748326416420) (lf 5839151123) (lf 16040730801)) (node (lf 819742003801809042) (lf 1499191) (lf 123709622509781) (lf 140203773386943)) (node (lf 53328528793625) (lf 140200686117023) (lf 1144037465621479582) (lf 3260747)) (node (lf 1026919682161262724) (lf 44535120453641) (lf 9076870067985174806694) (lf 109964048269376))) (node (node (lf 3288473609) (lf 12819226795) (lf 121510599237843) (lf 811059)) (node (lf 101715094462601) (lf 9076653869361651925142) (lf 6241869907) (lf 3252619)) (node (lf 12953329817) (lf 35738289143840) (lf 141302345474257) (lf 3277151)) (node (lf 127004935774371) (lf 8560262142083443769480) (lf 15638257833) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 123159664394326) (lf 286725) (lf 286725)) (lf 127005875298467) (lf 181426532859980) (lf 15638012073)) (node (lf 2951695242168969035784) (lf 1450033) (lf 118761551708356) (lf 2023635)) (node (lf 119309428007049) (lf 101717107974313) (lf 14832853203) (lf 3178761)) (node (lf 106113677861009) (lf 141300197744817) (lf 9445746397716005126304) (lf 3162479))) (node (node (lf 9463472261) (lf 128104447402149) (lf 14832771277) (lf 1941613)) (node (lf 945853788618670227) (lf 3691421747) (lf 122609976533143) (lf 8523800631)) (node (lf 14832328845) (lf 104465551409306) (lf 15101305045) (lf 3227927)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 57731139018789) (lf 98967321215016))) (node (node (lf 9740205152083120300036) (lf 15772016811) (lf 15101206733) (lf 17114718439)) (node (lf 47832447049751) (lf 33538661720085) (lf 5973401625) (lf 2056427)) (node (lf 12819112095) (lf 11732417495893667069982) (lf 12913288357382577635358) (lf 3350935)) (node (lf 55528894275589) (lf 56630687899719) (lf 4353927054535982596166) (lf 1474612))) (node (node (lf 253969) (lf 4228259887) (lf 14698602707) (lf 1153052362329948336)) (node (lf 18143619768341) (lf 279253416822489110) (lf 119311441666201) (lf 9445881518900173848766)) (node (lf 53330676293649) (lf 17114325151) (lf 436900847076180048) (lf 3342673)) (node (lf 30239724216359) (lf 3837319128084159971336) (lf 7047274569) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (lf 1035927981531652258) (lf 15705260236) (lf 7315742763)) (node (lf 11879587985) (lf 4362477609) (lf 52232641470487) (lf 2056371)) (node (lf 972878684850667656) (lf 101717107875993) (lf 14698569883) (lf 3178765)) (node (lf 1335331) (lf 1153027620231119024) (lf 6913040483) (lf 3309935))) (node (node (lf 13221601413) (lf 97318121808009) (lf 13758931085) (lf 15906726117)) (node (lf 29138736029701) (lf 3691405331) (lf 9076770979996205891734) (lf 17114783975)) (node (lf 14765260940) (lf 137450900242586) (lf 1826911) (lf 3178785)) (node (lf 55528088969251) (lf 125907840344261) (lf 486444291670442020) (lf 116559507521576))) (node (node (lf 110512261111941) (lf 7315365931) (lf 15101206673) (lf 1144045712696983726)) (node (lf 100615582834835) (lf 32988905898004) (lf 5973385289) (lf 69827243663423)) (node (lf 14966579355) (lf 12953575599) (lf 140202833862871) (lf 3227975)) (node (lf 99517145063557) (lf 127008023060679) (lf 135805324288167) (lf 116560447045686))) (node (node (lf 1433745) (lf 4228243495) (lf 1744981) (lf 974947)) (node (lf 396334361072549908) (lf 531458844581478422) (lf 123709622395033) (lf 141304358772929)) (node (lf 10805829785) (lf 1581121) (lf 436899747296051232) (lf 3178845)) (node (lf 56628540137507) (lf 119310502125705) (lf 7047258153) (lf 117661166649416)))) (node (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (lf 216195324652584968) (lf 7315529805) (lf 4501501009324950700074)) (node (lf 1543675923) (lf 106114751783081) (lf 4353854988144777773078) (lf 1126035161941164210)) (node (lf 1302683) (lf 106115288604825) (lf 53332555817045) (lf 3211535)) (node (lf 3422904355) (lf 1153027619828400288) (lf 6913024035) (lf 3219847))) (node (node (lf 22541666164741) (lf 8560118009301034123428) (lf 8707854109071898083468) (lf 69826438324327)) (node (lf 10182981044251920580612) (lf 12148170899) (lf 53332287348821) (lf 16577781943)) (node (lf 2080595991) (lf 1564735) (lf 69825498701911) (lf 3309863)) (node (lf 2751766533) (lf 125908377247941) (lf 1062977070778040484) (lf 1376296))) (node (node (lf 110512261243017) (lf 4093943821) (lf 6107603027) (lf 16040927409)) (node (lf 118209782161559) (lf 101167217918116) (lf 53332287234073) (lf 572024230804963390)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 140202699579551) (lf 3162443)) (node (lf 810740302977712260) (lf 1646665) (lf 8781695141208057757862) (lf 126456051843126))) (node (node (lf 1140957193) (lf 12819243183) (lf 414379549934632980) (lf 1007699)) (node (lf 88520954929289) (lf 135801968320663) (lf 1008925627905540248) (lf 3187075)) (node (lf 123705863954585) (lf 35738221944865) (lf 123710025179345) (lf 3342685)) (node (lf 10847144912193109418018) (lf 7969930299079227113608) (lf 128108608659657) (lf 1638472)))) (node (node (node (node (lf 4630618117) (lf 139653412798566) (lf 4630618117) (lf 4630618117)) (lf 468400752277356552) (lf 7315628109) (lf 16846282987)) (node (lf 3025491222364862709779) (lf 12953460905) (lf 122610110881991) (lf 974935)) (node (lf 120407194820755) (lf 864792845361676440) (lf 123709890978005) (lf 3326223)) (node (lf 12013838499) (lf 55531042054213) (lf 15772475619) (lf 116558433779736))) (node (node (lf 40134926016521) (lf 8560118009301034107016) (lf 53331750363153) (lf 1648386740300103726)) (node (lf 30238650343447) (lf 1466531) (lf 53332287348809) (lf 8523833435)) (node (lf 6375858207) (lf 69823350956079) (lf 52232909938719) (lf 3277117)) (node (lf 55528088969221) (lf 954875284611965060) (lf 1892455) (lf 116560312827956))) (node (node (lf 9731940485) (lf 486415150853947404) (lf 12470404365078758055954) (lf 15638077617)) (node (lf 963857191877664914) (lf 34638307680295) (lf 119311441764553) (lf 9445881521099734106334)) (node (lf 53330676293663) (lf 12819292335) (lf 1144036915530088606) (lf 3342667)) (node (lf 1026919682362613892) (lf 44535120437257) (lf 1908841) (lf 116561118134336))) (node (node (lf 5435957257) (lf 16040452267) (lf 119311307530437) (lf 679987)) (node (lf 119307280507017) (lf 9076626847213796245654) (lf 8255152219) (lf 3260675)) (node (lf 15100813465) (lf 292768064666468384) (lf 123709622460577) (lf 3318163)) (node (lf 100617059377319) (lf 8560262142083443753096) (lf 128108608430249) (lf 125358553464916))))) (node (node (node (node (node (lf 141839281831940) (lf 125358687682646) (lf 141839281831940) (lf 141839281831940)) (lf 127005875364007) (lf 1794253) (lf 1049465172316979368)) (node (lf 10805715085) (lf 3288719401) (lf 120960574963908) (lf 2023603)) (node (lf 828750302635278472) (lf 101717107974297) (lf 14832853147) (lf 3211529)) (node (lf 123705863905425) (lf 106115288670369) (lf 9445746397715736690848) (lf 3211631))) (node (node (lf 11074084997) (lf 97318121824393) (lf 15906513101) (lf 7315742821)) (node (lf 29138736029715) (lf 3557187619) (lf 9076798002144061571270) (lf 7986798679)) (node (lf 10738679948) (lf 137451705614506) (lf 15101305037) (lf 3277079)) (node (lf 1351717) (lf 11953868503918762827780) (lf 486445941139456068) (lf 100066832859176))) (node (node (lf 84122371432581) (lf 15771984035) (lf 15101206729) (lf 16040911023)) (node (lf 10256632915856673923090) (lf 32988906012708) (lf 53332287332425) (lf 2056411)) (node (lf 14966595743) (lf 11732696719620923834398) (lf 123710025195735) (lf 3178821)) (node (lf 99517145063587) (lf 179226167279687) (lf 4353927054535982596134) (lf 139650057355316))) (node (node (lf 385055) (lf 7449485359) (lf 14430134419) (lf 1153052362061512880)) (node (lf 13745439023113) (lf 531458844581576742) (lf 123709622493385) (lf 9408965512754617893054)) (node (lf 10625612834976808763408) (lf 140200551833775) (lf 436900847076180000) (lf 3227987)) (node (lf 56628003282983) (lf 3837319128084159954952) (lf 7047274537) (lf 1572928)))) (node (node (node (node (lf 10872832132) (lf 125359358771296) (lf 10872832132) (lf 10872832132)) (lf 1384489) (lf 1679437) (lf 7449960547)) (node (lf 14027202705) (lf 3288670225) (lf 47834326425623) (lf 1859795)) (node (lf 7969822190145161576584) (lf 106115288703145) (lf 16846119067) (lf 3195149)) (node (lf 2617548835) (lf 1153027620231119008) (lf 7181475939) (lf 3342703))) (node (node (lf 13221798021) (lf 128104984289445) (lf 15906611405) (lf 15906676941)) (node (lf 46730922074117) (lf 12282405043) (lf 9076798002144061472918) (lf 17114783959)) (node (lf 2214846487) (lf 1126004372394033306) (lf 53332690034775) (lf 3211559)) (node (lf 3557072931) (lf 125908377215173) (lf 486445941139210276) (lf 117659019165736))) (node (node (lf 92919001391241) (lf 4094042149) (lf 1008921229187940496) (lf 17248936173)) (node (lf 118207768879251) (lf 101716973740197) (lf 48933972287513) (lf 69826438225983)) (node (lf 12819095703) (lf 12953575583) (lf 123710025162911) (lf 3260743)) (node (lf 125906229469349) (lf 14362935495) (lf 135805726941351) (lf 117659958689846))) (node (node (lf 1433759) (lf 7449468967) (lf 46734814781461) (lf 974931)) (node (lf 396330512580509704) (lf 100617327796375) (lf 1008925627905638600) (lf 17248821441)) (node (lf 12953329823) (lf 35738356260913) (lf 123710025212121) (lf 3195229)) (node (lf 56628540203047) (lf 128106595147913) (lf 57731139051561) (lf 123158724870216)))) (node (node (node (node (lf 2483101701) (lf 1867876) (lf 2483101701) (lf 2483101701)) (lf 468400752277372964) (lf 5436448781) (lf 16040960235)) (node (lf 5570207763) (lf 11879702697) (lf 4353827965996922093590) (lf 2023543)) (node (lf 1269907) (lf 864792845495992488) (lf 53332555767885) (lf 3244303)) (node (lf 3615787041520735256611) (lf 1613893) (lf 15504023779) (lf 92369177608216))) (node (node (lf 40134925950981) (lf 8560081976655523119240) (lf 1712209) (lf 69826438324271)) (node (lf 1237015) (lf 1499315) (lf 48934106603593) (lf 16577650871)) (node (lf 6375596059) (lf 35738356211759) (lf 53332690001951) (lf 3326247)) (node (lf 6778331173) (lf 117111747289221) (lf 1044961022799544484) (lf 100067638165556))) (node (node (lf 900812294115631236) (lf 7315365925) (lf 5704933395) (lf 17248936145)) (node (lf 118209782145171) (lf 12148162724) (lf 6510288921) (lf 572024230268092478)) (node (lf 1318945) (lf 140200686117047) (lf 1144037465621479638) (lf 3195211)) (node (lf 1026919682362613922) (lf 44535120453701) (lf 9076843046387410583718) (lf 1490998))) (node (node (lf 2214731789) (lf 16040468655) (lf 396363501956268052) (lf 1007667)) (node (lf 101715631349911) (lf 7010591510958326464662) (lf 1794139) (lf 3195139)) (node (lf 123708011454623) (lf 292768064666468384) (lf 123709890961617) (lf 3211615)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 128108608659625) (lf 139651399532616)))) (node (node (node (node (lf 2483200005) (lf 2080894) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 6241755149) (lf 16040943787)) (node (lf 10403111059) (lf 11879653521) (lf 122610110881943) (lf 974903)) (node (lf 14698143899) (lf 12819259547) (lf 15101305051) (lf 3178773)) (node (lf 11476983971) (lf 46734143692805) (lf 15504007331) (lf 117657945423896))) (node (node (lf 40134926082057) (lf 1400875) (lf 1513254010118275088) (lf 16040943847)) (node (lf 47830836387863) (lf 1466515) (lf 6510288983) (lf 17114816747)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 69825364418591) (lf 3211583)) (node (lf 3557072901) (lf 1026932878649892996) (lf 61029942616135) (lf 117659824472116))) (node (node (lf 13758505101) (lf 486421748326416396) (lf 14430150867) (lf 1153052362330144976)) (node (lf 963870386419859607) (lf 34638307680279) (lf 119311441764505) (lf 9445881521099734106302)) (node (lf 35736342700049) (lf 12819292319) (lf 1843297) (lf 3178833)) (node (lf 1368103) (lf 3837319128084159971396) (lf 7047274597) (lf 117660629778496))) (node (node (lf 3288604689) (lf 12819226791) (lf 121510599237829) (lf 549504032302579762)) (node (lf 119309428007063) (lf 9076653869361651826838) (lf 6376087635) (lf 3285391)) (node (lf 12953329809) (lf 35738289045536) (lf 9445746397716005191888) (lf 3342687)) (node (lf 127005338443943) (lf 745549) (lf 15638241481) (lf 126458065109076))))) (node (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 819750800968704162) (lf 1925325) (lf 1925227)) (node (lf 11879456909) (lf 4362477615) (lf 120960776315076) (lf 2056419)) (node (lf 972865490711134344) (lf 106115288719529) (lf 14967070931) (lf 3227913)) (node (lf 123708011454617) (lf 141300197630113) (lf 9445746396616225063072) (lf 3244399))) (node (node (lf 13221568645) (lf 101716168335497) (lf 14832738501) (lf 7315693645)) (node (lf 46730922074131) (lf 3557187603) (lf 8191327264458147414166) (lf 7986798647)) (node (lf 14765260954) (lf 137451705614490) (lf 14832804045) (lf 3326231)) (node (lf 2751766563) (lf 11953940561512800755716) (lf 486445941139456036) (lf 105564391079976))) (node (node (lf 92919001325701) (lf 128654538793122) (lf 123709085524113) (lf 17114718383)) (node (lf 10256777031044749778962) (lf 32988906012692) (lf 6510288981) (lf 2089087)) (node (lf 10671579287) (lf 11732696719070564040734) (lf 140202833862875) (lf 3227973)) (node (lf 125905424130211) (lf 179227241021511) (lf 4353900032388126785574) (lf 105565330604086))) (node (node (lf 148437157003280) (lf 3154468903) (lf 14698569875) (lf 1153051262549885104)) (node (lf 18143619768329) (lf 531458844581576726) (lf 123709622493337) (lf 17249067233)) (node (lf 10625756950164884619280) (lf 140200551833759) (lf 436900847076114464) (lf 3277139)) (node (lf 56628540153895) (lf 119310502125765) (lf 57731273269289) (lf 139650862661696)))) (node (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 26940786663433) (lf 5436448837) (lf 8255299691)) (node (lf 7674638256168252833928) (lf 4362477585) (lf 52232641372183) (lf 1859763)) (node (lf 972878685320454280) (lf 106115288703129) (lf 9224371956933029675162) (lf 3244301)) (node (lf 2886000675) (lf 1153027620231053472) (lf 6778806307) (lf 3252619))) (node (node (lf 882795696314450053) (lf 128105521160357) (lf 14832738445) (lf 130307833233612)) (node (lf 46732801155093) (lf 1482931) (lf 9076798001593970114710) (lf 17114783927)) (node (lf 4228128799) (lf 4362575925) (lf 69825498701915) (lf 3227943)) (node (lf 6778298403) (lf 117111478853765) (lf 128108474179749) (lf 123156577386536))) (node (node (lf 110511187435657) (lf 7315267621) (lf 1728595) (lf 16040960177)) (node (lf 100615985504407) (lf 101167217918116) (lf 5973385241) (lf 572024230805094494)) (node (lf 14966579351) (lf 17114341567) (lf 140202833862815) (lf 3293511)) (node (lf 125905424130181) (lf 15436677319) (lf 9076870068535266394310) (lf 123157516910646))) (node (node (lf 11678236816) (lf 7449600047) (lf 51132995510293) (lf 974899)) (node (lf 396334361072549896) (lf 105015642742935) (lf 1008925627905638552) (lf 141304291655872)) (node (lf 15100813471) (lf 35738356260897) (lf 123710025212113) (lf 3244381)) (node (lf 10846928735012546469922) (lf 128107668906121) (lf 7047028777) (lf 125357748158536)))) (node (node (node (node (lf 4630585349) (lf 139653278580836) (lf 4630585349) (lf 4630585349)) (lf 468396903785332744) (lf 6241755205) (lf 15906726115)) (node (lf 3422740499) (lf 12953460911) (lf 4353854988144777674774) (lf 1040503)) (node (lf 1794203) (lf 833265998702641304) (lf 1567305453124927564) (lf 3260687)) (node (lf 11208532131) (lf 46734412161093) (lf 15772459235) (lf 100065759117336))) (node (node (lf 22541666230281) (lf 8560118005452542083208) (lf 53331750395977) (lf 69826438291503)) (node (lf 30238247673875) (lf 12282388643) (lf 5973401685) (lf 2056315)) (node (lf 4228112407) (lf 35738356211743) (lf 69825498701855) (lf 3195179)) (node (lf 29139809902597) (lf 125907840311429) (lf 1062975421309026468) (lf 105565196386356))) (node (node (lf 1155085) (lf 270242368740163596) (lf 6107619411) (lf 17248936113)) (node (lf 118209782210711) (lf 12349513892) (lf 5973286937) (lf 572022031244836926)) (node (lf 35736342749209) (lf 140200686117039) (lf 1008928926708973726) (lf 3244363)) (node (lf 1026913085091496068) (lf 40136939708425) (lf 9076870068535266164902) (lf 139650191573046))) (node (node (lf 2214731785) (lf 11745452199) (lf 414379549934518292) (lf 811091)) (node (lf 119307817394327) (lf 9076653869361651925158) (lf 6376104027) (lf 3227907)) (node (lf 10805780625) (lf 35738289143856) (lf 123709890961569) (lf 3244383)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 15638257865) (lf 117661971955796)))) (node (node (node (lf 4630683653) (lf 101716168335525) (lf 7315496973) (lf 15772442795)) (node (lf 12013723795) (lf 12953460881) (lf 119311441649815) (lf 8523800679)) (node (lf 14698111123) (lf 12819194011) (lf 14832853205) (lf 3195157)) (node (lf 15235080355) (lf 55530236715013) (lf 15772442787) (lf 123155503644696))) (node (node (lf 9740061028098951421956) (lf 1342130966160039970) (lf 1513262256791060496) (lf 17114718443)) (node (lf 47832447000599) (lf 1482805) (lf 53332287348761) (lf 17114816731)) (node (lf 10805829787) (lf 69823216672815) (lf 12913153249393756520478) (lf 3244351)) (node (lf 6778429477) (lf 1026937276964839556) (lf 61029808365639) (lf 123157382692916))) (node (node (lf 13758472325) (lf 486421748326367244) (lf 14698586323) (lf 1153052362330144944)) (node (lf 963870386419851410) (lf 30239992635415) (lf 123709622509769) (lf 9445881521099733975230)) (node (lf 53328528744465) (lf 17114325175) (lf 53332690051153) (lf 3211601)) (node (lf 30239321546787) (lf 3246987285079943315464) (lf 57731273498697) (lf 123158187999296))) (node (node (lf 5436088337) (lf 16040452263) (lf 990910679573217476) (lf 2056439)) (node (lf 101715631349897) (lf 9076653868811560468630) (lf 8255168603) (lf 3326211)) (node (lf 15100813457) (lf 35738154827808) (lf 8302034753247350751392) (lf 3195245)) (node (lf 127005875314855) (lf 876621) (lf 15638241449) (lf 1736788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe240fc3ad08fd 0x1fb2410c7f7097a 0x1faa411c8030982 0x208e41184bd09a2) (w 0x2096249867b05cd 0x209e0618535066e 0x79c2e2867905c9 0x17e40ff82389053)) (q (w 0x7140e5800c9057 0x5fc0b7806e905b 0x20c61b1806e905f 0x1bfa419c3130725) (w 0x199237fc0050e02 0x1d5a41ac44b053a 0x1420186f70f1e 0x20e615182c6906f))) (q (q (w 0x1bde00286f90ded 0x19c37a87930e25 0x6d42d346f9800a 0x1a4a41ec58b1077) (w 0x112c2c1446788ce 0x21060b08378907f 0x8e2421c1b90589 0x20a2422c29d009a)) (q (w 0x69416248298d4e 0x21260f382e4908f 0x212e0ba818900dd 0xb12426c19d0415) (w 0x6c4162484f837e 0x19c380871a90a3 0xba238dc7510e03 0x214e35385c50cf2)))) (q (q (q (w 0x10c38887910e05 0x17943f8485580ce 0x216622e84a490af 0x171242dc4c30fd5) (w 0x27406c485d83ce 0x17d42e8485f828e 0xacc16848618b2a 0x219622e84aa90c7)) (q (w 0x11ee346847b0b69 0x1d52433c3950905 0x19c20187130f26 0x1cc63c4873090d3) (w 0x8da435c29b0cc9 0x21b63008311039a 0x28a437c5fd0f81 0x11141fc487188c2))) (q (q (w 0x1cde3c9873690e7 0x21d625b845108e9 0x120243bc68d0905 0xac4167487988be) (w 0x8e40cb81d8859f 0xa4c03741d98476 0xa4c0fd823890f7 0x21fe1a882f490fb)) (q (w 0x9cc440c14300dd 0x221634282fc9107 0x21fe0fd887f06a2 0xb22443c34d00dd) (w 0x1abc36e48898546 0x17742d4488b86aa 0xeb42da488d8b16 0x224633f8326911f))))) (q (q (q (q (w 0x1ac4255489385f2 0x1e243a648958796 0x8da44bc7250e9b 0x1ab4255489983fe) (w 0x9e4037489b88ba 0x227e0fd806e913b 0x8ea450c34905f1 0x180c451c239032e)) (q (w 0x229e3468480914b 0x95c12f860b047d 0x7ec1ad82f48c17 0x22ae1af82f89153) (w 0x2272456c5890b51 0x50e193832b0286 0x221a44ec5330da5 0xd7444948878696))) (q (q (w 0x2072449c2b50226 0x117424048af8d82 0xce445783269163 0x1ab436f48b38666) (w 0x4c16548b58a96 0x22e614d8388916f 0x54a418c3611061 0x1abc17c48bb8226)) (q (w 0x22fe0e682d4917b 0x16ca460c7550805 0xf2c25748c38b32 0x231e1d685b0918b) (w 0xc9a464c27d0471 0x1992465c11306ba 0x1b4a466c647052a 0x1b52467c66f0cea)))) (q (q (q (w 0x11d236ac6d70cd2 0x234616386d78cf6 0x234e1f0807b07b9 0x156246ac4510925) (w 0x169246bc14b0a12 0xdf246cc6090c1a 0xf3246dc07900ee 0x1bd246ec3d10bf6)) (q (w 0x162c2d348df8f26 0x1bcc3a9840291c3 0x22c13a806e8de7 0xa7c14b806e84eb) (w 0x238e1d4847e8ea7 0x23962e786870db9 0xfde02483af07ed 0x18ac473c5970b61))) (q (q (w 0x23ae14a806e91d3 0x1292476c0cf00dd 0x16d2477c54508c6 0x16d2478c1cf0772) (w 0x23ce2ca83ad0be6 0x1c7247ac3b308fd 0x1405986f10f22 0x1c5c3c487408e3b)) (q (w 0x23de03383470e83 0x60c14c83130721 0x75400481da91f3 0xad41a4832683ab) (w 0x23ee05782ca83b7 0x23f60f385e7042d 0x178447fc1e70429 0x240e2fa82329203)))))) (q (q (q (q (q (w 0x1752424c6a71091 0x165435883cb0be6 0x241e06982fa920b 0xeea484c0d30211) (w 0x16cc2da8429004e 0x19c42d34237846e 0x242e05a80ea8853 0x3b2486c3b10b69)) (q (w 0x1d62487c03d09ae 0x86a37ec4030dfa 0x7dc17b47598366 0x244e07982309223) (w 0x11d248ac0af0591 0x17d42d94917815e 0x34c18582f89233 0x247634c881a9237))) (q (q (w 0x247e266803d01e1 0x11da490c33305ed 0x11d2491c4c50736 0x3aa492c5a90cee) (w 0x852493c4c902c2 0x34c255492983ba 0x24b6344867f1257 0x11c2497c58b0b49)) (q (w 0x1d5c201493188a2 0x1f5e34e87d68eaf 0x16ca499c0d505f5 0xa2c10d49358be2) (w 0xeac2fe85b0926f 0x24ee22884729273 0xf8249ec1ff05ed 0xdfa49fc485072a)))) (q (q (q (w 0x162c2e149418516 0x1c4e38980669287 0xb9a4a2c3c30b8d 0x171a4a3c0bf0d52) (w 0x19ec239494983c2 0x24ba4a6c2c91297 0x6e4444492f8736 0x2ec05b86f8929f)) (q (w 0x254e339847292a3 0x120a4aac0af01e1 0x76a4abc2d30d22 0xfac25749598d86) (w 0x9f444043eb8952 0xf8a440c2fb05f2 0x136c240495b8876 0x89c17f495d88ba))) (q (q (w 0xa8c174422785f2 0x25860ee82fe92bf 0x100a4b1c2af05a9 0x118c2ac475b8eb6) (w 0x21fa4b2c4ab095a 0x10bc294487f860e 0x10be09381250a06 0x259e35586430b9d)) (q (w 0x3b2383c78f0e0d 0x14c11c4969816e 0x1d1e3c7874692d7 0x1bc63c886f10009) (w 0x25b622b852d0921 0x25be14e80510471 0xb1a4b8c61d048d 0x16544b3494b9296))))) (q (q (q (q (w 0x25ce05a84a892cf 0xe4a4bac66f058d 0x102429449778532 0x25ee228849492f3) (w 0x16ca4bec34f071d 0x17fc4bfc62b0b2e 0x1b8c33f86e09303 0x1b8e026808e8dc3)) (q (w 0xd9e1b2836700dd 0xb1243dc29910f5 0x26160d889838546 0x1ec242bc8570f51) (w 0x215e42b85ef0bc6 0x1ba4c3c39507e1 0xfc24c4c35306a2 0x24724c5c4270846))) (q (q (w 0x1404252491d8d2e 0x18c436845038a06 0x10b430a840a931b 0x26463328667131f) (w 0xe32484c3091211 0x265618489938692 0xbe417b80cf113d 0x19dc23685a8932f)) (q (w 0x114425b847088db 0x266e01883f89333 0xb924cec333071d 0x1a743e6499f8546) (w 0x12dc40149a18d36 0xa8c42449a3898e 0x131c267879e934b 0x1f5e34b87d68f3f)))) (q (q (q (w 0xc8e194868b0645 0x171a194c64311c9 0x1e2438b48e5891e 0x1d063a080668e2f) (w 0xc408349a7868a 0x12b24d5c0b51353 0x12b24d6c6b10796 0x1caa253c4a70d06)) (q (w 0x594256c7110f22 0xf54248416580ce 0x12b4033472b8ac6 0xaec4b886dc895b) (w 0x44c19183270d0a 0xd3c14b86e90ea6 0x11b423849af8d82 0x14f429c88689363))) (q (q (w 0x26ce05788388a73 0x25324bec9af12f9 0x14c08749af815e 0x26de06984a6936b) (w 0x26ba4dcc68b05ed 0x35c17c49af899e 0x33c44949bb8d6a 0x1d543c98784937b)) (q (w 0xc92201c4030c72 0x19e416447558d86 0x169a4e0c5a7137f 0x1a1c2e849c38cf2) (w 0x271e05782c6938b 0x16b2441c08b1105 0x79c10b49c98736 0x1bd637a80049397))))))) (q (q (q (q (q (q (w 0xd0a4e6c0bf05d1 0x1b0437243438e82 0x237c39047418d5e 0x1c5c03348df800a) (w 0x273e05f84928e2f 0xf2c2e749d188a2 0x162c2e249d38d62 0xd54374839093ab)) (q (w 0x9ee13d897093af 0x2132410c9a31041 0xd7c3a0484d84ee 0x21b6029886c8e83) (w 0x22a243ec30710f9 0x177447048a9856a 0xfde27483f691c3 0x25524b7c60312dd))) (q (q (w 0x12e44e84955899e 0x20f62f0883c92e3 0x209a4d1c4b71275 0xc2c4cb48278d52) (w 0x1cae25d872a932f 0x19a002c6fb0009 0x1c4403346fb8e2a 0x19e38c80668e23)) (q (w 0x116a38ac76708b5 0x1da422d47198eca 0x1d963c8878288b7 0x1c32388c7910e21) (w 0x1e4c38f470d8f26 0x1d9e3c9876c8e3f 0x1bd23b4c7930efd 0x1e4c46046f58f26)))) (q (q (q (w 0x1d2e3c7874a8edb 0x1cba391c78f0e45 0x1e3c38c472f8f1e 0x163c480048e33) (w 0x19a3a7c77b0e9d 0x1dec22d40678ef6 0x1c263a1870888b7 0x1cd2393c7430e4d)) (q (w 0x1aa44b847358e86 0x1dee374897c8e87 0x323bfc2bb0019 0x1a042eb4783823e) (w 0xa8c17345d38ba6 0x1e3e34884848f13 0xc8a3c8c2bb0655 0x1e4e443806f0226))) (q (q (w 0x1c5437f858f0cf9 0x14bc299875b0dfa 0x224634288908dff 0xad41af86c10649) (w 0x1b143c183269183 0xa9415386f68f07 0x45c36281da92e3 0x13c224808e92fb)) (q (w 0x1dfe15e877e93a3 0x1e624ecc5970d25 0x1e724edc4d509a2 0x1e624eec4c109ae) (w 0x143a42dc9dd10b6 0x134037450f8d8a 0x112c373858693bb 0x51c04e80de93bf))))) (q (q (q (q (w 0x278e0da821a93c3 0x85a4f2c71b0791 0x25424f3c1df034e 0x12924f4c1e303be) (w 0xac400649eb8d1a 0x19c3c5863893db 0x27c622a847293df 0x26e22a80b70135)) (q (w 0x27ce01b815f01e1 0x27d6297853710d1 0x27de2f6839b1249 0x17844fcc58b0b8d) (w 0xf1a4fdc6a703ce 0x22724fec6fb0e96 0x10dc4fa489d8d42 0x14543ad49ff8876))) (q (q (w 0xe6c2d44a018a26 0x28160e8890c9407 0x1bce21e86f30eb9 0x281e2c585e10b4d) (w 0x282619d833d0df5 0x173a505c5370191 0xbfa506c3c10c62 0x11ca507c1dd016a)) (q (w 0x7ca508c4530a26 0xe8c37a4a138e5e 0x12b40b44a1588ea 0x4bc09886d282d3) (w 0x237e46f80c8942f 0x11ca50cc5330191 0xdf250dc45309ee 0x85250ec29102ba)))) (q (q (q (w 0x105c28b4a1f8506 0x14fc228887508e6 0x1c4438b876b0ef2 0x1dc428b453f9436) (w 0x105c23a476b8dfa 0xe9c43a447588e6 0x104420784769437 0xb5c15683189443)) (q (w 0xc041684a2385aa 0x164c2e34a25855a 0x28a62898564944f 0xdf2515c03d042d) (w 0x862516c21b01d2 0x1daa517c215002a 0x574078476b88ea 0xccc4b04a31806e))) (q (q (w 0x3aa51ac2151467 0x6ac2d34a37826e 0x27060dc89c08357 0x28e61a0833f0e25) (w 0xe3a51dc69d0f69 0x1a6c46a4a3d8506 0x2906146821a947f 0x862521ca0f0431)) (q (w 0x86a522c21b031a 0x162523c0330376 0x96420fc257083e 0x292e1e285c69493) (w 0x1bea521ca4301dd 0x78c1724a4d82ba 0xb944f482e6949f 0x69c0ef821493d3)))))) (q (q (q (q (q (w 0x1d66019875894a3 0x264a529ca510dee 0x1ac446249938602 0x295635786de918b) (w 0x295e2ca85f30b65 0x320d5c58f0355 0x39410b4a598566 0x297601e83e294b7)) (q (w 0x1fa245ec3551179 0x18d43684a5f89ae 0xe8c0dd89248c6b 0xa2419d83768377) (w 0x1d5c2c786f694c3 0x18fc35e86da94c7 0x299e33b85c694cb 0x247e487812d123d))) (q (q (w 0x852534c2831339 0x1592535c26d04ca 0x20ea536c12d0272 0x28241bb4a6f8b1a) (w 0x183433e4a7192e2 0x24ee25c893a94e7 0x29d62d2867708e1 0x1b3a53bc27f040d)) (q (w 0x28363508491141a 0x29e635085330d9d 0x29ee19c86a30da5 0x216253ec1e70431) (w 0x21dc2da4a7f8a96 0x2fc1754a81875a 0x2a160da89009507 0x2a1e15482ab0de9)))) (q (q (q (w 0x2a2605e80b90df1 0x2a2e3ab853b0df5 0x2a3615b82b90019 0x20da547c2450345) (w 0x29ba548c45708b2 0x8144764a6f8c4a 0xc244c482f705f2 0x2a5633a86d09527)) (q (w 0xf1204fc09f01bd 0x170c0f2871b8e36 0x6e42d44a978b8a 0x2a6e3a587569533) (w 0x26fe0dc89bf1531 0xfca450c2b51141 0xce41734a99872a 0xa744754a9d8546))) (q (q (w 0x23ae0ce8246853b 0x2a7e15e8115064d 0x23aa550c1c30591 0x110421948eb84ee) (w 0x1bd43a483c49547 0x4dc39280c6954b 0x2a9e17482e5000a 0xcdc554c15b06f1)) (q (w 0x2ab627484829557 0x16e2557c5950ba9 0x2bc4df4ab1884e 0x2a161458a84937f) (w 0xdf24bbc17d12ed 0xf0c2e14ab382c2 0x2ade01683ba956b 0x281a55cc3c1092d))))) (q (q (q (q (w 0x19ec2494a078372 0x2fc25f89471577 0x2af61d78482897f 0x1a4a55fc6bb0d9d) (w 0x19dc2e14ac18b36 0x2b1605a84a69587 0x2a662d480311531 0x11fa563c6bb10d1)) (q (w 0x25c062447f88ba 0x2b2e46782e49593 0x2b1a566c4510921 0x1c2c02c4ac78d72) (w 0x2adc2d84acf8e22 0x1a440a889ba956f 0x2b4625384ab12ca 0xb52569c1b10435))) (q (q (w 0x80c17f4ad5834a 0x1c7256bc2b70d66 0x24c0624ad9803e 0x2b761ca848495b7) (w 0x2b7e19d833d10d1 0x16b2570c3ad090d 0xe6c4df4ae38372 0x2b964e182c4937f)) (q (w 0x1bd44b880a5058d 0x21a2573c7130df6 0x37a296c5350a5a 0x58c1bf4ae9829e) (w 0x21a2576c29115d7 0xdfc555833502c6 0x1a8c4cf4aef86ee 0x2b437a4af18672)))) (q (q (q (w 0x19ec24a4af3814e 0x3660a780d895eb 0x2bde0f181df0df1 0x124257cc18d0589) (w 0x299c2484afb8786 0x1ec03b856895fb 0x1b6c0a886dc95ff 0x1b6a580c6430d56)) (q (w 0x259a581c54b0dce 0x29dc4e949678be2 0x1ba582c595120a 0xf045664b0782da) (w 0x18f42cd85d09613 0x18f42cd89d29617 0x2c1e0be8b06961b 0x2c3e16286790b51))) (q (q (w 0xbda421c6791085 0x2c460ff86b30616 0x42a589c72f0df5 0x20aa58ac10f0282) (w 0x33c0864b178616 0x1e447b410d8616 0x29fe1e58a7e9633 0xe9244cc30b1131)) (q (w 0x2a4a1d2c6f10e8a 0x13742414a938d66 0x1ad426e88649637 0x33c17e4b1d81a6) (w 0xa64149898900de 0x163453142fd8626 0x2c7e35c867c94c7 0xb2238ac7570e2a)))))))) (q (q (q (q (q (q (q (w 0x2c860dc82a7014a 0x68a167c1c9059d 0x102a591c27904fa 0xf2c2eb4b258d8a) (w 0x1b3a2ebc6b10bf6 0x1a8429985c30ce2 0x221417a4b278786 0x22160e3800c85eb)) (q (w 0xae44994b29839e 0x26fe2f689be9267 0x8221dfc027077d 0x18f42ec40098012) (w 0x1afc36f4b2b8b36 0x13a42434b2d8a8e 0x2cc60a380da965f 0x2cce1ab86470db9))) (q (q (w 0xe2259ac279048d 0x1d7421e4b37960e 0x2cee0e7823a9673 0x1a7c19d86370da1) (w 0x51c4ac8246967b 0x2cdc14c806f0f26 0xbe417b81fb03ee 0x2cc20a3c2b50692)) (q (w 0x6b437b409d813a 0x299e53384949663 0x121259bc4610909 0x244259fc8f10d1a) (w 0x9411c4911856e 0xd9417b4b418466 0x109c1de4b4383f6 0x102a5a2c4830902)))) (q (q (q (w 0x165c5a3c5270a3e 0x2cfe47883b9167e 0x36a5a4c05b0249 0x11a43494b4b8572) (w 0x1b041af86dc969b 0xbec0a682f6969f 0x2274339849096a3 0xe7c41b4b538a66)) (q (w 0x10ec1f24b558732 0x177c2c5894496af 0x2d6608a8128928b 0x15aa5adc43b0ad1) (w 0x12ba5aec43b02c6 0x27e2257c46501aa 0x7e42e849f98bbe 0xa4c5834b5f8b3a))) (q (q (w 0xbda5b0c38b071a 0x2d8e15a81fb06b6 0x26ee4c489bb00dd 0x2622557c5f5155d) (w 0x239a4bbcb6112ee 0x272473c3ad0c02 0xad417b4b658d6a 0x1acc5574b678692)) (q (w 0x1a042d94b6983fe 0x2b0e561849496d7 0x10243c18b350655 0x47c15e800b000e) (w 0xcac0cc8246823f 0x141c2ac47838696 0x12741f9415182a2 0x177c2d343f38946))))) (q (q (q (q (w 0x70c2d445078b16 0x14842054b35873e 0xeb42414b6d8a36 0x2dc6009871c96df) (w 0x37a5b9c08900a9 0x72c1694b75962a 0x162c2ef8a0296ef 0x2dee3808a0096f3)) (q (w 0x8225bec5010ab5 0x1b0c5924b7f833a 0x2c362fb8b0c964b 0x24ca257c6b5095d) (w 0x12dc51f49338d6a 0x24e63168938947f 0x24d2547c2bb151d 0x1ad449549358b2a))) (q (q (w 0x2c0e3568b029257 0x2cca5a1c6af1685 0x177c4974b338dd2 0x47e362811e8bbf) (w 0x2c1204dc2ab0135 0x1aac194492f8be6 0x25de18389768653 0x2b0a0a3c307028d)) (q (w 0x1aa45414ac38d4a 0x12fe35484be9507 0x2d4a412c6a91049 0x167c54746a18d42) (w 0x26e053809a8b3f 0x21da547c04d0209 0x231c582c3ad09d2 0x2e0634685b096a7)))) (q (q (q (w 0x2a725c1c1170a1d 0x79c1744a9d8d46 0x278a5c2c2a30d4e 0x233c42449e38bda) (w 0x59e2568166970f 0x102a256c30905f1 0x2e2e3168b898c56 0x3225c6c03d01dd)) (q (w 0x1d525c7c7170e4a 0x45c19347558c32 0x1b0c3c84b918d8a 0x2e4e31585b68f23) (w 0xc925cac1a514d5 0x2e5e361834b0486 0x3ba5ccc0670f15 0x1b3a5cdc15f006e))) (q (q (w 0x29625cec6d304de 0x44c0934b9f8562 0x2e8e0e489629743 0x1e425d2c1bf0595) (w 0xabc1684791848a 0x1994212865e974f 0x2eae3608b329753 0x2cca5d6c3b90f1d)) (q (w 0xd2c1914baf8d16 0x27c605389f08697 0x11ca5d8c0ad0375 0x101c4bc4bb3815e) (w 0x2ed601d895a92f3 0x10ca5dbc2a3128d 0x149c09544338a4e 0x284e5098a089773)))))) (q (q (q (q (q (w 0xb925ddc0a90de9 0x36a335c6790cd6 0x2c56b82f701ea 0xb8a07ac6b30406) (w 0x1ba171c2eb0cde 0x2ef65a882eb96c6 0x2efe15580b705d1 0x2f0614581b104b1)) (q (w 0xb425e1c1bf11c1 0xab41684bc5861a 0x1c4a5e4c303178f 0x1db41438bcb851e) (w 0x2f3e0dc8216979b 0x278a5e8c1a512c5 0x34c4504bd3807a 0x21625eac3090d6a))) (q (q (w 0x1c7c0594bd789ba 0x123624685c68167 0xb4238fc30f174d 0xb8a5ecc2af060a) (w 0xa2c1bb4bdb83ce 0x2f7e0b1870097bb 0x2baa4f5c9eb0bb1 0x2f865048aeb851e)) (q (w 0x2f8e02087070df5 0x8625f2c19905a9 0x6c41654be783ca 0x2fae06582fa97d3) (w 0x81a5f6c0b5092d 0x11840064bef833a 0x2fce0e481d117e3 0x14fa5fac45d0905)))) (q (q (q (w 0x2c4c0f94bf795e6 0x2fe629988d49627 0xc245fdc1790711 0xbdc5b282f497fb) (w 0x1e0e3c1832696cb 0xbd237cc18d0df1 0x246a5ffc1dd016a 0x245a48dc6b5056a)) (q (w 0xad417d4c018736 0x30165a387fe9807 0x10462b284110ad1 0x1fac3fb89bf1009) (w 0x30262318b82980f 0x207a605c39507c9 0x2bc4934c0d89b6 0x240e5948902924f))) (q (q (w 0x12a2607c32f0fc9 0x11746064c1191ae 0x15ac27b8542981b 0x36606c84a49827) (w 0x102a60ac77d0a85 0x13346004c178d7a 0x30660cb8206899b 0x306e0ee833305e9)) (q (w 0x3ba60ec26315cd 0x13344064c1f826e 0x25d2266c66d0ff2 0x26fc3ff466d815e) (w 0x20363d987f3102a 0x20724bac64700dd 0xea420549bf8d2e 0x136c22e8b6e9843))))) (q (q (q (q (w 0x309617785d29847 0x1a4a613c32f1281 0x5846134c29856a 0x30a63608c289857) (w 0x136c616cc050901 0x11ac4048b0d08ba 0x30be34c88190d36 0xd7c17c80b501dd)) (q (w 0x1f543f9803d056a 0x584617869d0d2a 0x38415f831b09aa 0x1ecc3f28811137e) (w 0x30ae61587b2985f 0x2bc33781b10591 0x30bc61587db0f4e 0x30c619789c69857))) (q (q (w 0x30ac3ef87f90cde 0x10d41f147f9985e 0x17c44b3865d0782 0x259c4034c2b8c86) (w 0x139453f4c2f879a 0x1a543ff88191012 0x30b253fc69b0d32 0x13643218b030d7a)) (q (w 0x1ffc40c880908ba 0x1a6c34c87f9137e 0x30ce34d8808985b 0x26b43218c250651) (w 0x1f5440c85f70796 0x1a64619854b09be 0x26fc3fc86e70d3a 0x301e6178c068653)))) (q (q (q (w 0x2c0c35f8b8b1855 0x1fcc32185ef007a 0x11ac60386e71032 0xca440686990d36) (w 0x1fe4616846b137e 0x203615a88aa8653 0x135c3f984cf14fd 0x1ecc19487f9137e)) (q (w 0x1fe62cc86928653 0x222e37486431115 0x1a6419487d51032 0x102a194c9bf0d3a) (w 0x222c4d048ab8766 0x17bc2f587ee94ff 0x26fc3608328980f 0x309634c88188653))) (q (q (w 0x22aa615c3b90905 0x22ac2da4c2d8d8a 0x30d631f86e4985f 0x30de1af82b505fd) (w 0x174c61b84a30e81 0x1b92251c5f90c86 0xde424083330936 0x1a1c4088161168e)) (q (w 0x7fc58585d10ba6 0x17e4321832f0d2a 0xca44df8c3308ba 0x1a6440c869d0faa) (w 0x23c454686929867 0x1f9261cc5f50b2a 0xf9c2424c339866 0x2d0454643e78902))))))) (q (q (q (q (q (q (w 0x1a2c4454b4183fe 0xd5418382f71877 0xca434a8c3d83fe 0x1a7461989bf0faa) (w 0x1a6434d8806987f 0xc1c3748b60900f 0x1a6434e87d306aa 0x26fc1948c33187e)) (q (w 0x5844858c3696c3 0x1a543f280af09aa 0x1ffc34e87d5137e 0xca43ea81ff16c2) (w 0xcbc3f1490b8d3a 0x1ffa485c6991216 0x19b64858b610cda 0x17443f685950999))) (q (q (w 0x7fc2fc86430bae 0x19b440788030f9e 0x2d844df83290d2a 0x133634e869b0d32) (w 0x26fc2668c3d0fa9 0x175e34e86950652 0x13342eb81470fa5 0xca434a86990d3a)) (q (w 0x20d4466806e899b 0x2c0a2ebc4451602 0x1b9c2eb466d938a 0x17ec34a85d10d0e) (w 0x190c2e945d78c86 0x175e2eb83cd0bf2 0x17442cd8b6d114d 0x7fc34a85f909b2)))) (q (q (q (w 0x175c32184cd0652 0x26fc19481ff099a 0x176446e85d08baf 0x19bc4e387f68fdb) (w 0x17e433648038d36 0x229e2678a5e8cdb 0xca4266866d1005 0xca40ff86430d2a)) (q (w 0x175e60789bf0bae 0x175c336c69d0fa9 0x200e4e387fc8baf 0xa742be851b1321) (w 0x35c3738603088a 0x117442c84a9079e 0x152c194869509b2 0x1f4c266891d100e))) (q (q (w 0x200c2eb86990d3a 0x19bc60785d70d32 0xc1c4dc86de81af 0x2d2a2ebc1ff06aa) (w 0x175c17a82f70a9e 0x200e0ff8355060e 0x26ec425829913ad 0x1bb44bb484b9686)) (q (w 0xca406b87d7099a 0x1a5440189a08faf 0x175c3ea48038dd6 0x1a5440186eb0a96) (w 0x1f5c34e832901c2 0x212a2ebc0d7099a 0xd5418386df0d16 0x175c40387d30a96))))) (q (q (q (q (w 0x1a6434e87d70dd6 0x1a5419484cd01ae 0xddc519821281af 0x2d0444181048653) (w 0xc2c0ff82f505f6 0x5dc08744cd808e 0x1f5e027806e8baf 0x1fa2027c04f0bad)) (q (w 0x1faa2ebc7f70976 0x175e2eb84b3098a 0x22aa401c52b0dc1 0xd9c4cb480793b2) (w 0x212e046865e86cf 0x1bc34786490fd9 0x20aa42cc1ff06ce 0x5dc0374883853a))) (q (q (w 0x43c06889dc919b 0x154460448dd8212 0x247621a83e49217 0x25de0c1817100dd) (w 0x199a4c8c6c1153d 0x7fc17e49a1853e 0x26e64f283e285fb 0x26ee18581ff05e9)) (q (w 0x21424e2ca8d05f5 0x19be33789dd865e 0xb12266c4cd1389 0x17e426649c5865e) (w 0x1140bb8106899b 0x19be33787e49467 0x1e5a52fc05d0255 0x26fc337869d1116)))) (q (q (q (w 0x1b044df488b81ae 0x29fc4df488b9116 0x29fe4df86c10cde 0x29fc0698c3b0959) (w 0x19bc4df869506aa 0x220a256c66d1116 0x26ec0678859009a 0x1eb418589bf0d2a)) (q (w 0x35c34d879d095a 0xfa06bc9bf06be 0x1eca336c3e111a6 0x1a5425144ad895a) (w 0x12b40ff80d7137e 0x28a06bc69d0faa 0x35c61244a3822a 0x9401683f481af))) (q (q (w 0x35460880a2895b 0x2202337c2b908ca 0x1e76080869582ee 0x81442cc35b05fd) (w 0x232c037488b8d66 0xedc01749bb9116 0x29fe22f8b82937f 0x454051879d085d)) (q (w 0x1a52217c2b50196 0x3ec441469581ee 0x1140064b0196a2 0x11ac1ae842f00de) (w 0xbe408282050406 0x34c359869505f6 0x11615a846b09da 0x11c2101c15b0ac9)))))) (q (q (q (q (q (w 0x26c44914205873a 0xe7640a82fb8736 0x287a34acc0f0f85 0x29c4162492383ba) (w 0xbc04781a50506 0x141429484270846 0x1c402d812b024a 0x17c092402f801e)) (q (w 0x1bc4dd8113164a 0x1a543e1800d005e 0x13b406982b51116 0xbe359846b085e) (w 0x1eca217c32f0f85 0x10bc1bb85058516 0x34c0178ad70666 0x404081846b09da))) (q (q (w 0x102a017c81d008a 0x147c23c8b251582 0x19c39c40458a4e 0x58c09580570c16) (w 0xdfc152815502b6 0x11414581b110a2 0x1acc2178a610ffe 0xbc3d9881d056a)) (q (w 0xa2c10a402f8f86 0x11d435c8756808b 0xdbc56d889d1422 0x31202bc45102b6) (w 0x103c54d4103854e 0x158c35c86bb078e 0x14cc44e86a11332 0x1a562998acc88f3)))) (q (q (q (w 0x2b6c0628097058d 0x222e19e8aa8818b 0x28fc1e388970189 0x1ffc40485330d2a) (w 0x384217881d1116 0x138c1e985bb05b2 0x225e258802f09d2 0x183419e8ac90cf9)) (q (w 0x26c635c8a79113a 0x159420885130ed9 0x15c53089fc9377 0x26c44dd815b02c6) (w 0x1d243a8874b0e4e 0x114434a8a3f078e 0x1e8c3de87bb0a66 0x138c27488970f8a))) (q (q (w 0xb64070802f07a6 0x1cca017c5bb0962 0xbc40840578e9e 0x100431c402f8fca) (w 0x1d3e3b9878d0a32 0xb140db81a90e39 0x1dce33d8459058e 0x1acc15a8b011805)) (q (w 0xbe017830b03fe 0xb141bb82a11241 0x226411c81a50506 0x7fc35980530bf6) (w 0x1a3c3f648978616 0x1b3c199863105ee 0x14cc0ff86b3113a 0x2266049871c8fdb))))) (q (q (q (q (w 0xba490c5331011 0x744006402f97b2 0x29c605a8a3e943f 0x1ffa554c1a50089) (w 0x28fa560c80917f2 0x72450f4ac98a66 0x16745bb800c95af 0xc9413b82089603)) (q (w 0xcbc5ee4b0385fe 0xbfc0ce83249687 0x2d2e1458218833b 0x2b6c0b187231411) (w 0x14cc4d18a3f0aca 0xa443794b61867a 0x2db61be84110ad2 0xde431b81630e2d))) (q (q (w 0xdfa5eec88b0daa 0x2f845ee4bf9851e 0x222c06287250e46 0x2f862498bdd865e) (w 0x1c5c23a872515b5 0x56c0b18c03958e 0xa241e184029813 0x2db61be841116da)) (q (w 0x2db25e0c32f1781 0x1ae435d86371812 0x1144299889d0daa 0x2c0e0ce8b029813) (w 0x86c608c07702cd 0x30964a08a61067a 0xcbc1458b430362 0x30de2f280e11867)))) (q (q (q (w 0x204c3df87af101e 0x204e0b58124901f 0xa2c5a181b11469 0x215c06986b5056a) (w 0x2f7251ac02f09c6 0x20644048ac10a66 0x12c423582d901c2 0x1dcc5f04c3b903a)) (q (w 0x10bc40c88090a66 0x30f657f821a97c3 0x12c40178c3b17c1 0x207451a80e105b2) (w 0x31639180c4946b 0x203c3e18a350f65 0x1fc0b2480f805e 0x2f6440787e4946b))) (q (q (w 0x414023800c901f 0x19c436485c497c3 0x30fe44f82f49877 0x1ba620c1770209) (w 0x22a448d835d151e 0xad43ce80d30616 0x11ac27680d30d6a 0x5ac466479d901e)) (q (w 0xc2c4548105119b 0x29c44078053151f 0x1e7427188090a66 0x31060268c408f3b) (w 0xc2c6208893187d 0x224c1ae806e9127 0x224e1858c411152 0x13a43ff4c43901e))))))))) (q (q (q (q (q (q (q (q (w 0x2d6e0b18b5a988b 0x125c623c3c30fe5 0x312649088191012 0x311462180b501a6) (w 0x1e763ce802f0962 0x1ba621c63314f1 0x11c620810502d6 0x1b4c60d85c6988b)) (q (w 0x306e24886730cee 0x7ba5e3c30b178d 0x59a625c6f50e5a 0xde41bb807d050e) (w 0x313e14e8230989b 0x224a3cec79d1021 0x11244cb4c5181a6 0x8ec17782ed095a))) (q (q (w 0x14c185829d0472 0x229211dc603019e 0xccc19783770506 0xc2c11d800d1222) (w 0x1f9c0298a8f0196 0x180c14e82388477 0x180c14e88a285db 0x8ec17982ec895b)) (q (w 0x14c1858a8f019e 0x31441e8846b09da 0x8ee3ce802f101e 0xbb622c80930929) (w 0x77462781a51389 0x125433d86770b8e 0xc2c05a80cf01f6 0x13a43fa83c30bc6)))) (q (q (q (w 0x224c258881b1002 0x203c628880b0476 0xbe3ce87e7005e 0x1e740178bc70f89) (w 0x2402a402f901e 0x5ac0a8810705fe 0x129c348806d00d2 0x1ad41e7892b12ca)) (q (w 0x17f40ea400981a6 0x8ee4a087b281f7 0x21623cec155065e 0x202e546800d0402) (w 0xbc069879d020d 0xbfc5bf832c8f3b 0x1a4403688d702a2 0x24ac4968965094e))) (q (q (w 0x1ad4069879d07da 0xcb601785bb0012 0x7542d884251711 0x14ac254868d08c6) (w 0xb41fd84350ad2 0x1ad440584258d6a 0x5540b5817700de 0x19bc0698305020e)) (q (w 0x12a62dd80090d6a 0x34c35a880b0fad 0xd7417f480b8092 0x202c546800d032e) (w 0x19bc06984a90092 0xbc2dd80090d6a 0x202e59281428953 0x235c2ac8501024d))))) (q (q (q (q (w 0xbfc591868d07d6 0x1f5c546800d0402 0x12a435a866f01a6 0x243ce804901fe) (w 0x84a07fc02f0b76 0x7743d9828b0362 0xc415a835d05fe 0x1e7407f86b501a6)) (q (w 0x14bc51440ff865a 0xfae0188936865b 0x109417f82010019 0x3ec03786b506b6) (w 0xfac083815502ee 0x2415a866f034a 0x1e8c2f286b50b76 0x3ee182802f01a6))) (q (q (w 0x9cc14086ef0cc9 0x124006820105fe 0x41c1f687d707d2 0x21bc48687c084e7) (w 0x171c00685890b16 0xd6c17f81dd0402 0x3ec139817700de 0x1ad433789650782)) (q (w 0x34c15a87a30bca 0xbc2dd8009060a 0xbfc0ee8b4a8013 0x5ac083803106ba) (w 0x1e8c2f286b50012 0xc1406980ff056a 0x2822004c809005e 0xcf4148836d018a)))) (q (q (q (w 0xb640708bdc818b 0xc143e18533147e 0x2b6c50d40098012 0x28043ab87270e8e) (w 0x6dc2e086cf0d72 0x14cc10d82190372 0x144c28a85e50786 0x300c621886881f7)) (q (w 0x145428980fb15fe 0xcf419d8b61018a 0x14cc51f84511812 0xad458140c58d2a) (w 0x1f94263800881f7 0x3fe0aa89a88013 0xa2c0d88c270652 0x3fe07f821a8403))) (q (q (w 0x179414581b1184e 0xebc5974273805e 0xa941538b708653 0x6c4428821b0596) (w 0x10bc2f280e10516 0x15a2004c009060a 0x243d943e98102 0xe92004c3050f86)) (q (w 0x17f45a943eb8832 0x2600487e487db 0x42c08480891101 0x2a32044c6b501a6) (w 0x3143d940498092 0x31641087ff1012 0x2240628bd90f85 0xbc16c80e1056a)))))) (q (q (q (q (q (w 0xcbc5f440c58012 0x124c21787728833 0x11ac0708273016a 0xad404488090a66) (w 0x2022139c7c3005e 0xad40448273097a 0x1ecc15a82d1005e 0xfc2004c009018a)) (q (w 0x1f92062c3ad0bfa 0x1241e740098012 0x34c56880890216 0xa3461e40498d6a) (w 0x30dc5ec87be84e7 0x2600487df0f5e 0x16a2212c1131025 0x10bc10044a99086))) (q (q (w 0xad401786b501a6 0xc9a337c7c31012 0xcbc100415182a2 0x214405a8aba8403) (w 0x12f4299842f0402 0x1f0c40c86b3056a 0x2f643378009005e 0x8064d889ba8013)) (q (w 0x19be228872b1331 0x11a2004c0090f65 0x14444a646ef8a16 0x2600487e48e8f) (w 0x124a3b9caff0431 0x24408479d826e 0x1e8e22483f88013 0x306a3d7c44f0921)))) (q (q (q (w 0x178c1e187c197da 0x204e065810a901f 0x126185802f0091 0x42a40dc8a30019) (w 0x206a421c0530616 0x33c301829d07ee 0xfde02988430196 0x1acc18580d30999)) (q (w 0x19cc3f644cd83fe 0x223f6c5330926 0x2d456040498092 0x11c54688809037) (w 0xc2c08581091882 0x43c0bb82ea9087 0x5de42180cf0616 0x33c0bb804d05d5))) (q (q (w 0x24185802f1086 0xc2c017810a82ef 0x206e024881b0012 0x22a4037816b0211) (w 0x1340298c49016a 0x24185802f1036 0x484448481b8092 0xc2c085810f05e2)) (q (w 0x167a178c6830902 0x32c179800d038e 0x14c5a288ab1126 0x120c28f82f1008e) (w 0x5dc341881b0902 0x208a0bbc009005e 0xbc0bb882107ee 0x1241e880090616))))) (q (q (q (q (w 0x5de3f688088093 0x5dc411804f05d5 0xc2c42180b5019e 0xbc02484cd0d66) (w 0x32004c8110012 0xbe1698b77038a 0x7140e68bf11689 0x126029804705a6)) (q (w 0xc2c0248813005d 0x2440e4049855a 0xa941538ad88013 0x2c3a027c2c50596) (w 0xb42414177837e 0xce43ea42eb968a 0xbce23284a285e3 0x7440e483f7801a))) (q (q (w 0x79c02244a385aa 0x133615784a2808b 0x1fb61cd8ad51119 0x28ba40dc7cb0fa2) (w 0x1c9454387170522 0x18dc29b80c70e42 0x2f6c41482ab119e 0x206c411c1e71092)) (q (w 0x210e00480e10bce 0x2442183391035 0x133626687b3055e 0x1f8240dcad705a9) (w 0xabc179881b0fda 0xf4c27684cd0fb6 0x1336004831501fa 0x1ea419c88571045)))) (q (q (q (w 0xce441147ed8f92 0x1f343d688238bca 0x1fb607087ed09c6 0x1fb43ec84e30fb9) (w 0x133640c8009099a 0x21242498c090f95 0x227435088cf0ce6 0x170436a47ed8a66)) (q (w 0x29ec33a82e50d2a 0x12c407087ec9087 0x210a42cc00905e2 0x14cc3d287ab0672) (w 0x2425884cd10b2 0x2a7c34480a29087 0x1b2c2e24859822a 0x1f842c5886f8cfa))) (q (q (w 0xb7415788591036 0x11445c388d50666 0x1e9c3ed81e70bca 0x3f425888430f8e) (w 0x13342998009062a 0xb940f184028f4f 0x1ae435d85150daa 0xce453d84790cea)) (q (w 0x1ec43f187fd0fa6 0x14cc27683d30f4e 0x12c400484cd0912 0x19c456a85a8899b) (w 0xa4438947a78da6 0x1b443b6837d14d6 0x19c42c685150ac2 0x14bc1cd85a905f6))))))) (q (q (q (q (q (q (w 0x17bc3d38ad50a6e 0x1f2425187d10736 0x12c43e687cb09c6 0x3f41fb44a381fa) (w 0xb540e881c91012 0x14441ce87f281fb 0x301c25880290256 0x17621cec2d5034a)) (q (w 0x1adc31886930932 0xfde3588a7b0daa 0x1154173809308e5 0x1fba24cc6f5150e) (w 0xd40098017124a 0xfdc2b087130932 0x86c0ad816303c6 0x65c145837d042a))) (q (q (w 0x301c0eb818b0b3a 0xb541ce81a50962 0x6d4501439d8ffe 0x29ec33888150fe6) (w 0x138c1ce43f7980e 0x6ea1cec4a30202 0x1c1c02087a78026 0x56c0b181e30df6)) (q (w 0x17ac1be82150436 0xf4c16a81a50516 0xe7427687f7100a 0xe7625184b101c2) (w 0x29ec36a86b913dd 0xc5407e839c8947 0xc5415784cd0012 0x3f600482f10012)))) (q (q (q (w 0x11e43a485150ed9 0x22741e386b90d76 0x17dc2e9439d8d2a 0x1b540ee83c10c62) (w 0x19d433982e50922 0xe743e5853314f6 0x2425883d30b76 0x3f424484ed099a)) (q (w 0x58c393820088f3 0xf1c4fe87490ea2 0x1f2c22888d50d2a 0x11e419c833d0676) (w 0x122429984ed07a6 0x12c400480e101fa 0x3f63d984cd0b76 0x1b44136872f03e1))) (q (q (w 0x16342c7866b0eae 0x16a420d85130ce2 0x8061cd85ad05f6 0x1f921f4c07d07d1) (w 0x6942d440fd81fa 0x2f6c33588e488f3 0x13360f385e5170e 0x17542e7819714ed)) (q (w 0x1ec620d85ac832f 0x31a07ec0fd1021 0x1bec24c87230002 0x12665ae8a6d0e26) (w 0xbca3e6c7ed0739 0x2d0c3e147d1857a 0x1f862f787f28fa7 0x287a3e9c7d30fc9))))) (q (q (q (q (w 0x1f8e16b82cf10c6 0x1f4a179c0cd05e5 0xbc207ec0fd174e 0xbca07ec0fd0012) (w 0x28d42b142f1857a 0x3f43f247d38aca 0x1fb6197898281fb 0x17a41cd888d0401)) (q (w 0x3f607e87b28403 0xef23fec3391685 0x22ac24248438056 0x224e26e88089103) (w 0x78c251816316d9 0x1b5435c86bb05ca 0x209c44e86a1119e 0xce425884cd114b))) (q (q (w 0x1ecc3ea88930a66 0x20443f280fd0012 0x22a60ad8bde81fb 0x54246ac0090fa9) (w 0x26b444a88d70d22 0x14ac31889ea82a3 0x77433a88cf0da2 0x235e35882e305ce)) (q (w 0x1f0a472c721018d 0x24463d988d50ffa 0x812495c5150805 0x1c4c1738a870cf6) (w 0x26e2102cb5d0932 0x157c1be8291041e 0x78c0ef82050ac2 0x83e05a88d6840b)))) (q (q (q (w 0x206a24cc3cb135a 0xfda178c2f1055e 0x1adc17380b502a2 0xce453d88cf1032) (w 0x1c5a0a8c4891046 0xf045da82d5172a 0x1b4406384a70e4a 0xb8c33a82ab016a)) (q (w 0xce4244820505ca 0x301c3f985370a56 0x8162448823098e 0x14ac10284991031) (w 0x208c19c82af02a2 0x54617880e10912 0xa84348897305cd 0x235407e8150840b))) (q (q (w 0x8120a8c7ff1222 0xa3c1be42058d0a 0x5443d943f782c6 0x1f34495866e82a3) (w 0x1b5436986bb0d72 0x2e1c4678809149e 0x1ffc41089210672 0x54446a800901c2)) (q (w 0x2a5417241518f66 0x1f9224cc26104ca 0x79c4ea415182a2 0x214c1e08ac4894f) (w 0x157e0f385e50b92 0x119a337c1df1131 0x11540634467857a 0x1ff43ea47cd88a2)))))) (q (q (q (q (q (w 0x208a410c0090f66 0x83a266c339099a 0xbac40c88950796 0x117419c82af05aa) (w 0x83e17880e1099a 0x1f0a178c2eb12c5 0x3f400487d5041e 0x3f63d981511042)) (q (w 0x100c3c684390e01 0x9b42e081518c72 0x209c24886d50ad2 0x19cc35c86bb05ca) (w 0x14cc19c8a7b0cea 0x12f4452420f897a 0x133440483390a66 0x3f43d987d501c2))) (q (q (w 0x2bf207ec7e50012 0x10e625d85e70786 0xdf225dc2eb05ad 0x3fe14581b501fe) (w 0x2042266c1b50b51 0x6b416240fd81fa 0x2c45dd878d92e2 0x2b1c36948219296)) (q (w 0x1c4c41085150ac2 0xde4143828f0df6 0x1586197888b06ee 0x208637a8aeb0e25) (w 0x208e16b88631059 0x1ed444cc311174d 0x6b40de871c914b 0x235654e89830126)))) (q (q (q (w 0x1b5446785c105c9 0xce4299839d0d2a 0x235e0588aa0873b 0x58c1be80810ad5) (w 0x145420186d48103 0xf0c13684a29223 0x209c34a86d502c6 0x131c299820f073a)) (q (w 0x14dc101420f8672 0x128e0e0888c8407 0xce4299820f1595 0x131c2f482fa841f) (w 0x24ae2ee89429243 0x12c42b0c3390ac1 0x24de18887c2925b 0xce43f982011029))) (q (q (w 0x1f0c0e681a5041a 0x8063e1893705ae 0x20224a1c4b109c6 0x250c27683d3073a) (w 0x1f943ea84b1125a 0x72c066800c873b 0x14c16b810b038a 0x158410087c3126e)) (q (w 0x83c40442018faa 0xe7426387d50402 0x1ffc07e80090fca 0x83e0df89828403) (w 0x38415188d5058d 0x243ea8c0f08d6 0x3f444c87c30402 0xe762f488d88403))))) (q (q (q (q (w 0x59a100c2010fc9 0xde4130807d025a 0xacc169456186ee 0x2bc4197856091ab) (w 0x1f7c19c80e10f12 0x2600482010f9e 0x1efa2b0c32f041d 0x80407e80091132)) (q (w 0x3f63a483c68013 0x267c03e82610df1 0x2082100c37706f2 0xec57b46f9835a) (w 0xabc55482d48f7f 0x2fcc24147cf83ce 0x8023efc3ad11e6 0x80600e87890126))) (q (q (w 0x1a2436286c31101 0x26004881c9043 0x22065558bcd15dd 0x1e7e26a879f0f35) (w 0x1b4a3d8c4170f61 0x2bfa46cc6bb0a5e 0x1c8402180631432 0x245c1d186f50e0a)) (q (w 0x19ec15282a71802 0x15a434a8a0a925b 0x1d141d383db07ae 0x5c37a86f10e42) (w 0x19ec15282a7122e 0xdfc19c8211125a 0x21044e388fb124e 0x252a00bc16112aa)))) (q (q (q (w 0x2bc26480170a2a 0x2460788110f42 0xe8423b40178ffe 0x77401882348423) (w 0x25c438c867c8d2b 0x245e57f80ee8e33 0x1712493c3a312e1 0x5c3f2492d84d6)) (q (w 0x24de1458ab2802f 0x23824a1c98708e1 0x278a4b2c37904a2 0x1ae431a49738516) (w 0x1d7c3ae876d0e22 0x17b417d4635887a 0x6540f580c8930f 0x92439186f701de))) (q (q (w 0x99437d815110aa 0x19ec33986770da2 0x103c5108471015a 0xcb44f8863507fe) (w 0x1594299856b0406 0x2040b0837d1082 0x215407840818992 0x103e2d5846f0746)) (q (w 0x16ae28a89f51221 0x169c29b85e9081d 0x16ac35c858d0da6 0x16ae04b867c881f) (w 0x2b3a31ac2af0649 0x187c47540118022 0x9b42f289ee90ab 0x254a488c2130436)))))))) (q (q (q (q (q (q (q (w 0x2444074876b8ed6 0x1b5433986b90d76 0xc0c16849118da6 0x265e18c8ba692a7) (w 0x243d089370f65 0x3245c6843c926f 0x282438087230ec6 0x266619d833d0672)) (q (w 0x2c9412d823d0649 0x26642068413082a 0x27c42b585650a66 0xa2c0b084c90666) (w 0xf42f7821a847b 0x3406a885884b7 0xab451181d10392 0x29ba209c7d5102a))) (q (q (w 0x14cc40484130bd6 0x1454500843d0ad2 0xccc3808763047a 0x584264833b067a) (w 0x8f619c87d5055a 0xbfc209c6b31031 0x2d40ee85e5082b 0xdc5cd82130436)) (q (w 0x1f54156825b047a 0xa2c26483390666 0x1f0c49b87a10f66 0x205211ec009002e) (w 0x8340408921117e 0x20544b2840e8103 0xa1c1288081117e 0xfdc1be832d055e)))) (q (q (q (w 0x1e84264816106f2 0x2f243ea4081841a 0x8f40408339081f 0x11ac00480170f86) (w 0x2065e886c706d6 0x1eca11ec02b0775 0x1f0a42cc7d50606 0xdac23580170102)) (q (w 0x72446140178d8e 0x230e18c82d08103 0x1c4a49bc1a51445 0x5c408496582ba) (w 0x24f6359893c802f 0x178c1e186cd0b91 0x1b345614999901e 0x203c2f183c31353))) (q (q (w 0x114425a8afa935b 0xf443018872896b 0x1b2636485c290e7 0x40a044c4e10111) (w 0x1f0433e897b0a7a 0x1f02081c45105b2 0x7ba29ec6710d92 0x2cf415287250e62)) (q (w 0xb6433e810313f2 0x40e2c583c308a2 0x802364c04d021d 0x844b84731825a) (w 0x26c601e82188f83 0x29324dcc0910ded 0x4c40b349c582ae 0x49c0bf814293ab))))) (q (q (q (q (w 0x25924f5c1170a3a 0x1ad4483496582ae 0x27be50780ee920f 0x1daa4f8c55d1865) (w 0x1dae35c86bb0ce6 0x26664d68bff1331 0xde441c87311305 0x2a1c1734731953a)) (q (w 0x280e15382c6935b 0x9dc5f74a0b8152 0x210e2158842941f 0x1e7a406c6af1019) (w 0x35c4cf479f8aba 0x1e2606b8788933f 0x204a50cc6af1851 0x1a944a24813860a))) (q (q (w 0x286e2748abc928b 0x12d2465c2b51195 0x35c4af44b58d4a 0x3d615b80f492bf) (w 0x129a17ec6b305f9 0x19a461d44a78bc2 0x19a63598c388bc3 0x420cec2b70339)) (q (w 0x1a9421c401180e6 0x10e619786f880e7 0x129a1b3c6af06cd 0xad45de44a78d4e) (w 0x27262f489c88df3 0x2c0217dc4c505f5 0x1a9c2af4a1f8622 0x80616182008abf)))) (q (q (q (w 0x2752161c1bd0871 0x10e61bc837700fa 0x4d409988cf05cd 0x285c33a82e68267) (w 0x27560b38135825a 0x1bba3e8c0d50fa1 0x2a544a340a18142 0xc0c49e46ef8d46)) (q (w 0x1acc0ff82fe8607 0x202406987a08d67 0x1efe01a87be9443 0xf0c06b853d0205) (w 0x14f619d8a128207 0x1bd411f82a7163d 0x63c0f9872d0e6e 0x22ea0f9c0d704ce))) (q (q (w 0x24f44394267819e 0x13ac18580531236 0x284e016800c90e7 0x2a02514c3b9090d) (w 0xe7c1f04a358c02 0x293e57a8946949b 0x293a53bc843090d 0x16442e14a4f817e)) (q (w 0x2a3e362869294f7 0x10fa54ac62d0b61 0x276254ec7110eba 0x18b42dc49d98d86) (w 0x2aee15e800c9553 0x4aa30cc6190655 0xf44b94ac18056 0x104459c8568958b)))))) (q (q (q (q (q (w 0x12fe29984be9597 0x10f24a4c3c51291 0x2542568c5690822 0xb9417381ed03d6) (w 0x1e845ec87d495b3 0x2c443d44adb8672 0x17742f585e90fe2 0x1f0c1cd81768fe3)) (q (w 0xad43f841778fe6 0x1e840bb85e90f92 0x1f2619c83330ffe 0x1f22254c1b90951) (w 0x205456d842f15b6 0x1fc615a88728f93 0x1ecc14585eb1849 0x1f0c0df82b510e6))) (q (q (w 0xce43ea855d0666 0x13e02784a895d7 0x2bac3d044a98372 0x2b6c2178adb0f92) (w 0x5c3cd47c9902a 0x1a5c363836b0012 0xb4a3e4c7c915d7 0xe6c587447988f2)) (q (w 0x1f0c5ec87a095df 0x206425b810295e3 0x21cc49e88090fe6 0x1ecc18582b51236) (w 0x76430181768207 0x112c02686e300b6 0x40c1ad835d00de 0x1ecc185817b057e)))) (q (q (q (w 0x206444b87f28207 0xa0c08185dd0bd2 0x2d0c21787b306ee 0x1f245758af1057e) (w 0x2de2081c8150f42 0x19920bbc5df049e 0x19d450b41d98c06 0x6fc6268379058a)) (q (w 0xdf401d89d48bbf 0x6d41458a6b0436 0x21ce2ae85eb0d2e 0x21cc36886710999) (w 0x133634b85eb0736 0x86c1be88db13a9 0x1a5c0da828b14d6 0x3fa439c55d0bd6))) (q (q (w 0x1b4433a82e7016a 0x13343f984eb10e6 0x3fe34b85eb0faa 0x86c0f181351821) (w 0x6d4145821506fa 0x2baa266c5eb0d2e 0x1f5207fc7a101fe 0x189c2d248738206)) (q (w 0x225e3388ac70742 0x1a5c1bc81351899 0x226421749d58aba 0x1e8457589d50f66) (w 0x21cc3e4810301fe 0x180c33040ff902a 0x2f643e54103888a 0x15745a184cd0f76))))) (q (q (q (q (w 0x1fec3cd87c915d6 0x1a5c2ef44cd81fe 0x1fec3e48aeb0aba 0x13343d588990f76) (w 0x1eec19780ff0f36 0x1e6c26687ab1132 0xeac55440ff81fe 0x13360de82ca8757)) (q (w 0x91419245df8162 0x206425b89988f93 0x1fc449e88090fe6 0x1f5415a830b1236) (w 0x1e8419c83330d2e 0x22440447f195d6 0x59c21c812d147e 0xa3c14383790aba))) (q (q (w 0x2bac15a830b06ee 0x2752044c7f10f42 0x2243ea8aeb0fe2 0x179405881f28113) (w 0x95c16586790cf6 0x6c442889f10426 0x30440b387c300ea 0xddc19c833d15b6)) (q (w 0x2bac2ae837f14c2 0x1d604487b30516 0x8f2044cab70b65 0x24dc12d41f38856) (w 0x1a1c49c8b248427 0x19840438124847b 0x9e413d806f105e 0x45454f832b1196)))) (q (q (q (w 0x1f8c0e88319001a 0x111415780811446 0x2e2a13cc23d0bfa 0xabc11e827913d6) (w 0x9e410987f284f3 0x5c1b580e10516 0x1eca109c20d0d2e 0x84c215c2af117e)) (q (w 0xa416a4213885e 0x1b0c30c4439855e 0x343e888088c33 0x28b4205893b0f22) (w 0x49c19985110a3a 0x1a40bf832706d2 0xdac0308b2500d6 0xa2c34b80170d8e))) (q (q (w 0x75c0cc832286d3 0x5541be82d50666 0x6d41b48525024e 0x5c10685eb0516) (w 0x205421782af0d2e 0x2de440c43698426 0x40c33087f30bf2 0x112c043832b0c3a)) (q (w 0x40e0308b250816 0x8bc19c898d0cc1 0xa745e482d10faa 0x49c0a1816f0d6e) (w 0x40c292844300ba 0x3408f81a5055e 0x1a5c00b8963038a 0x1864218862e8207))))))) (q (q (q (q (q (q (w 0xda408187b28863 0x10bc1578431102a 0xda621784390426 0x494292817f1015) (w 0x5c1b484398252 0xda621782af0d2e 0x16aa3c8c1c505a9 0x1bdc075858b08aa)) (q (w 0x1a5c2678af30a7a 0xcec3898a090672 0x114c434453d867a 0x6ac0c886270cfa) (w 0xdbc44b853d0b1e 0x29bc5d8833d0676 0x6d410d8037042a 0xa2c34b84cf0bd6))) (q (q (w 0x1b44535853e8a7b 0xdf43b581571222 0x86c01b853d145a 0x15742f5828b036a) (w 0x14f634b84cf002e 0x14f43d9882d12c5 0x84c1b48115102a 0x7d40d14213885e)) (q (w 0xda6028808e83eb 0x1a5c3b5853f0da5 0x28244e28bf88a7b 0x1f4653185a88b57) (w 0x8fa3f8c2130475 0x97c12e81a70c22 0x8540c7860a84bf 0x18a42f581b504ae)))) (q (q (q (w 0x2e3a12fc25f0c12 0x400d80ed10ea 0x133c12f80590022 0x243c4a486f48003) (w 0x11442f28b8f0eb2 0x11d431c867708aa 0x14fc367800107fe 0x1c3434b84cf0ed6)) (q (w 0x19c3c587370ed2 0x1fcc13c88148003 0x69c522825b0bd6 0x1d2c00080e915e6) (w 0x3843d989c512ca 0x84c00b855d06d6 0xcec19e83390d2e 0x103c3f8837102ba))) (q (q (w 0x1f0447d40018672 0xdfc03c89548023 0x840088ae7138a 0x23ec4e388d1054a) (w 0x133c10987c3015e 0xcf419d80010037 0x10e421881028003 0xb5c0e5882d022a)) (q (w 0x2b407189ad10b2 0x2054143853d12ca 0x5c2ae820d0856 0xabc0ab837700fa) (w 0x1a5c267800106f2 0x41bb85050426 0xa1c00d40178426 0xddc1bc8157002e))))) (q (q (q (q (w 0x22d2000c2130002 0x187447540178dce 0x96400c80588037 0x684349401984ba) (w 0x1b74192846904f6 0x1663608b91153e 0x1f62928a5f00dd 0x1f2056c1d105a9)) (q (w 0x904122840b105e 0x40e34d8acc80fb 0x5a109c29d06d1 0x153c4ba40178666) (w 0x91637386df0dba 0x9664178525107d 0x1b842c18647105d 0x1b9c2a584430a4a))) (q (q (w 0x9e618d880c84bf 0xc6e09b813b147d 0x1e721b4c12f146d 0x1acc13c43ff8276) (w 0x14242ab4279856a 0x22d4404442b8296 0x842218c6c10dce 0x20b416a42118a2a)) (q (w 0x26441bf85050873 0xccc4088161055e 0x11a619984310f86 0x85229ec5251021) (w 0x20b4461453f836a 0xdac070899112c6 0x2d32304c2af0666 0xbfc104819f0016)))) (q (q (q (w 0x13c41098a3f016a 0x102c292805d13be 0x2cb4295863f0c86 0x5fc22586df0dba) (w 0x914373806b00d2 0x67e357848908d6 0xbe442c8aed11ed 0xb641998001016a)) (q (w 0x2062104c263055a 0x195432183f9188e 0xc436f86e50ca2 0x25ec077852b0782) (w 0xc6c1bf8209147e 0x67c40884ef02c2 0x1224199846b01c2 0xab4357869b0972))) (q (q (w 0x11a43e186c10c12 0x84e53882f88413 0x1d2c3b683c514f5 0xf421e87610ebe) (w 0x254c3d985e51486 0x15a42898609055a 0x1a64038840d0aca 0x18fc40c806f0816)) (q (w 0x204426786430c8e 0x154c2a8852b116a 0x1ab436e86310dbe 0xdbc1b683331012) (w 0x1a4a122c7c30412 0xc940ce81a10942 0x8541f98960833b 0x205412d85eb0fe6)))))) (q (q (q (q (q (w 0x2b4012802d034a 0x10d40ce800d05aa 0x1ab4372852b0ad2 0x264415689530f66) (w 0x945f2827a804b 0x1b9c40882ad064a 0xdbc1b683330c12 0x1f0c1048245099e)) (q (w 0x2862012c6c11012 0x27405082ff10aa 0xab43578325064e 0x11ac0708609005b) (w 0x943e184890666 0xa8c61840258d82 0x20220cec7d5004a 0x2c644aa4017802e))) (q (q (w 0x5841bf826306d2 0x2bc00080171022 0x5e16c84cf004a 0xe9a0d0c36b181d) (w 0x20642e284b50b46 0x13dc51f80b504f2 0x98c1bf81610a2e 0x1d141a3826f04d6)) (q (w 0x44378873f0ede 0x23ec46884750042 0x252c33c82a5054e 0x41b580e1058e) (w 0xffc16c82bf0666 0x2bc26780d708a2 0x940d08017004a 0x440e86c1033a)))) (q (q (q (w 0x5e000881c8023 0xde40b084311021 0x18fc20540258022 0x20bc41f851d04b2) (w 0x1ab42a5819d8db6 0xd8440488111062 0x686008837902c2 0x584104c6e71021)) (q (w 0x9400881a106f2 0x6864208810804b 0x305a012c6c10049 0x1ab445a8b2d04be) (w 0x9663018834848b 0x5740b08bf712c9 0xddc154826102ae 0x28fc4a382e306f2))) (q (q (w 0x1f5405f84b90022 0x218c0174025804a 0x912017c8590f66 0x440d086e706be) (w 0xab4360819e84bf 0x97c40480e106be 0x9600880250342 0x97e31685fd0cb9)) (q (w 0x20c213ccaf31429 0x1b6c36f8647033a 0x4e42a0419d8d82 0x1f0c4d987d48637) (w 0x67c1228808868f 0x1b9c15086c106be 0x1f0c1a380e1138e 0x9600880250342))))) (q (q (q (q (w 0x20720cfc6a9149d 0x492000c001004a 0xd8c06e40258a12 0x37608a8a9f0146) (w 0x20c20d0c54b0339 0x1641b0882f13be 0x9160d082af08d6 0x185c30c80a10d25)) (q (w 0x28414e86628143 0x299431f854f0ade 0x286292851d0816 0x20c40ce86d904b1) (w 0x13c40d082af00b2 0x3840d080a1048a 0x16637382af08d6 0x1abc16a80dd1059))) (q (q (w 0x38402c86830d5a 0x152c0164059855e 0x2e4403e827b0dca 0xc641af88c11196) (w 0x384157836b05a2 0x1abc461402d88d6 0xabc1b580e1005a 0x214093402d80b2)) (q (w 0x25e412340598252 0xcac1b0883100b2 0x7144168115153e 0x166157846b05aa) (w 0x441be828b005d 0xb4418c82d902c2 0xabc1b580e100b2 0x4217802d1022)))) (q (q (q (w 0x144c23787d08003 0x1b0400040118a2a 0xb631f86208003 0x141a000c001002d) (w 0x71c1194017837e 0x1664558a94805f 0x1ffa03ec0390105 0x2e6431d40858002)) (q (w 0x37620e825c8143 0x307a0cec859174d 0x6e410d41a1825e 0xab418082f6848b) (w 0xf0c2f185c684b3 0x25dc00443478d36 0x17f43d14369830a 0xfce09c8788874f))) (q (q (w 0x2fd21ffc36f02c9 0x50406d440d89ba 0x107656b88f281b7 0xbea218cb750215) (w 0x249405480b10022 0xbee1cd84c50bd2 0x1b743458bed05fd 0x30c4fe44698d5e)) (q (w 0x125a250c4930922 0x221c3aa44b59352 0x13165b288908973 0x1a4a277c3390e61) (w 0x112433245078d86 0x14963618c2c8a2f 0x422d1c5e71361 0x2ec44c389f7014e)))))))))) (q (q (q (q (w 0x2bc44445ed8bda 0x126e24d83cc8c13 0x267a359c32f1749 0x23c444246d983ba) (w 0x31a373ca350c02 0x31e17482e5026e 0xe4c1c58183110d 0x1bd401a83e28e63)) (q (w 0x2ed44348713086e 0x119406684aa8e7f 0x17e45a0893c88cb 0x23bc2a880088e8b) (w 0x2606b8463094a 0x280a3b4c5951231 0x30439f479d814a 0x164433582e904de))) (q (q (w 0x172429a86790b26 0xf0c039834712da 0x1ce2f7869b03ce 0xea629383a9165d) (w 0x96a39fc5fd118d 0x1e4212ac25104aa 0x9ac60847918562 0xddc10a821b025e)) (q (w 0xae462083668f47 0x21ea3e0c30b0196 0x1f461c9838d06a6 0x27923f8c6ad0db9) (w 0x4ec249426184c2 0x20be15188469017 0x3072277c0d709dd 0xdfc09b8079002a)))) (q (q (w 0x58407580f106f2 0x5616382a50596 0x1332075c4e91501 0x35c38c40f18156) (w 0x117426e8480899b 0xbe0fb802e8e33 0x2ff241ac0471675 0x2ebc1b3483f8692)) (w 0x275c35788f912ee 0x211e183829b0dd2 0x221a42ac3130e61 0x873853e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(2,220454363217924),(4,609132695986992818824632541237),(8,2109620691987591973784272165289988),(10,29319698045378695052599316),(11,486445391383437365),(12,81002014753206636219023376),(13,16040419495),(18,122610244649100),(22,9408965507256858460330),(23,70126146975197199670255779),(34,3837386673831025123364),(36,7969952807180618244249),(39,257522056647627616066335965208),(43,2679079),(44,70730720768154582065520845),(51,222654191878160),(57,31133418919791601765507113),(58,7821991491139132686360),(62,24181209833117721066348556),(64,1062977070777671843),(66,14227611673),(68,71335183677961896250147016),(77,382836206641291283),(78,117658147291287),(79,963870387829194903),(80,4649079464410648657936),(86,125906229543045),(89,14499519157499955658756),(98,8449581680390435315910),(99,688330328327437770552456183826),(107,974901),(108,4990007617582793537179848369430674),(109,963858841145106578),(110,3984915597021833199658),(117,8560320691627378376857),(120,32988905807877),(122,69823362144992927981772958),(125,75566940559930968700682390),(126,215511124738119),(127,1026937271796375576),(129,423386749323616326),(134,65288746528717261757423752),(143,1794195),(153,4686004453566807531547),(154,4686004453566807547935),(161,1125997774183284880),(163,135252883726505),(168,274854729019146898384798203934),(178,2361390425161636970512),(179,3541982045879048273936),(180,3542063117819367899152),(187,463926292661215281),(203,609136625549358428175966994597),(206,12147146792),(207,3247018808627530489881),(208,396351403905458184),(213,486445941138989091),(221,31435797948646747076198405),(234,125356406538405),(236,9445804936813304217769),(237,137451906982042),(249,116561655931021),(250,68310876637340193592213667),(256,292173496603562474859313479701),(257,4685909894469522038815),(258,67103352950424095817187383),(260,17249067104),(263,55529364185141),(264,3726679200437400870932),(265,609123930094064865855935275093),(275,74355948493304303560343689),(283,4706086072897311371056559204647076),(285,92363339300896),(286,16846201033),(290,3837377660034230853640),(298,490932495651774489),(300,9076667383459068944550),(301,328789163828871193),(303,9445804948358646309065),(304,30830781559936236193562640),(307,8191210153272293974169),(313,31435650401717404431581201),(314,131403519107230),(316,973051399502263973480839192594),(317,16040419490),(334,11879653534),(353,29318849441100411229683730),(359,125906430894243),(369,34088551759894),(373,8412688192243150422181),(374,4353827965996116385811),(376,8412688192243150422197),(377,118209446617235),(378,855785096552431766),(381,3726679198787327926308),(382,8523265057399088947353),(385,8523251546600475345065),(397,12913288357932669026327),(401,12752076954),(404,990909029500002437),(406,4685909893919766388768),(417,2361466997901248151568),(419,463924643527991334),(421,106114617524378),(435,9408663734191557648528),(436,9371729704300569567350),(462,499958389288804420),(466,25390246441303525124358148),(467,8449581673792694001800),(468,117111747322009),(469,1044961021390299300),(479,1026937276964839561),(499,990909030104375495),(500,436900846807425041),(501,32946327961800136819097604),(502,1062975420436652185),(505,427876053152079903),(507,53330676531217),(511,19042832368891128881283088),(513,4095654622005155168302),(518,118211795779737),(519,12148088886),(520,436900846807654432),(521,16577388646),(522,7010587004609114587238),(524,35737685008404),(526,8523427203479959412882),(527,663568806499373810710361538564),(530,10671562892),(532,554002134774620196),(533,123160269340827),(535,12080128061),(536,65289890294415920385376392),(537,8707822583874506489996),(540,99517749076114),(557,14942268070955837972498),(562,9076770979995400216723),(563,1126035161941237907),(564,348491517697090588978451510142279854252102),(566,3837377677628765667349),(570,396363501956341780),(572,55617266225325539949559876),(573,8560320693827207323812),(575,990910679707459780),(582,292185285143130405016711774231),(588,4686004453566807679023),(589,122610110759111),(592,19608181976366408559500213862661472272),(593,56631627382789),(595,495452590638030889),(596,31435797930618605476847640),(598,7416419872882348507272),(599,999917328065290387),(602,2576158204948905229210320479182870),(604,1067482317256540304),(605,68916741670855888258662581),(607,4685909891718998056985),(610,74658179952714309864571032),(614,8052418699641302172941567645597700),(631,571992890830938165),(641,9076793500193768792262),(642,11274821681),(643,1108014716117729458),(647,999920078253867162),(651,9445804950007443751057),(658,138004078960837),(662,32040113316027771239383056),(668,38387305910397901178519568),(670,14832738400),(671,468429889805295654),(687,67103352950386161659338793),(688,55529699729461),(719,129203757678755),(721,3800358068347996520473),(725,119688341907611624944287769),(745,1071984270166769830),(747,963886881912397913),(751,46733271146501),(752,4686026994657910317094),(758,250093207633782273363243466777),(772,382836208453320729),(773,90067187386776791959224332),(780,130307899932826),(794,137451705639082),(820,75566387153117803982545065),(821,54429986775078),(822,5354813653491273922465216791248900),(823,207990550842772254959538970628),(842,8560081976655387877385),(848,4685909892270431715390),(857,55529699713044),(868,7969822195093433688209),(874,69826371108926),(875,396363501016604692),(876,91813382119477),(880,1153061708313116862),(881,62870636635070971071570060),(883,69219342074153467959910546),(887,4685968438514153873433),(888,213857293451268),(889,3911115112128210075664),(890,216056316706820),(891,218255339962372),(892,9076626847213192265872),(893,217706389553168),(894,220459195646028),(895,1416263397510015110796392331549878651709440004),(896,224853215133712),(899,3252489),(900,3350793),(902,3219725),(904,213858098855952),(905,215507366297616),(906,544517586435451098012144985773925164531730),(907,220455168622608),(908,120960709206169),(909,3173164278886963593232),(910,3099206139966084235268),(911,12953493657),(913,3252503),(915,3350807),(917,292183169190877664491053064261),(919,3252519),(920,1153027619828400281),(922,3350823),(923,3219755),(927,1062975421309165769),(928,140203706269879),(929,423386199433338905),(930,8523251547150365360297),(931,8153857244079631663124),(933,3252551),(934,3285319),(935,123314529237294834260738094),(937,12953460894),(938,130307900031154),(939,217710416576588),(940,468400752277266437),(941,224307486343244),(946,3187055),(947,3219805),(948,1062976521021759652),(949,4686026990258857091092),(950,216061149134924),(953,257520848090868980952139612177),(957,17114341536),(959,1466500),(961,9224425985282399314074),(964,34088551882774),(966,1787962040971976708),(967,120960574849203),(968,12148088995),(969,106114550415504),(974,32988905807891),(975,116558433886297),(977,2109608302914574911325188519108632),(979,31435797948646747076108293),(983,7785057475544413298758),(984,468429892825489444),(991,22064925534484117701410825),(992,1148518521636069523),(996,1126029112211030179),(998,10256772556582583205911),(999,6678189785673315573801),(1000,9445602261634724995232),(1001,240188780772721978633261137944),(1003,905319193217540233),(1007,8523427205130032324789),(1008,13422633001),(1009,15369437365),(1014,35737819324452),(1016,9445881521099197046974),(1020,9224480048271284650147),(1022,571992890495377449),(1025,1153061708312854623),(1027,619044377030187124733630783666),(1029,35666558697446785321000982),(1030,140200082071702),(1031,3732416491514034475475223639154761),(1033,7969817698090406273160),(1037,125906229543058),(1039,8449599696438547857609),(1040,138004079018197),(1041,12349513897),(1042,3468384250457521315862),(1043,3579064714899979952159),(1044,4058752127206357917737),(1045,8523224525002375504008),(1046,99517145063570),(1047,90713736273973),(1048,17114325136),(1049,9445602257235738886297),(1050,70126146975193350909665413),(1051,3911115109376611991556),(1052,32989040254996),(1053,486445941139456041),(1054,59380540940329),(1055,106115154444441),(1056,436884902144081945),(1057,125357748953229),(1058,8560118005452541993105),(1059,9408708776785840775321),(1060,463904850171019305),(1061,9445804952208547651729),(1062,126456052408487),(1063,55529364168754),(1064,32988906012713),(1065,4058752127205888016406),(1066,1153027619291472025),(1067,126457260343401),(1068,101716972716072),(1069,117661167190105),(1070,35667370430758769427669033),(1071,100065961246871),(1072,9076870067985375895718),(1073,12349513875),(1074,9076770979996407218326),(1075,118761551708229),(1076,3911115109377417396240),(1077,9445804950007913652393),(1078,8449514108801221181593),(1079,2576158204948905274243567503949862),(1080,959364587500781715),(1081,12953575601),(1083,124809067012292),(1084,120960977666261),(1085,106114751733918),(1086,8560158545546373832840),(1087,869295345141883030),(1088,32040113293503725050495031),(1089,8523224525001905651848),(1091,12953575568),(1092,30240126828564),(1093,572010483352567839),(1094,56631627382820),(1095,8560320698775009566884),(1096,16577446042),(1097,119311307055190),(1098,8523368657784919367830),(1100,12148088985),(1101,9408812373323179147414),(1102,572024229395619902),(1103,824251651749822608),(1104,1107991623554752662),(1105,8560118009301034098824),(1106,819748051182075956),(1107,116561655046169),(1108,1842025578270933025),(1109,1053968221517553861),(1110,1022374296796299300),(1111,2056318),(1112,120960776331477),(1113,801725400429879351),(1115,270245117116358661),(1116,869299194036560032),(1117,999903581619609750),(1118,9408708773487305965718),(1122,8523395679382683590806),(1124,70124745022643749386526856),(1126,11678261401),(1127,69825297104947),(1129,3837319124235667931153),(1130,101167217803411),(1131,454910295165779973),(1132,572022030372397118),(1133,35738288791561),(1134,65289927187899670831825049),(1135,25993897523213369436422148),(1136,59380540940324),(1137,8117540287063797637321),(1138,14462634679850527547410),(1139,8707921674611717644457),(1140,129208187396292),(1141,15704875175),(1142,824254399589310608),(1144,8560320698775009304709),(1146,8449599696438547857613),(1147,4648863263041232551952),(1149,382838957232390169),(1150,3800358072196287201288),(1151,3837386668332997222436),(1152,3800484172986323378212),(1153,69823915520289693616095378),(1154,1040457422434017446),(1155,7932928714643804045465),(1156,7969961819877565268121),(1157,140202498285783),(1158,8560320698774203957381),(1159,328785314464317460),(1161,455615133428830169469295992983),(1162,382835108740366361),(1163,29319919509874975954878481),(1166,7711207445555250233352),(1167,3136275277845490769940),(1168,3726679202636424093732),(1169,797228950245154852),(1170,31435797948646748888268820),(1171,14647169704821623529523),(1172,752158315597078564),(1173,531485236082286662),(1174,35667370430758769427734575),(1175,69823915659915026832359586),(1176,414379550068875332),(1177,968375087236694163),(1178,129757876101284),(1179,864790645532983333),(1180,125909249663177),(1182,8523251547150365376681),(1183,544758000333562733661837115400),(1184,35738154770464),(1185,4706053881015717925476176705003602),(1186,463926292795432998),(1187,391847256133091353),(1190,3394597273062567346196),(1191,454893802491289620),(1192,16624427273292065200537604),(1195,7969952814327645249700),(1196,129205569773722),(1197,31435650374687562276151304),(1198,120960709206217),(1199,30240126844950),(1201,1482916),(1203,140203236565190),(1204,3246874668697624141832),(1205,70125113957525223174881433),(1206,4353868500592994476102),(1207,905324691513983121),(1208,218256615301124),(1209,454903698901245960),(1211,106114550341785),(1213,4353827965997123420182),(1214,14698422455),(1215,129208187396260),(1216,129207985578148),(1217,32989040255012),(1218,32989040255017),(1220,106115691372688),(1221,8560284664479895593158),(1223,131407546130650),(1225,1153027619761332384),(1226,1153027619761160345),(1227,864791196161343640),(1229,8560262142083443769353),(1230,1153027619291398207),(1231,34088551882790),(1232,9445795942808658911377),(1233,50583374045204),(1234,463904850171043881),(1235,4648867771588662247440),(1237,972865490710093833),(1238,14499672300780288917508),(1239,414377898519330841),(1242,7969898764534040232089),(1243,8191327264457341984921),(1244,218262923395076),(1245,118780872923781789647544352),(1246,101167351980185),(1247,8449532113851935424645),(1248,3984965149811403989012),(1249,486445941139071012),(1251,382838957232504857),(1252,486444290798067748),(1253,3837386668332527419400),(1254,4353823444802960932889),(1255,35666780062882019517325337),(1256,7416383839136856023180),(1257,8781695141208057897161),(1260,1108014716319056050),(1261,109961364119641),(1262,35737685082153),(1264,117659959255191),(1265,454903697760395272),(1267,468404600568045576),(1268,292172589650920822259486687236),(1270,99517815996548),(1271,4989943235028163053393220659781640),(1273,3579064689608527872017),(1274,38387305919409498479771664),(1276,4353895527687310065702),(1277,463926291654434857),(1278,3763460089245669244944),(1279,38387305919409498815537198),(1280,1837526928593756245),(1282,8560320698774204096645),(1283,486445391383273513),(1284,1783495275789672464),(1285,46733271146515),(1286,40878466961410817424006821977403351122),(1287,100067035119783),(1288,436899197540278292),(1289,108312969625746),(1291,572024230804463647),(1293,959382182840967301),(1294,292768063391211537),(1295,69823841719803699407298706),(1296,100615448084504),(1297,864790645533081752),(1298,12953510069),(1299,4353900032386247475235),(1300,1031445275444158597),(1301,3837251552646923583513),(1303,468400752277372933),(1304,3246919713490326421521),(1305,972861642219069573),(1308,1765480877145907216),(1309,100067638698036),(1310,1153027620230922289),(1311,51682885672982),(1312,468396903650959368),(1315,3837377657284981891077),(1316,81000243739664874125524996),(1317,807172572763133262769930436646),(1318,31435797948640151952490501),(1319,35666558697440188184322073),(1320,468404601037856803),(1321,119989724767243647712436242),(1322,9445881521098123100343),(1323,1062976521022021796),(1324,99517816127620),(1325,31433584114150981452881941),(1326,31435318297265438485454873),(1329,3726688208735562776580),(1331,292185285143085369019565654038),(1332,1153027618216861745),(1333,499956736397221924),(1334,436899747295649815),(1335,58830852235305),(1337,4501537039771236974642),(1338,32644834507276465109377092),(1339,8412706208291128672397),(1340,572024230268117079),(1342,3837386668332997222408),(1343,122060556427477),(1344,8560320693277451428004),(1345,391847256132993049),(1346,463926291318890537),(1347,216057726263300),(1348,26295833830209098598187012),(1349,119687567279481713177509904),(1350,12282388612),(1351,1108009767845642418),(1352,3911101602428839280644),(1353,8523265057399155925136),(1355,19608344260406572436241149817239355408),(1356,4381515518200931344485162485579785),(1357,179777265418316),(1358,3542139695506580029456),(1359,16778772627),(1360,454892702778163205),(1361,8707854107422362206348),(1362,3173164278886158188548),(1363,2393537275542229060697059556999172),(1365,436884902009823263),(1366,959382182841319577),(1367,9076838541686392299686),(1368,8707908163813372436644),(1369,436884902143983641),(1370,35667370430758769427931209),(1372,7342335617775384059926),(1373,12013813892),(1374,972894631594893445),(1375,572022031244836955),(1376,120959500812421),(1377,33249297426088779860983830),(1378,454903698901245977),(1379,4686026979260921790480),(1380,572010484829167638),(1381,117269383594356077916061712),(1382,4353854988144777797702),(1383,2804112281280459153412),(1384,101553347939365898644881424),(1385,468403501526229000),(1386,12148162597),(1387,125906229436562),(1388,292184981398848812186400325636),(1390,120960574963781),(1391,38387305887873854989656080),(1392,1031445275444158665),(1393,3984965149812410720297),(1394,3984965149811873849380),(1395,148568824678609120487421378564),(1396,1004420376862843026),(1398,436884902009708561),(1399,31435797935129352399659044),(1403,16624242828372074685399044),(1404,270245118056128547),(1405,35667112131297494145056841),(1407,436900846807162889),(1410,1031449123533430937),(1411,12953436321),(1412,7342335617775384059989),(1413,1108014716520554662),(1414,129208120172745),(1415,3837377668281373466660),(1417,30829600855720030204313616),(1418,972878685253345416),(1419,8523220017553987543176),(1421,968391031967482009),(1422,968391031162069145),(1424,454892702174224403),(1426,2056396),(1427,38387453524891685003911241),(1428,125905424130194),(1429,1108014716453175462),(1432,1787958191607398404),(1433,1148555360443310255),(1434,3837377684774920298501),(1435,120960574849171),(1438,572024229798092847),(1439,1044961021926908037),(1441,35738289086505),(1443,15705284821),(1444,87971266175109),(1445,468410098126209032),(1447,1153061708850118839),(1448,9076626847213796245663),(1450,32040260867454665727688722),(1451,31435650374687562141933576),(1452,14765154444),(1453,3579091737048036941841),(1454,3579082729848782200849),(1455,9076870068535265927331),(1457,1107986675685253289),(1458,57430765657770610398552216),(1459,1107991623554752678),(1460,1040457421293019305),(1461,1112518865903722660),(1463,1031443076219551945),(1465,900812295256481924),(1468,463926292661215268),(1469,32040113307019470459617296),(1470,1144036915731415198),(1472,1062977070777917636),(1473,122060556427474),(1474,463901001746030614),(1476,130307497607372),(1477,15906676954),(1481,1058471821681655972),(1483,129205569732783),(1485,3579064689608527888401),(1486,572024230804963375),(1487,12148170884),(1488,14765260959),(1489,15369412771),(1491,1507509),(1492,1153052362061488304),(1493,140204242903215),(1494,1031445275242553477),(1497,3394597273064513642521),(1498,31435650374687562276347921),(1499,391847256133115929),(1500,117111746986124),(1503,531454995149824019),(1504,486424497441030185),(1505,59380540940341),(1506,106115020243113),(1509,1765446791345848350),(1511,3837377660033761067016),(1512,1482789),(1513,454903697760395289),(1514,118210453495961),(1515,9076798001594171441305),(1516,12282405017),(1517,463904850170945558),(1520,55616823431440966698057874),(1521,21762361988639290457923588),(1523,3837386664484639416328),(1525,74355727132375418844422291),(1528,117112149655684),(1529,1031441426817654949),(1533,869299194036617369),(1534,869299193969508505),(1538,15705284692),(1541,7268485587786690797576),(1542,1031445275377049801),(1543,12885401653),(1545,7099155351487940967603626408411166),(1546,15053110669932885622814),(1548,819750800968704165),(1552,1053962173867958469),(1553,125908511531209),(1555,35737685008416),(1557,1031443076219551877),(1559,70730720768154582065520804),(1562,9408965512754416566462),(1566,257520848090868980952139595793),(1567,57430765657765662059315344),(1570,6789185538379278893189),(1573,16322195845417702990692356),(1576,118209782292633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480832,get4 s2480832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d61c78349062d 0x22161c688730725 0x3de4bb80f710fd 0x225e1a482b50649) (w 0x1d245ac29b071d 0x1ba436f40758002 0x23060558aa0917f 0x1b92461c15f122d)) (q (w 0x7c2463c6df0caa 0x2e9a02bc3c700ae 0x79c4fe48cb861a 0x1a744a382e904d6) (w 0x98410b48d1817e 0x98601e825b11fa 0x91a477c03d1395 0x1e410b461f8c3e))) (q (q (w 0x48419148f3842a 0x2446096837891f3 0x222248bc62b0cb9 0x1fc248cc0af037e) (w 0x20623f8c34f0d82 0x20ac40c45f18be2 0xf3e2dd83ce9057 0xf42325c5bb0c95)) (q (w 0x165440c43d18b76 0x166e2cd88188b2b 0x20622e6c5cd1031 0x173c40c46438c86) (w 0x17562ea88188b9f 0x20622e8c5d11031 0x176440c45d38ba6 0x82e2dd820a8bb3)))) (q (q (q (w 0x2062426c5bb1099 0x17cc40c45f78bee 0x18162dd86048be7 0x20622fdc5fb1031) (w 0x17e440c45f58bea 0x1ac635888188bf3 0x2062355c6ab1031 0x7fc40c45cb8b96)) (q (w 0x16762ce881883ff 0x206231ec63d1031 0x191440c46498c92 0xf2e1e588188c8b) (w 0x20620fcc1f91031 0x225440c41fd83fa 0x24164828818912b 0x206242bc5bb10ad))) (q (q (w 0x2a4c40c491b94ae 0x252650688189277 0x20624a5c9671031 0x2c2c40c4935926a) (w 0x2556586881892a7 0x2062497c92f1031 0x2cac40c496193a6 0x259e557881892cb)) (q (w 0x2062462c8c51031 0x3d440c49039206 0x19a6334881881eb 0x2062441c8831031) (w 0xbf440c486190c2 0x65e0cb881885fb 0x206207dc5bb01f5 0x2da440c45bb8fbe))))) (q (q (q (q (w 0x24f649e88188fbf 0x2062181c3031031 0x2d7c40c4975943e 0x261e58b881892f3) (w 0x206220ec41d1031 0x1da440c47458e8a 0x191c1ab86e08ed3 0x263618683929033)) (q (w 0x11a206cc0d90955 0x7fc2ea44699006 0x1122eac5f90826 0x136c25240458bca) (w 0x14dc50b85649007 0xed61da84329323 0x2722219c3c5144d 0x9c41034999836a))) (q (q (w 0x117435886929353 0x85c12682189363 0xaec12081f49367 0x98c03c8be283eb) (w 0x269409b8901179e 0x79c15180d705d2 0x22e045806e80f3 0x5061c682710282)) (q (w 0x8024adc03912b5 0x6c43d142019222 0x24f23d1c32f06fe 0x44c43d49118616) (w 0xbd249ec389064e 0xe0c43d89c5819e 0xd5442343838626 0x272e4c48390908f)))) (q (q (q (w 0x274e3a2804d1311 0x26541c5835112ed 0x275e443832693ab 0x1b9a4efc6af169d) (w 0xce41bc46e789d2 0x27ae26d889493cb 0x17044f8c5f90ba5 0xb8c1e0863103ba)) (q (w 0x1a7419c8a4f0dde 0x190c36d46ef817e 0x280e0b8875293ef 0x11ec24249d593aa) (w 0x25aa23dc3ad1502 0x1664006496b8626 0x11840e38a12941b 0x165c4ec897f0b62))) (q (q (w 0x1d1250ac5ff0c56 0xc1c14d896f1312 0x2c1c3bd474583fe 0x1b260c186c892df) (w 0x223a50bc6011219 0x2eac4b74a198bfa 0x86401b86fa92df 0x104c5b34a1f94a6)) (q (w 0x28b62ca873e944f 0x203251ac2b917d5 0x804173480d8196 0xa8c06b8983058e) (w 0x20ae4e9882a8403 0x25dc0fd891310fd 0x23f41eb89fa9227 0x20c437248fd911a)))))) (q (q (q (q (q (w 0x2ac3c68ae693a7 0xcbc1bf828f002a 0x159200ac16109aa 0x136c55e478d8d9a) (w 0x222c00a85aa93f7 0x5841bf884104c6 0x1f621d807c802b 0x29722d5c4c115f5)) (q (w 0xa6c4b5488b89ae 0x222e2f7888a92d7 0x2ac242ac29b10a9 0x1fc42154a37885a) (w 0x1a140be89d70c8e 0x2c1c40c86c11666 0x10ae3bd81810dd2 0x1dee03680690f25))) (q (q (w 0x2042272c4e51021 0x1bac40841818302 0x139e27388108dd7 0x2042376c6ed1021) (w 0x5fc408456d8ada 0x5ee0bd881082ff 0x2042291c5231021 0x110c40845218a42)) (q (w 0x15c62b888108887 0x20422a5c54b1021 0x152440845478a8e 0x153e2a788108a93) (w 0x20422a6c54d1021 0x1114408456f8ade 0x111e2238810888b 0x2042225c44b1021)))) (q (q (q (w 0x15d4408457b8af6 0x15ce2b988108aeb 0x20422bcc5791021 0x137c40844eb89d6) (w 0x1386270881089bf 0x204226cc4d91021 0x15dc4084187830e 0x146e28d88108aef)) (q (w 0x204228ec51d1021 0x5d440845458a8a 0x5ce0b9881082eb 0x20420b7c16f1021) (w 0x61440841898312 0x161e2c38810830b 0x20422bec57d1021 0x160c40845818b02))) (q (q (w 0x15fe2bf88108b07 0x15522c2c5851021 0x15742ab45558aba 0x15662ae85588aaf) (w 0x13ca226c55d0899 0x157429444f38aba 0x13b62ae84ec8a53 0x29fa1b4c06b06d1)) (q (w 0x110412f455d8a3e 0x1f4618387d084bf 0x25aa364c3130d91 0x1a9457d47f18c06) (w 0x134e269895a9023 0x20aa40cc30913a9 0xc4c489482b8626 0x4ce35181329227))))) (q (q (q (q (w 0x23ba02cc40500b1 0x1a942d544058bce 0x4d609781348bcf 0x12821ffc12f07fd) (w 0x1a7c40744a18d52 0x1a9e3538ad8901f 0x23be27581870b0d 0x1bc3a986450cc9)) (q (w 0x161c0a2818912b7 0x1114333496b8afa 0x290e1e5880293ab 0x12022ddc4e50b75) (w 0x293e22f8a458a36 0xf2c4aa8c2107e1 0x151622284e50a8a 0x34610863d12f1))) (q (q (w 0xebc341846108be 0x23560e688d4875f 0xfc2529c5f10b69 0x1a4a52bc3cb09be) (w 0xd1a285c50b0a1a 0x265216fc67905be 0x6244c443479032 0x1c00581d28a1b)) (q (w 0x206622185868017 0x1ed2043c0870cc1 0x117452148239046 0x1aac4fb49958d62) (w 0x245e31e891693ef 0x1a4a521c74d0ef1 0x151252ec2ad0826 0x1ac41e588030bee)))) (q (q (q (w 0x146c40f454588ba 0x25fc617480388be 0x6240ba895a903f 0x262c1df495b8dda) (w 0x256c52b858707f2 0x11142fb84df0796 0x297e284855894af 0x284a484c1871211)) (q (w 0x1b0c310800b0332 0x18f44bf88e90c56 0x1e1c31c400b8b2a 0x146028823494c3) (w 0x272a4eac60313a9 0xe3a2bdc44b0af6 0xb3c00649cb8302 0xabc1878863015a))) (q (q (w 0xa141468950859f 0x10142d189e70366 0x1612431c1e7007a 0x11141fc4a658896) (w 0x17d4436823694e3 0x1ba11bc595039a 0x140a436c1750312 0x1f4253dc6b10796)) (q (w 0x16a253fc9890312 0x203a540c1c1073e 0x1a9a549c4c10a66 0x2a6410d4a9580e2) (w 0x24a649489649533 0x1992550c54713ed 0x221c1924aa98896 0x16c4210865c955f))))))) (q (q (q (q (q (q (w 0x2c54138808a8843 0xc4441a8237021e 0x17d40e685b5004e 0x178c55a408b8b2a) (w 0x2ac619a837684e3 0x2ad60df832f161d 0xb2a46ac31111a9 0x20da010c021003e)) (q (w 0x2ade3138625035e 0x2b66301844507f5 0xef22bdc6ed0af5 0x1c240848509ca) (w 0xef6300888e800f 0xd240ed8bfd16c9 0x5ec2758586911f 0x26ac1744adb888a))) (q (q (w 0x30aa4d5c2a3179e 0xe8441b4aeb89ba 0x275c08c806e95e3 0x1d2c2194119857a) (w 0x2fc05d86fb12a2 0x6dc05588888867 0xc1c0ff8a26836f 0x29fe3768a7e95e7)) (q (w 0xa6c53f86ed0715 0xa4453e4a7f860e 0x2bd6273848094fb 0xfa257dcc0b0909) (w 0x61c1c84afd8a66 0x2bf43b94b018dda 0x105c20147738a66 0x1d2c530440387ca)))) (q (q (q (w 0x19cc35c8491078e 0x14cc25e889d0daa 0x1fe03f85628e97 0x176c3a58aff0805) (w 0x77431883c10ba6 0x12442e081510ac6 0x233c172826d0ce6 0x1b5435c88250186)) (q (w 0x1a7425e889d0d76 0xc0f844038a66 0x105c1f287bf007e 0x128456387030e66) (w 0x158c201871100ce 0x17042e981510bb6 0x12440ee826d0782 0x1aec35c863105ca))) (q (q (w 0x233c06180c10ce6 0x1a74412889d0daa 0xe25f8533097a 0x54602984e9021d) (w 0x7c633885bf14f1 0x1242201c48d10dd 0x7c6299867703e2 0x124a201c40305d1)) (q (w 0x100c16ec67b05ba 0x105e0f385e503e2 0x30f2246c5190ac9 0x124629984bd15fa) (w 0x7741708ab90ba5 0x1fe03f8564897f 0x12822dfc1cf142d 0x1fc22884710e56))))) (q (q (q (q (w 0x12f434e84168943 0x25da20bc0030a66 0xc3c5fd42938526 0x1cac4e787a08e57) (w 0xabc19381130ea6 0x29e435b86730fca 0xccc29984bd0d3a 0x1f9235bc0030672)) (q (w 0xbaa395c0030672 0xba422784bf0be2 0x258c05f84170926 0x1adc31887a10f66) (w 0x1cac18784f3061a 0xc16e83d30912 0xbae34e84bd0a66 0xbac3ff87430f41))) (q (q (w 0x2e9c3958533061e 0x1ade1ea856285d7 0x7c42de85c10805 0xb7419f834113fa) (w 0xb7446844038a66 0x1e8405f88c3092e 0x2e9c5e2830f0f66 0x12f434e87e5055e)) (q (w 0x230c20184968b7b 0xf1a201c533017e 0x16f2306c60d1536 0xce41a087c305d6) (w 0x18e2175c5330006 0x13cc2408c050c0e 0x29e420185c107a6 0x19c22786730f16)))) (q (q (q (w 0x257c24984970ffe 0x1e8405f87431186 0xcfc1a085330912 0xbac34e84bd0006) (w 0xf043d783e68807 0x16f618988b887cf 0x1b2c33e81f10c19 0x105c2de87b283e3)) (q (w 0x1f940bc84178666 0x183620180030672 0x29e43a486b90ed9 0x29e20f8c1f1078e) (w 0x1dca1e3c6b914e6 0x1cae2de87b30bde 0x145428981f110d2 0xf1c29981030666))) (q (q (w 0x183425084bd08a2 0x1ffc51f82e102f2 0xd0419c85330fca 0x1a7425e8003067e) (w 0x7c620182eb0546 0x2b1c200863914f1 0x1d9c3c584110a32 0x1f4c51c806702ca)) (q (w 0x14cc19c8341067e 0xea4194806085d7 0xea625e872a8653 0x18c425f85db15f5) (w 0x124c227867314f2 0x1fcc21d83a905c2 0xbac0388aff0652 0x4ac3f2846b0666)))))) (q (q (q (q (q (w 0x1a7407087d30a22 0xc19c8341067e 0x7c420184bd0a66 0x1f9420b840283e3) (w 0x7c60f880030672 0xce43f281790805 0x124a001c1f10006 0x19720f8c4590182)) (q (w 0x47419142eb888a 0xca627589b4823b 0x22d21d4c95b0b05 0x2e843a943c78dda) (w 0x105e22285868807 0xa1c37d44a189ca 0x111c2c244bf851e 0x5cc0374447830a))) (q (q (w 0x180423d4173830a 0xbf617e882a88f7 0x3de07b83490b79 0x144e02689890711) (w 0xc2c1c189130462 0x1b2447681088463 0x8c40fd89770616 0xa4c48940f781ee)) (q (w 0xbd207bc0f70fa2 0xc2c110804d1312 0x25dc082423181ee 0x43a149c30b10fe) (w 0x28821c1c18709ce 0xbf418580e11526 0xa4c1c18847103a 0x29fa1c1c7f30616)))) (q (q (q (w 0x1fdc306c8011526 0xae40658933117a 0x183231cc2fd0616 0x66c48387f7108e) (w 0x88c17e830b001a 0x15ec371419b81ee 0x61c580810f1312 0x34c40087f71526)) (q (w 0x66c0148293108e 0xc2c3f983830c72 0x3dc111822d05fa 0xd4c4e2419b8c06) (w 0x8e417783888447 0xc2c14980cf10f6 0x66e0cd887d12ee 0x25dc07b821d0711))) (q (q (w 0x8761a4830b03f6 0x11ac3f884ed14fd 0x43a0cdc21d0336 0x66c185821d82f2) (w 0x66c06982928337 0x8c4079851281a7 0x3dc069822b0616 0x33c1ae82f481a7)) (q (w 0xc2c0fb802f053a 0x52434180a2805f 0xc2c14e822516a2 0x1fa2079c0cb0572) (w 0x227c11940f780ea 0x13418580f30292 0x1a0408d881e81e7 0x21c40798227187e))))) (q (q (q (q (w 0x32c15c804d0616 0x3cc21780f681e7 0x1fd446a80d30fb2 0xbc00682b906ce) (w 0x1ba079c04d008e 0x3dc438814906b6 0x3cc11082f5065e 0x32c3dc83670fea)) (q (w 0x13400688d50572 0x34c3ec830b008e 0x1f041b440f3805e 0xa7411c81fb00de) (w 0xc2c4388105027e 0xae42ed80f30d32 0x178c2ee87ef0196 0x3dc40687f481e7))) (q (q (w 0x23543dc832f01e6 0x1fbc18580d30fb2 0x3112079c5e30bba 0x20d414e8295019e) (w 0x1fbc01780f3001a 0xc2c2ed85e30bba 0x3de1368c4a81e7 0x46e185880d0019)) (q (w 0x3209fcc511011 0x13ac5384149906a 0xf342ec419b80a6 0x66e301819a83ef) (w 0xbe2110c4d91161 0x1a0c230845d01b6 0x136c1e840db8d22 0x14cc4a4422587f6)))) (q (q (q (w 0x22c2113c4510966 0xe54446422b8a46 0x141a118c487045b 0x26440b242338b36) (w 0x1aec1968b9d00fe 0x16641de42938a5e 0x2cf42f086d485df 0xbd631b81e50676)) (q (w 0x3de4a280f704e1 0xa94153802107d5 0x861628b0f15ca 0x1e7462582a515f1) (w 0x2e0450a88aa85fb 0xcb62ff868308be 0x170c2e3826d03dd 0x9bc132837686b7))) (q (q (w 0xd9e26c847e84cb 0xe3a132c2650c75 0x21b42c143698ea6 0xade15b87f88707) (w 0x223a1dec6ed13a9 0xad41c38b0704ee 0x5d43a94277912e 0x5060a0838a870f)) (q (w 0x2342238b7d0b0d 0xe4c1aa83531312 0x61c2758909071a 0xe341c3838a86a7) (w 0x17bc51543878dda 0xfee3a989ca87d7 0x2172223ca3913d1 0x267223fc69d0bca)))))))) (q (q (q (q (q (q (q (w 0x7410b44b38ea6 0x1654529401d8026 0x144e32186e48a0f 0x60e0c1829f011d) (w 0x1a4a2bdc77f0d25 0x8aa2cdc5990576 0x52c52f422b89b2 0x8b611684828bc3)) (q (w 0x542306c00101fd 0x14dc09e46398622 0xb9a340c0bb0266 0x183c53946c9866e) (w 0x267c19983228c1f 0x200a371c1dd11d6 0x34445d472b89ca 0x111e37a84468e97))) (q (q (w 0x155e284814b0aad 0xb7654182dd05d1 0x37e230845d01bd 0x1dce2758187021d) (w 0x1a060ac83410d01 0xfaa3c5c525100d 0xaec3e447af97a2 0x117427947b98d86)) (q (w 0x1f260df85ac8f7f 0x1f46444824d1071 0x121a15bc6b5056d 0x24f23ecc4850f7e) (w 0xc1c13b8349056a 0x1fbe0e382ee84ef 0x42e0848b730215 0x1db2226c84b0899)))) (q (q (q (w 0x18ec05087850a62 0x27e42e1826d13ea 0x9bc49647f58b16 0x200641187a48ff3) (w 0x6fc401c9630f85 0x17a42d48807834a 0x2d7456f480d8b16 0x18ec28c837b1047)) (q (w 0x1d6c3c287711152 0x2b3a1bdc76d0dfa 0x20ae413837f02c6 0x116430780970929) (w 0x9740d7882b1896 0xdec312861111c2 0x20341cf83990736 0xf0c2e1826d12da))) (q (q (w 0x17a426889450b16 0x4e42d5425d8d32 0x1164033882b892a 0x9b41ad8c4b0e66) (w 0x211e34c83c30b86 0x2a1c425c4590c1d 0x209c44087130dea 0x170c136896d108e)) (q (w 0x217634c84d10786 0x14b43b888a90919 0x238431286fd0eb6 0x974147885d031a) (w 0x20341cf83990736 0xf0c2e1826d12da 0x17a426889450b16 0x934470418d8d32))))) (q (q (q (q (w 0x1e34350425d84a2 0x1dc4454863b0a32 0x1db437e875b0f0a 0xb841fb8712891b) (w 0x116437a8c4b104e 0x134434c8811092e 0x212c37b42e18786 0x14641be876f05b6)) (q (w 0x1c4c0f78b5d02c6 0xb6e13684d10e5a 0x2d7430782ab108d 0x1d9c37a851908b2) (w 0x974170853505b6 0x23840d7839f031a 0x2514136848d0c4a 0xe641e185c312da))) (q (q (w 0x13442c5880d0736 0x123453786990bd2 0x25b440683990736 0x162c1e185c304da) (w 0x1a642f484d1128a 0x14641018868831b 0x1e143b8828f0c76 0x80e3b686fd06f6)) (q (w 0x15a4155c13b06f1 0x56c555835b07aa 0x20a16dc69909a2 0x1c4a170c43b15fe) (w 0x1dd416d854316b6 0x183a16dc4d10e5a 0xd6c54389ad0132 0x158c1b8809987aa)))) (q (q (q (w 0x1df439785430aca 0x1bd431987010df6 0xaac2b2437b96ba 0x2d7400c837b02b6) (w 0xb6c38687670a32 0x6341cf88e1035e 0xe6410186110c66 0x17a42c5880d0736)) (q (w 0x80c31284d10d32 0x134440683990736 0x4ec3808c148407 0x158a155c56506fa) (w 0x1df439785430132 0xdbc0ad88a90df6 0x1bd428c8b5d0556 0x1c4a04cc6330ece))) (q (q (w 0xd6a155c15b02c6 0x4ec19b856907aa 0x1c4c2a182e085b7 0x1dd4155837d05b6) (w 0x6bc12980990e5a 0x162c312863311c2 0xe64101825d073e 0x63434c85e909a2)) (q (w 0x208a04cc80d0736 0x1dc431d837d0a32 0x1db437e87850556 0xe6c101825d0132) (w 0x266268880d0732 0x10ec101c4f70ad1 0x282431d42e196ba 0x6444fc437b8f0e)))))) (q (q (q (q (q (w 0x13ec27c83d50cfa 0x14c416d85650ad2 0x1a642f484d10b16 0x27e40c8835a891b) (w 0x15a427c83d50cfa 0x1b3436583390aca 0xdec397848d0142 0x17a417084010b16)) (q (w 0xde2170c4d10d32 0x2034170837d04ba 0x27e427c86b685c3 0x95c0c9818f0cfa) (w 0xdc4403858b0c16 0x14bc35d86d306de 0xaac0508acf0e6e 0x1004170815b02c6))) (q (q (w 0x20341cc839f0132 0x182a04cc69909a2 0x1cdc35d86d306de 0xaac0508869159e) (w 0xf6c3fa856902b6 0x278c2e081e10076 0x6d4537828b042a 0x17a434c84d10132)) (q (w 0x266406839f0732 0x158a0c7c52f157d 0x7ba0c9c4ff09f6 0x158a12bc191150e) (w 0x3052170c4fd09f2 0x15ac2b1815b1152 0x64c3b686b90a32 0x69440141938ece)))) (q (q (q (w 0x189400b835b91c2 0x95c33e82e10eda 0xf5c4b985c5073e 0x2642e183d50326) (w 0x20341cd8399031a 0x134434c85e90b16 0x1894359835a802f 0xb8422d876d012a)) (q (w 0x95e312835a812b 0x1bea101c2030ad5 0x1d6c101815b02c6 0x64437a82a704ae) (w 0x1cbc39a80950cfa 0xe6c0c980170e66 0x17140c6839f0732 0x162c04c85c307aa))) (q (q (w 0x1a642f484d1101a 0xdfc5558bca802f 0xb6c38940958556 0x974129837d0106) (w 0x23840d781ef012a 0x14643b886fd0c4a 0x1cb4155856b0406 0xf541eb8973002e)) (q (w 0x134404c85c30b8a 0xe6c2c585e90d32 0x1ed200bc80d0732 0x20e3cb88010622) (w 0xb9404b8a8711c9 0x4fc04181ed05c6 0x1ecc1bb832f0f42 0xdf40b08065073e))))) (q (q (q (q (w 0x5c143858b0ff2 0x1a642f4880d031a 0x6d40f2821480cb 0x17a400b828700ca) (w 0x1e944528796802f 0x4fc58e87ac80cb 0x2562f48a808107 0x25e31286270ed9)) (q (w 0x1eb43ca8b1d0f55 0x63629184808133 0x202400b822b0ffd 0x64c0bb837e8327) (w 0xa9c15280f682ef 0x1f0c0df8983058a 0x162c04a858b0d32 0x203a07bc1771282))) (q (q (w 0x11a440e81938d9a 0x130434c87d510b2 0x7b619986310786 0x20743ea88590325) (w 0x170c00b81ed0412 0x25140ee858b0786 0x3dc0bb89410982 0x3de34c85e906f2)) (q (w 0x14ec35d833d0da5 0x2a7431280970c76 0x1a642f485c311c2 0x1d7c14383c30b16) (w 0xe6421f875d0eca 0x115c4084177802e 0x1c1438380971516 0x21a20c9c6250732)))) (q (q (q (w 0x204424b8457017a 0x14ec04b41ed8786 0x14e413280a10f0a 0x18940c9803f03da) (w 0x170c470825d07c6 0x13042c586990bd2 0xe64143828b0786 0x2864468177073e)) (q (w 0x1bdc01f80b90929 0x2a2c2f3403f8e0e 0x130434c8a91007e 0x1bea01fc3990786) (w 0x125c22c86f70186 0xf0c26086990b56 0xb9c19b86fa8173 0x19ec22c848b0dee))) (q (q (w 0x183c16f849482ef 0x170c01f80b902ee 0x251442383c30d32 0xfe2f4858b0982) (w 0x4ec09c89ad0ebd 0xf8c54e80b9087e 0x13041cc8847007e 0x17a434c89450786)) (q (w 0x6bc12785a50b16 0xa2c14380a10382 0xfe00b858b0bd2 0x189c548882b1539) (w 0x170c2d283dd073a 0x13042c586990bd2 0x9b40d780170786 0x17a434c858b0b86))))))) (q (q (q (q (q (q (w 0x17a446989450786 0x128c44683c30982 0x7843a68a4a8143 0x32446f87250b26) (w 0x32636089d28173 0x209209cc1730b09 0x102a096c131025a 0x228c10541318a7a)) (q (w 0x64e216840a82ef 0x6be5b78ae108be 0x18f435883cd0ba5 0x44c1b441ef92a6) (w 0x111447741218242 0x95e28e8130849f 0x29b409981350279 0x472099c5370682))) (q (q (w 0x111409c411d869a 0x4f634c892a8273 0x2fc41e68b2905dd 0x2432132c45d08c2) (w 0x1e6a16dc1d10be6 0x152c4fb42df8996 0x50417c42ef8412 0xd6e31684208283)) (q (w 0xf0c09e43698be2 0x6fc197802086f7 0x256a1cec5dd002e 0x11c21eac4450bee) (w 0x6ea1ebc29315e2 0x1c043b141bb8162 0x168c5178aa487c7 0x218c146871a8803)))) (q (q (q (w 0x2fc05d840104c6 0x20a442985c90b26 0x179434e8bbf08fe 0x2052200c7a103ce) (w 0xb3c3e14421894e 0x1f9422cc4210802 0x116e23f867910a2 0x6c422cc4590f6d)) (q (w 0x3415882d488d3 0x11a604881a508d2 0x108422c82af0159 0x38455384690362) (w 0x19e40f3869d0802 0x10860d9847f0b26 0x1bd43828aff0081 0x108403980c1091e))) (q (q (w 0x172420080e10366 0x11fc2c988530d3a 0x17940f3845b1366 0x214c09b89a68843) (w 0x108410a826311e6 0x11662f2882903ce 0x31c04987d10661 0x1c9439d84590006)) (q (w 0x85447982630e2e 0x1004070845b0842 0x79c42981370d3a 0x11fc33c85e51052) (w 0xcc6609856884c7 0x37200cc6290031 0xff42a185630836 0xf64198836f0032))))) (q (q (q (q (w 0x1c0c385823f0082 0x1c443bc87390f02 0xf1200cc71700ce 0x1ec01d83311486) (w 0x28bc10c801902c6 0x129c20080e10516 0x214c09b869d0b92 0x11fc2c8859303ce)) (q (w 0x20a413183350672 0x2bfc37d40198bca 0x19e51782190dee 0xa441b887111595) (w 0x1cc060848f00ce 0x164c13183350032 0x11fc2e48829026e 0x79c2f2869d10a6))) (q (q (w 0x1fcc60687fe8033 0x19e28888151012 0x20143fb8a190fd5 0x19c2b3852b0abe) (w 0x12c423f84a70b12 0x179410a81a5098e 0x6426884bd03ce 0x29f403d82911152)) (q (w 0xcdc19a87010bca 0x134425e83c50ea2 0x179434e85c90032 0x19e2f2882903ce) (w 0x1ce1878ad712ad 0x1ef444481a51431 0x1fdc3f583ad00e6 0x131c25888050fba)))) (q (q (q (w 0x2442c484a700ce 0x1d4439380c70126 0x38426885c9078a 0x11fc33c869d0802) (w 0x17944298019097a 0x6c4444407383ce 0x219435687c500f7 0x30403d87ba8183)) (q (w 0x24c05a83c1098e 0xf143a88727018e 0x100407084d10b92 0x179442984bd0cf2) (w 0x157c29586cf03ce 0x1a7400c84b100e6 0x1f9a060c47f0ce2 0x30206ec7db1136))) (q (q (w 0x1b3c06e8401059e 0x11fc338855f0a56 0xf0442980b500e6 0x1a742f281e70b92) (w 0x6425884c700ce 0x1fec44d881680cf 0x157c29586cf00ce 0x19c41e080b500e6)) (q (w 0x11fc25385c910a6 0x12c40f385e50d3a 0x1e200cc019098e 0x172200ec1b9003a) (w 0x14444a140678786 0x13ac222824f0bfa 0x12dc22880670fe6 0x2d2c3f240738dda)))))) (q (q (q (q (q (w 0x1ffc1fc80730062 0x129c40a80c50bfa 0x19c3f984eb088a 0x79c2f2869d1012) (w 0x19e1e880190802 0x1ce22285fd0ccd 0x157a03cc4e10abd 0x6403384e10a96)) (q (w 0x1e403340c18802 0x2072033c4010032 0x1a7423f86710d9e 0x19e033852b0182) (w 0x1c5c3bb854300fd 0x11cc3e687250e46 0x1e626389a31422 0x14ac2a684b30da5))) (q (q (w 0x744a7407f8dda 0x4ec1f9401d83ce 0x9b4137899e8183 0x1b40b888dc818b) (w 0x17c5dc40dd8626 0x9dc33f8146826f 0x5c63478974828f 0x8661998a95110d)) (q (w 0x1bea11fc0a712d1 0xa3414286f70342 0x168c4f381b317b6 0x79c01e840510c6) (w 0x1b3409d834484c7 0x19e42e383c50e86 0x9bc39e87490002 0x25441468a1e84ef)))) (q (q (q (w 0x9bc13b82e90176 0x79c5df81b30dea 0x2fc1e2426f834e 0x9bc33582e30b8e) (w 0x6cc0d386f50e92 0x9da0d3c1e7177e 0x10cc5ed82e9150e 0x85c4798a6b0066)) (q (w 0x19c2678263034e 0x1a740f385e5177e 0x69e01b8a408067 0x1e5a0d9c7d707e9) (w 0x98e3e387cb0002 0x1e820bbc1770471 0x280c3984085810a 0x21cc3984239871a))) (q (q (w 0x30c36442398472 0x221c0c488848187 0x9be15187d48313 0x218213bc1bf0041) (w 0x2472167c64503fa 0x13641b38587072a 0x93e376824e85d3 0xcc60d482a50589)) (q (w 0x2b42144c28917cd 0xaac38983790276 0x1d8438180410512 0xcc437b86f10dea) (w 0x131c00085e515da 0xd16023810e8513 0x1c721b7c45d13d5 0x86c00982a701d2))))) (q (q (q (q (w 0x6c420c89dd184e 0xf16197828b0662 0xe1a1ecc5e50f9d 0x105a0c4c6ed0312) (w 0x37a1eac4e507aa 0x1d4a02ac05500d2 0x23b2034c83f137a 0x5cc0878109009a)) (q (w 0xca60bd832881bf 0x165433488f104c9 0x2ab2132c7df0bea 0xfce1d686e708c2) (w 0x77c4448a5b12bd 0x45c37141a98352 0x10060f58ae687fb 0x27a20dcbf10901))) (q (q (w 0x27841958323029a 0x1f541848a26813f 0x85452881dd03c2 0x6fc19881ab04a2) (w 0x11b41eb414d8bd6 0x253c46b80a90022 0x183406b87d504de 0x1a2198c5a108d6)) (q (w 0x131c0a683310612 0x17ac53787e50dda 0x1684235860d01c2 0x1b643f84069837e) (w 0x16f43ea87f30666 0x6fc3d9814705f6 0x207403481790dda 0x2074235860d0fca)))) (q (q (q (w 0x2e7453040698b42 0x536550881c828f 0x3aa198c7531601 0x299a075cb6f17e6) (w 0x190446643d78786 0x10ce00188088843 0x2e2c40a8bc30f85 0x188415786230812)) (q (w 0x90c210868b0d1e 0x17e42e84243919a 0x1166342868f03fa 0x8ea22dc0d71475) (w 0x11643f2823b885e 0x55415784210486 0x8ea121c8cd02f2 0x1eaa11dc155055e))) (q (q (w 0x1f92210c7cb0ffa 0x26fa11dc1790476 0xf0c081445980be 0x14ac3ff87f31012) (w 0x2447c85d71706 0x2cfc080884d04fa 0x17fc1e78835046a 0x1a4434282cf053a)) (q (w 0x116420585bf119a 0xabc3e18047039e 0xad40bc82430476 0x260b5817b0d1e) (w 0x303c0df89830fa9 0x205415a82af0f86 0x1ed2004c1790012 0x2d22080c0d70d46))))))))) (q (q (q (q (q (q (q (q (w 0x5ae4188103863a 0x1a3c2d883b70111 0x41424e8ae88477 0x148c57a410f821e) (w 0x20240158b1a8487 0x20742f08003024a 0x1a143ea87ff12de 0x1f9415a80090d22)) (q (w 0x19c43fc86d484fb 0xb3e3e98b9d0c6e 0x494280805f0a51 0x10ac2f04469824e) (w 0x1f9413e846b08d2 0x8c083427d8012 0x1eca212c14f084a 0x492215c7c315a6))) (q (q (w 0x28cc01188870242 0x60a090c009020e 0xe3c07c888700b6 0x221a07cc7530312) (w 0x3e409041038206 0x15bc2b68571084a 0x3e600487e504fa 0x44c090c6ed07f5)) (q (w 0x9f408180f9024e 0x9207cc0090fca 0x26042da840b0056 0x73c2ff804708b2) (w 0x38407f80750842 0xac58d8554804b 0x178409381250a02 0xdac60780250486)))) (q (q (q (w 0x24348868f103a 0xad415780f90f86 0x16d42ff8314804b 0x8c014802b021e) (w 0x1a3c41785b68047 0xedc016840a821f 0x14041908b8b021e 0x1a2c347812b024a)) (q (w 0x2415e868f0046 0x1f0c01287d5181e 0xad415780f906d6 0x8c2b088148047) (w 0xabc07c87c30faa 0x286c3f94023856a 0x17c1da40258d22 0x193432a863f0816))) (q (q (w 0x1a140b586df0dca 0x812016c55d0d16 0xc19c880909ba 0x24016881d0faa) (w 0xabc3e180d70046 0x1d43ff402d856a 0x43e1b58c0f01f3 0xb140d285b31029)) (q (w 0x303c150868f109e 0x1b94328864d06d6 0x43c40e816b0dbe 0x1a2c34287c3005a) (w 0xb60118009055e 0x322102cac10f1d 0x1a1407f881d0c7e 0x4ac02f840b00b6))))) (q (q (q (q (w 0x102c5c986911706 0x4ac02f80290056 0x2434780e11706 0x1a4401682430046) (w 0x10840e789808193 0x9f61b58c0f00ea 0x20740b582090dbd 0x1a2c342827d076b)) (q (w 0x1a4412180230012 0x102c15a82af0f86 0xb4064851d0a7a 0x32407f83b48193) (w 0x1a14070802d0486 0x8c00486910d16 0x1a140b58c34805b 0x643d940c98d16))) (q (q (w 0x1f542de863d0242 0xb43f2877b0c62 0xaec13d82b50012 0x2401687e50206) (w 0x17642f788fe81ff 0x138427583cd0fe6 0x2e120b5c6850d1e 0x196c0a98953016a)) (q (w 0x1a143c9806f0642 0xad43ea82bb1352 0xc4c3d982af0f86 0x8c2c2808d071a) (w 0xa5c0048103071e 0x1f0c3d981b102d6 0x26a414180ff0faa 0x40c1c7838d0626)))) (q (q (q (w 0x24157802d0fca 0x100a046c2b50576 0x40c1c7808d0a52 0xb420484070fca) (w 0x1a440a408d8012 0x188431587c30ffe 0x1a3c29481270642 0x32420484070d16)) (q (w 0x3fc15780090046 0x1bb43f240c9811a 0x236064808d005a 0x48414b82470ef5) (w 0x24081838f011a 0x1d2c3a940c98576 0x8c3ea80031012 0xad440e80090206))) (q (q (w 0x40c36f838f0192 0x1a2c34280230012 0xc4c15782b5062a 0x243f28103071a) (w 0x17c20540c9805a 0x3fe3488b830256 0x6416786cd1349 0x4cc2ed85f10033)) (q (w 0x6609980188243 0x19345c583fd0ba1 0x1a14347892f0476 0x620a9c2bb056a) (w 0x205409081530bca 0x131c001880900d2 0x1f543ff87b304ae 0x1444064802d01c2)))))) (q (q (q (q (q (w 0x24011808d01fe 0xad4157881d0202 0xabc3f285bd0f86 0x1f92034c009005a) (w 0x8c034802d117e 0x1f92034c68b0d0a 0xb400480690206 0x23621987d480d3)) (q (w 0xad4015848309ba 0x1a43488243103a 0x326206808c8057 0xf7c2b5807702c9) (w 0x4cc19f87d313fe 0x1f5401284d105ce 0x2d404f8bd70782 0xe54013847d020e))) (q (q (w 0xac09283210192 0x1a2c15080e1103a 0x157409b840b0c0e 0xabc22d82050a22) (w 0x1a43488243056a 0x1a140048023005a 0x1a2c34288be804b 0x8c01687e50206)) (q (w 0xaec00680250012 0x277c3ea4009857a 0x2b6c12b863f1306 0x20743d981b10412) (w 0x8e197846b00ea 0x962c686250b4d 0x2de2013c1871065 0x70455b402b836a)))) (q (q (q (w 0x1a604287e4805b 0x8aa03bc52111e9 0x38442d88a709aa 0x117c15a8a8e813f) (w 0x117428580a28193 0x1bb41ea40ff81aa 0x40e11283f48203 0xe1a083c4491341)) (q (w 0xc0437689930a1a 0x4de22586668243 0x295a0a9c3e30879 0x139c52241658dda) (w 0x113432e416b88be 0x81628887188383 0x9e14d86ed004d 0x266a112c54b1039))) (q (q (w 0x2d42b480ef086a 0x26541e588950a56 0x8ee26d845d0bee 0x102c02c868d00ed) (w 0x13941d685fd11d2 0x82440e40778e56 0xa5e1d285a884fb 0x96c10d803702a5)) (q (w 0xcbc100403795aa 0xa862f782148403 0xf32167c6431039 0x1e8a177c94b05de) (w 0x2cc425f43218516 0xe541e081b2870f 0x5c55a813d0fe6 0xbc08d40178bba))))) (q (q (q (q (w 0xa244e887b300b6 0x46e00087a10fe6 0xc2c01787c10291 0x23dc13582a0827b) (w 0x2d0c14581b10276 0x205408d813d0f66 0x99c0378071002e 0x191c3288657119a)) (q (w 0x1b7c46385130c62 0xb64357835f0e82 0x177c00087a10a56 0x22bc40e832f1416) (w 0xb0c1c38ab0802f 0x1f54060811b9306 0x177c03a8a0b002e 0x5e3e187ff065e))) (q (q (w 0xd7c1858213027d 0x2aac08d40c18d5e 0x107c5e0411b865e 0x56c38786fb04d2) (w 0xa2c0d88aed12e2 0x1ecc4288b43184e 0x2408d87d50182 0x177c03a8a0b103a)) (q (w 0x1f0c00087a1065e 0x2922004c0170ffe 0xddc0b182ab04d2 0x1bd438784bf06fe) (w 0xcbc16282a512e2 0x24944938756802f 0xb1203aca110592 0x3062ef8a0b1662)))) (q (q (q (w 0x96202cc40700b1 0x4f618082ad0282 0x15a42f483db1569 0x68409d87030086) (w 0xa3c0df80170de2 0x1e741bc837f0516 0xa9435980ab02c2 0xcbc40a84d5109e)) (q (w 0x12fc544880a802f 0x29520a0c28f050e 0x2074457852b0412 0x5740718a090926) (w 0x35c199814106fe 0xa9433d85610faa 0x5c197884f12e2 0x38e40a86b30156))) (q (q (w 0xddc1bc8157097d 0xcbc427897101c6 0x38e40a86b30156 0x22342f485450fe5) (w 0x136424383950b52 0x148c0df80e31012 0x19e400b80010ffe 0x38e1978815109e)) (q (w 0x1fcc40482310a89 0x38c25884d70986 0x20540df80170a46 0x27a00bc0010ffe) (w 0x43ff84d500ee 0x151c40e40e3802e 0x3c619780f08283 0x121424381030f7d))))))) (q (q (q (q (q (q (w 0x21e448584f28207 0x10d408183ad1156 0x28540188569180a 0x1abc15a81a10276) (w 0x46c3ea88f704ca 0xde43ce80f10bfe 0xa3c14386c10f66 0x541bf881d0516)) (q (w 0x5c070832f02c2 0x5607180010ffe 0xbf44a383370801 0x2b0c24a826d0cf6) (w 0x178c071832f07ae 0x1dc3f980d701e2 0x43ff8017002a 0xdd43fc8ae68207))) (q (q (w 0xb1c1c381ad0cf2 0x39c07280bd0596 0xcbc3ce85e30206 0x1fcc01c80d701e2) (w 0x1ffc00b801500ee 0xf0c1f0803d0002 0x38c2f1822b1012 0x5c00a80770fe6)) (q (w 0x1f5205ec0010ffe 0x43ff82650dde 0x1ecc3f083c481cb 0x2074115880901ca) (w 0x1dc07180bd05de 0x43ff8017002a 0x5c1ca83b3164a 0xf1205ec0010ffe)))) (q (q (q (w 0xcb42d887b30bb6 0x1e3c346845f1716 0x542918017090a 0x5605e80010ffe) (w 0x4fc3ef84890799 0x2f658283f2802f 0x38e26180bf05b9 0x1a0c2b785730901)) (q (w 0x39e30687fe81cb 0x88a078c2ad0605 0x17f41d541038612 0x4ee2f889168237) (w 0xef20a4c6a903e1 0x17fc01741578536 0x3ce0798856805f 0xd120aec59505b5))) (q (q (w 0x13a407541638622 0x6ce362846681d7 0x8da0f8c5fb075d 0x118400342098622) (w 0x84e348881a800f 0x4e2111c30906a5 0x16541b4413989d6 0x37e18580de8463)) (q (w 0x592061c6a90185 0x1a8c09a41658a8a 0x2e2f8800a826b 0xfa11bc6a504e1) (w 0x4bc096403f851e 0x4be35283d6825b 0x17b212cc6ed0751 0xcfc24c42658992))))) (q (q (q (q (w 0x9a634b86ce84cf 0x38a07fc2b901fd 0x130440740e38d52 0x9c600a832084d7) (w 0x4ca130c5ef04c1 0x1abc40e41338d46 0xa26356881c850f 0x2072150c6bd1039)) (q (w 0x1aac40e42cb8d7e 0xb76374881c85b7 0x2072177c35f1039 0x191c40e42fd8c7e) (w 0xc861aa881c8607 0x2072196c34f1039 0x154c40e43458c92 0xd4e2a8881c869f))) (q (q (w 0x20721aac3651039 0xd6440e435786ae 0xd7e1b1881c86b3 0x20721b0c3611039) (w 0x153c40e43638dd6 0xda6370881c86cb 0x20721bac6dd1039 0x1b6c40e43878dbe)) (q (w 0xeae372881c8753 0x192a1d7c6c70ab5 0x1b1c2aa43b58d8e 0xef63638558876f) (w 0xdee318837b059d 0x7621e2c30306e9 0xd7445d41d9853a 0xf56177891086bb)))) (q (q (q (w 0x12ac0a7c14f0779 0xf6e291848687af 0x21e21efc2ef06e9 0xbbc10343e38a3e) (w 0x44c1d7420786c2 0xfd6421812a87e7 0xb22175c5f705d5 0x17dc28b43fd8dae)) (q (w 0x275c0be81268803 0x53c4ca4403822e 0xefc1fc414f86de 0x5f4037436f87e2) (w 0x1ae437943bf828a 0x4721f8c5690822 0x476204806d048e 0x91e475827b0ba1))) (q (q (w 0xfe61cd81b51249 0xb6c203c32d06e9 0x103645782cf05ba 0xf34220842d0cb9) (w 0xb2c150834f0816 0x16741ba83690b9e 0xb6c3a989a906b2 0x102a1a7c2cf05ba)) (q (w 0x2aa220fc2cb0542 0x17345078aaf053e 0x104c33f86850b96 0x147420544218dda) (w 0xfbc0474425885a 0x18641c081230cca 0x109430a87550972 0x15d42bb86ed055e)))))) (q (q (q (q (q (w 0xebc2c2830f09e2 0x12e4436834d0896 0x10942048b970eaa 0x23e0c486ed055e) (w 0x48e1438321070d 0x102a187c59514b9 0x53613e841f029a 0x180c22286ed10d5)) (q (w 0xd641ab806e869b 0xebe0c0839286af 0xfbe3d980670fa9 0x1092219c51b0815) (w 0xa6c1d7443d8c2a 0x10921d7c6ed061a 0x26643f944258c56 0x188c21287b3102a))) (q (q (w 0x11061d785230ffe 0x112645384cb0f31 0x23c16d834f12a5 0x10940b2862f0242) (w 0x11141a685f70cca 0x148c376843d085a 0x20f440a408f8882 0xf7a21ec623069f)) (q (w 0xa241d443df850e 0xe6c53a4441844a 0x20543ff85e90996 0x188c291844d8fe6) (w 0x2e22212c4250a22 0x24043ea4459885a 0x180c1a787b288cf 0x116421286230bee)))) (q (q (q (w 0xd941af836888d3 0x111413e87b303b2 0x14fc40a4473884a 0x11f42f5881488fb) (w 0x185c16d85d103ba 0x111413e86650506 0x188c239834f084a 0x64e22c819308d2)) (q (w 0x11661b483650ea5 0x14744c7851d0325 0x23c48a87c28327 0x17ac311883d1386) (w 0x10941a687b3036a 0x2054216840b0c2a 0x148c3ff851d1716 0xdbc5848808811f))) (q (q (w 0x111441e85f702ca 0x592234c7ff102a 0x11a425b880911c2 0x1e8427585850a56) (w 0x148c0c087ff011e 0x1bb41a687b3036a 0x20540c986970c46 0x147420586151716)) (q (w 0x23e2128445085a 0x23c3f2852301cd 0x23e0c9851d1716 0x23c32f85790cc1) (w 0xc240818330884b 0xb2c1508130885b 0xe6c49888090882 0x9f417587f30996))))) (q (q (q (q (w 0x148c3ff808f0a22 0x1154016846c8263 0xe6c238847708a6 0x1fcc22685e90996) (w 0x39c3f286ed05d6 0x168404785110262 0x95a016c5230ffe 0xdba016c02d0c7a)) (q (w 0x225c3f241319316 0x187417e83ef01ce 0xdbe2d086310c36 0x16143a9814b12b1) (w 0x113637681810cc6 0x6d4222828b1531 0x1f5414188fe88a7 0x17741b7844d0cc6))) (q (q (w 0x1bb43d981b508d6 0x177422987e506df 0x180c3d984450b16 0x9f41128584889b) (w 0x1f9403480e702f6 0x11341e8836f08a7 0x11ac22285a10c06 0x114c0ab836e889b)) (q (w 0x23c226813107a2 0x95c222802d0b42 0x4843ea413188d6 0x2ecc01987c306df) (w 0x20240ab84510f66 0x13ac26f80690f42 0x144423581310962 0x1ffa098c02d011e)))) (q (q (q (w 0x114e098844d8a46 0x1ecc3f9802b0899 0x1f0a226c453005a 0x39c07c832f0fc6) (w 0xb44348824288a7 0x454093445588a6 0xce407887d488d3 0x11ce1bc80f18666)) (q (w 0x9b402b84c3033d 0x1b4429589951012 0xb8c33a8191119e 0x45405180b505ce) (w 0x7140e5882d17e2 0x21643d082af05aa 0x3c434b8ba70622 0x121a02bc7b30fe6))) (q (q (w 0x1394291848103e2 0x55431c87a102c2 0x17a402b419188e6 0x205407385dd0bd6) (w 0x1a442308438833f 0xe542918b36838b 0x20b419c888d1082 0xb4416a8859034a)) (q (w 0x6443d0820d055e 0x1940aa89e48323 0x38427480490c72 0x12610682bf0322) (w 0x5840e284e50319 0x97402b40658f42 0x1941be83d3041a 0x2e9c18888590672)))))))) (q (q (q (q (q (q (q (w 0x83440a80e70092 0x163c4a882e68093 0x16b42d389c3073e 0x99c126828f04a2) (w 0x2e9c18888590f42 0x1fcc34b820d06f2 0x7141fa848480af 0x1e8442080658a46)) (q (w 0x12402b837302aa 0x22640738815033e 0x3c41b880f680af 0x205402b836d0672) (w 0x19202bc0490fe6 0x55418887a102c2 0x103c19c837d174e 0x126073804900ae))) (q (q (w 0x202426e845d0975 0x39c5ec87d50006 0x137422e82f080af 0xc143ea80031012) (w 0x59a02bc0e700ae 0xec0f18065826a 0x25cc0da821506fa 0xc143ea83390516)) (q (w 0x2054070805708aa 0xf4c0cf80490f66 0x15c56287a080af 0x15e02487b3102a) (w 0x135426d822d0475 0x14cc1f8889c81e3 0x3c207bc69711b2 0x117455e8b9f15aa)))) (q (q (q (w 0x287407b880909b6 0x3c60b084d50fe6 0x2a5c3ae86cd15a1 0xcf419d86970e22) (w 0x24c52380b881ef 0x3dc5188b9b0522 0x1fcc34b823b0b16 0xce419e816109aa)) (q (w 0xa440a940b99012 0x14cc2b48411006e 0xce43ea82ad0172 0x584078833b067a) (w 0xf4454c403789aa 0x8540ee84150b16 0xdac193809d126e 0x148447140b9855a))) (q (q (w 0x3c62728689164a 0x3c414584890171 0x139419983390faa 0x1ecc3d08037088a) (w 0xfcc09340b98fe6 0x55429183e30afe 0x111405c850506fa 0x1fcc3d9803709ca)) (q (w 0x257205cc7a10912 0xdc05c88090a46 0x1ecc40a80e70f42 0x15c3f9819f0092) (w 0xdf446d8064806f 0xc143ea833903c6 0x6d410d821508aa 0x2022032c0e10516))))) (q (q (q (q (w 0x1f540018a85029e 0x19427483e317b2 0x1ecc02b87f3006e 0x39c40a819f0092) (w 0x22c453d814e806f 0xfd41ed404989b6 0x261c2b087d480af 0x14c19783770506)) (q (w 0x543d085e90fe6 0x1f0c2f587b30bba 0x1f5415a891080cb 0x19405cc3330672) (w 0x1e842f585dd0f66 0x261a032c7c3002a 0xc2c0ff86f9009a 0x104c19783770506))) (q (q (w 0x5419784a8809b 0xfc0a887f281e3 0xde41bb8155009a 0x3c43d9830b027e) (w 0x19427787d508d6 0x1f0c00a87a1065e 0x1362358276807f 0x13413586cd046d)) (q (w 0xc2c01f80b90b16 0x1f5407887b3027e 0x543d0806509de 0xdc40a87c3065e) (w 0x1c5201bc0e708d6 0x23645ab803f8732 0x1a9c01c822b01ae 0x1224151858b166a)))) (q (q (q (w 0x60453b812a809b 0xfa032c52309b2 0x57c21d8b570406 0x13451c803900ca) (w 0x162c1e980d70912 0x2bcc3ea40398546 0x454006403f8546 0x2024271821c809b)) (q (w 0xc4c02987730006 0x1ffa05cc0d30faa 0x9c17d80031126 0xccc17380b50212) (w 0x34c3ea82a30626 0x16f406b80b90fe6 0x2edc3ea40b982f2 0x2d8a06bc3330692))) (q (q (w 0x39e15a81fb098a 0x3c616782dd06e9 0x3de14f82dd0721 0x4d62e784410799) (w 0x54615780150f85 0x85c1308a4d15ed 0xf405b80bb017e 0x2ee2f783f8816f)) (q (w 0x54e3478a05173d 0xb6c1ab841f01e1 0x6360bd857e82cf 0xd720c8c6ed068d) (w 0xd5417b40cf819e 0xa1c17782f8833f 0xc84143813c838b 0x2ea42258166827b)))))) (q (q (q (q (q (w 0x27320f8c2cf0cca 0x44c03742038d3a 0x77c41b421793ae 0xdd41448556843b) (w 0xfea116c8af06d2 0x19c16742678226 0xd94198426b8c62 0x1d4a136c2dd06d2)) (q (w 0x5e41c6839306b2 0xa3e1e6819684ef 0x15a148c32d070d 0x7c202bc52309ce) (w 0xcb41e341f186c6 0x17e40f842e38302 0x8944db41f18536 0xbc6250805685cf))) (q (q (w 0x4ba17cc2b507a9 0x71417b80b503ba 0x4be14382b505de 0x2c0209cc3650271) (w 0x2ea40b341c58612 0xce616e85f70802 0xcee45783610789 0xd1e140835f00dd)) (q (w 0xbc21aec8af07bd 0xbc6291817b04fa 0xd7e0dc85eb15dd 0x5041e689290815) (w 0x9f42c08819044a 0x22b42ec436d85b6 0x13841e6821503ba 0xb416d82cf06da)))) (q (q (q (w 0x17ac3f9802b0736 0x4c42c3402b836a 0x9f401584eb088a 0x39419d806e8057) (w 0x161c2c0844b06ca 0xac3ff852309ce 0x205413e87e50516 0xda2015c7b302f6)) (q (w 0xf9c4b240e586aa 0x3084341852b111a 0x121c240857d072a 0x7742728445149e) (w 0x130c5e982150fe6 0x9f411088090d36 0x1e8400087ff0a46 0x6d42f587e50516))) (q (q (w 0xae3d9802b102a 0x4e2098c4eb082d 0xc0c072406d80da 0x4e6290843281cb) (w 0xd721aac5f70ba1 0x1484243436d8c62 0x1394527840b1842 0x67e0fd819e86e3)) (q (w 0xe1a0fdc1ff13e1 0xa244578441068e 0x1b40ec4347844a 0x67a1b9c445059e) (w 0x614532419f850e 0x9f411284e1068e 0xd1e13e8372830b 0xdce3e1842f041d))))) (q (q (q (q (w 0x1a3c23c43758faa 0xdec2fc85cf0b12 0xe6c1e680a105b6 0xdde40483d30bd2) (w 0xc441bb83290fe5 0xf340fd432986ea 0x7ee1e98b7906f6 0x66c03683d11105)) (q (w 0x9f40fd87f300a6 0xc2c40487c3037e 0x28d40b885d483f7 0xe6c1e680a103fe) (w 0x32050c30b07a6 0x58c409810d095a 0x2843f984eb00a6 0x7ec156819f02e6))) (q (q (w 0x202419482870616 0x61440a87e50056 0x1ffc00087a10ffe 0x43617880a18fca) (w 0xdc40b782fd03b1 0x1e820b1c4450942 0x2ea4003410d821a 0xb544168229045e)) (q (w 0x9f4404837b174e 0x543e185230442 0x1f94050810d02a2 0x1fca003c02b102a) (w 0x148c13e800702c6 0xa42003c0a10056 0x22bc31a402b915e 0x43619680068143)))) (q (q (q (w 0xcb41c7826b08b1 0x1c0c387b306c6 0x19642c141638f42 0x1134198826d06ca) (w 0x61c19083090722 0x20540b187a10faa 0xda20b1c00706c6 0x3f20b7c32d04d6)) (q (w 0x20ec2d4809716aa 0x77c0f3867708ae 0x52407184970926 0x130c53781b5017e) (w 0x2a8a071c5eb0d36 0x1fcc02e8623072a 0x1bc1a7888d0816 0xcec07882fd06f6))) (q (q (w 0x6d41b188af06ba 0xc84143814106ca 0x202422680e30faa 0x58c3d9852b044a) (w 0x1f5202ec007102a 0x3f63d9836302de 0x113418184430705 0xda416582a10816)) (q (w 0x17407e83210246 0x1760038363102a 0x1c14d83631395 0x1f92003c05d021a) (w 0x24c03c405d8012 0xaac57b8a01135a 0xfdc1be815b1152 0x1e60f1828b0d3a))))))) (q (q (q (q (w 0x1c0c50089210081 0x14ac13987110e02 0x1e419983370756 0xb6c0f188af0f4e) (w 0x2a14537821b042a 0x17ac135828b036a 0x1ffc00387d5098e 0x1063f287b3102a)) (q (w 0x8540ee82ef05ed 0x1a4182828b036a 0x205400485eb055a 0x1043f28287000e) (w 0xb6c34940418f66 0x13a03cc5890b16 0x1f0c19781b90bd6 0x7da027c46b102a))) (q (q (w 0x16a2049c68d08ba 0x8cc03c8c0515ba 0x1e645782db08d6 0x1e434683550125) (w 0xb6c0ee826b055e 0xa2c0da8a85042a 0x2f6440a85eb0faa 0x1f9402087a1009e)) (q (w 0x2dc07740418f66 0x27ea027c5eb007a 0x66404e81d708ba 0xa1c050832705fe) (w 0xc6419987f303ba 0x22bc559825b042a 0x6d42f582d105aa 0x38403488150516)))) (q (w 0x543e1800702a2 0xfaa020c0410fca 0x1eca03cc03d13de 0x296416a40418082) (w 0x938f22 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,69825498636343),(2,220454363217924),(3,15301853280),(4,116560312934465),(5,1058471818594418790),(8,2109620691987591973784272165289988),(10,4362510361),(11,8449509606301105332326),(12,1416257950665934526023531455061164491360509976),(13,16040419495),(14,257522661737780766182893494296),(16,31435797930625203016474660),(17,60754721230747407688933429),(18,58830852235300),(19,106114214731872),(21,1153056759436812414),(22,121502880800864),(23,1031424931324518553),(25,463917494554664985),(27,15301861441),(28,1348160257995095628138983292455466418664319795800224108239861336711186),(31,869287643660591155),(32,125357211844734),(34,463906499438387236),(36,7933059328925179363425),(38,10872905860),(39,2048741269480658474229523193995280),(40,70125113921492577663877265),(42,527426234952074045781106040964),(43,8412674674294086901856),(44,1044961022799683789),(46,116561118920801),(50,8412683688642851905632),(51,60480052191273),(52,14228652184),(54,9445638276685834993760),(57,9445795941158921568352),(58,17614380564842122723481809076164526100),(59,125908377215072),(60,40877614981350711733550390980802510873),(61,30240126869524),(62,29319144566479895058849804),(63,552186244405247747142592675936),(64,1062977070777671843),(65,7859204788742070648872),(66,14228324417),(67,8781713156155114659981),(68,71335183677961896250147016),(69,567041827809198087583638265958),(70,117659959025761),(71,15906611296),(73,99517145055364),(74,55531914469381),(75,216061350551642),(76,59848580335907143879557144),(77,382836206641291283),(78,117658147291287),(79,13422501913),(80,104465752735870),(86,125906229543045),(89,14499519157499955658756),(92,58336906485023340262498340),(93,3726638666390681493524),(94,1031441426146467993),(96,1787975785337233458),(97,391848905400533023),(98,61026586763311),(99,688330328327437770552456183826),(100,1108009767845666999),(103,999899733328912537),(105,106115154387097),(107,869299737281863705),(108,609131789255712101706524459154),(109,64383085276263205536276632),(110,7969961819876625735833),(111,7969817694243189366880),(113,3726665689086749384729),(114,1153043562679885950),(115,7010591510958125162648),(117,8560320691627378516121),(120,9224480028478732746854),(121,900820541056557159),(122,64684541936379023288680550),(123,7121298997546895679614),(124,116556755902524),(125,75566940379783134308384871),(127,74357276821027541151572115),(128,8117526769666704064608),(129,869295344537821337),(131,9445795942808189149329),(133,65289373785574159936569476),(135,116556755902517),(140,1126006021392851088),(141,125907840344228),(142,120409476579487),(143,1794195),(144,106115154485344),(150,396364599655669791),(151,455617247462315248014429184073),(152,9445723868168969199712),(153,4685909894469521956895),(154,42540367076656659825509152104693678176),(155,9445795942806511034464),(156,128657693253728),(157,1153050712592744550),(158,1153027619761332350),(159,100616656592982),(160,122610244370528),(161,1125997774183284880),(163,980486899010330981967573336158),(166,1053954471447281760),(167,65894390228326215200850017),(168,12013019161),(169,1044961021121700019),(171,1062960025931423840),(174,1031434827734229094),(178,8412683682045311631456),(179,918840436520370278),(180,3542063117819367899152),(181,120410818682976),(185,95668317397088),(186,106113677910112),(187,574459795531526292528778248295),(189,10805780576),(191,10805715040),(192,12953329760),(193,7674714813513627435144),(194,118207768674400),(195,106113677860960),(196,12953518176),(198,8191345279406278123616),(199,572022031244861531),(200,106115154255968),(201,130306959982688),(203,609136625364764877852272533606),(205,905332388095271008),(206,12147146792),(208,396351403905458184),(211,468396903651024913),(212,3837170494450901999641),(213,486445941138989091),(215,8744810659159710802121),(217,135255098613907),(219,247727119315181573),(221,31435797948646747881676805),(224,77380034168492422027870305),(226,7121298996998213673056),(234,125356406538405),(237,137451906982042),(246,160630891546948053393114602613965475487760),(247,1058473469204021350),(248,869287645271605344),(249,116561655931021),(250,1017909734395904163),(252,92919941062758),(254,96218610196582),(256,35738289102901),(257,391843407506751513),(258,118211795427421),(259,860279899013005438),(260,69218825407669225529745510),(261,819750800901554279),(263,55529364185141),(264,3726679200437400870932),(265,125908242833554),(267,1126006021661507728),(268,58337717916543016272863236),(270,262470491963594767161008209924),(273,9445638295379546153056),(274,122609975935072),(275,4990047234985534171455083749498965),(277,14430150752),(278,9445804926914612150369),(280,1153052361860161638),(281,1108014715043725414),(283,495452590436966473),(284,140750441873561),(285,532378599608658535335627849753),(286,16846201033),(287,3247009793179455217672),(289,117112082473056),(290,3837377660034230853640),(291,74357572027485560155422822),(295,990902431893364832),(298,490932495651774489),(299,15705284704),(300,70125888882923499357519968),(301,328789163828871193),(302,56631627325489),(303,1153052361860161737),(304,1744467986620241946654752729407504),(305,954868686333870134),(306,30528955996465789567008793),(307,1153027620230881376),(308,69827176546398),(311,12214247475),(312,468427142167175209),(314,131403519107230),(315,1153027619828211838),(316,973051399502263973480839192594),(317,16040419490),(318,17248010336),(323,16577388670),(324,16577650814),(327,4990047234988744256248665376858214),(329,2576158202832879230026447457878040),(331,17282012711235513112838129719435214852),(334,11879653534),(341,1765464384605634593),(347,9224403479381037998243),(353,29318849441100411229683730),(357,16846119038),(359,16040050790),(365,16576921702),(366,17248559230),(367,954846689859543064),(368,436899197540261968),(369,106114214510688),(371,65289927250955012343316576),(372,42539758527608709396449622265197830152),(373,9445804952206466400352),(374,4353827965996116385811),(375,12819292286),(377,118209446617235),(378,4685941425712683933737),(380,824251650810036326),(381,3726679198787327926308),(385,16040452222),(391,9224403476630446973030),(397,12913288357932669026327),(400,106115691372670),(401,12752076954),(406,12953575550),(412,8781555508725532311654),(413,140753998569598),(417,2361466997901248151568),(418,131403384602726),(419,7416352310089361440864),(421,106114617524378),(422,1071967225186164832),(425,122610245099646),(427,106115691053182),(428,106115691176062),(429,9445804950009323208909),(431,3726625148993857298473),(432,12819226750),(433,141300197212256),(434,122606217838688),(435,990910129817288800),(438,140749770309743),(439,106115019571254),(441,98962825027639),(451,9445859000900962992254),(462,3800484196078483677237),(466,25390246441303525124358148),(467,8449581673792694001800),(468,9445859000902036996222),(469,9224480053219892379774),(471,106115020169312),(474,1076488965479981159),(475,1004422578033385569),(478,1004422574275289185),(479,122608499933345),(483,869299193029853280),(485,118210990497894),(487,13423403111),(488,14362927207),(491,4990024949650259334720143267717217),(492,815208161765417001),(493,118761551593568),(497,14698610901),(500,436900846807425041),(501,328785315336847385),(502,1062975420436652185),(503,100066833317991),(510,3247009800328159985684),(511,2324564498155655331856),(512,9445804932963335544934),(513,1126020867820101810),(514,3800358072196287201305),(515,9445859000902036758654),(518,12953043046),(521,16577388646),(522,7010587004609114587238),(524,35737685008404),(525,990910679572824196),(526,8449568162992671047782),(527,16845996158),(528,9113560859510785753184),(530,1071984269495500896),(532,554002134774620196),(533,810740298883137544),(534,7121298996997542584416),(535,12080128061),(536,65289890294415920385376392),(542,130307429556265),(546,14027399264),(547,21103887893607287786381126137806979076),(548,954873082366599253),(549,14026940512),(550,121507309985888),(553,116560581615681),(557,12215287927),(562,9076770979995400216723),(563,6715078769120454713380),(564,14765260947),(566,3837377677628765667349),(570,396363501956341780),(573,8449599694788474773668),(584,38387232132428803246161937),(589,122610110759111),(592,9445723874768790487136),(599,999917328065290387),(602,2576158204948905229210320479182870),(614,8052418699641302172941567645597700),(617,3837359656632313913361),(623,119311441666144),(624,119311441272928),(626,119311307448416),(627,119311307055200),(629,119310501748832),(630,977398781112287329),(631,571992890830938165),(641,9076793500193768792262),(643,125907236061286),(647,999920078253867162),(657,14832803936),(658,138004078960837),(660,995415378645057633),(670,14832738400),(676,122610244640864),(701,1126035161941164164),(702,9445732885817342951520),(704,9445732885817342558304),(705,9445732885816805687392),(714,15369789542),(717,1126035162142490787),(719,129203757678755),(721,3800358068347996520473),(733,8449568162992670687328),(734,869299193029853337),(735,1031448572972048517),(743,9076870068534930620518),(744,9076870068534930358374),(745,1071984267951915110),(755,463922444504809545),(760,15638241382),(762,128108473950310),(763,15638012006),(764,15637749862),(770,1049464070926041191),(772,382836208453320729),(783,124806248095906),(798,16040943718),(802,16040452198),(822,5354813653491273922465216791248900),(823,207990550842772254959538970628),(832,572010482681241625),(842,8560081976655387877385),(851,31132127499067310207008772),(856,16577650790),(886,17248559200),(888,213857293451268),(890,216056316706820),(891,218255339962372),(893,217706389553168),(894,220459195646028),(895,1416263397510015110796392331549878651709440004),(896,224853215133712),(900,3350793),(905,215507366297616),(908,120960709206169),(911,12953493657),(927,1062975421309165769),(930,905329640255856742),(931,8153857244079631663124),(935,123314529237294834260738094),(937,12953460894),(938,130307900031154),(939,217710416576588),(940,468400752277266437),(948,1062975417483559014),(949,4686026990258857091092),(959,1466500),(961,9224425985282399314074),(964,34088551882774),(965,74357387496987284068671666),(968,12148088995),(975,116558433886297),(983,815191667480248345),(984,468429892825489444),(988,15772139683),(996,486445941139210293),(1001,240188780772721978633261137944),(1003,905319193217540233),(1004,8117526769117149986913),(1014,35737819324452),(1015,1031441426146468003),(1032,3800452665933491224649),(1039,8560320698775345209508),(1040,138004079018197),(1046,99517145063570),(1050,70126146975193350909665413),(1051,3911115109376611991556),(1052,32989040254996),(1053,486445941139456041),(1058,8560118005452541993105),(1060,463904850171019305),(1062,100067035111527),(1063,55529364168754),(1064,32988906012713),(1066,140750441750681),(1067,109962437927015),(1069,117661167190105),(1071,100065961246871),(1072,9076870066881837711462),(1075,118761551708229),(1076,3911115109377417396240),(1078,106114550341728),(1082,633883637611017158579790807192),(1083,124809067012292),(1085,106114751733918),(1091,12953575568),(1092,30240126828564),(1093,360328107062009881),(1094,56631627382820),(1096,16577446042),(1098,7969961829224621981798),(1099,137451906982058),(1100,12148088985),(1104,1107991623554752662),(1109,1053968221517553861),(1111,2056318),(1113,801725400429879351),(1115,270245117116358661),(1116,869299194036560032),(1120,454892702778204165),(1122,8191322758109136601190),(1124,70124745022643749386526856),(1125,12953493673),(1126,11678261401),(1127,69825297104947),(1130,1031423831812808851),(1132,572022030372397118),(1134,65289927187899670831825049),(1136,59380540940324),(1139,8707921674611717644457),(1140,129208187396292),(1141,15704875175),(1144,8560320698775009304709),(1145,468396903785332753),(1149,382838957232390169),(1150,3800484182882397790244),(1153,69217792367483099657945190),(1154,1031442525658071142),(1159,328785314464317460),(1162,382835108740366361),(1164,454910295300022297),(1165,1062975419631042662),(1167,3136275277845490769940),(1169,797228950245154852),(1175,69218936178212807294337126),(1178,129757741351014),(1180,125909249663177),(1181,7121267469050499432550),(1183,544758000333562733661837115400),(1187,391847256133091353),(1190,3394597273062567346196),(1192,16624427273292065200537604),(1193,1108014716520022118),(1194,129207046316134),(1199,30240126844950),(1200,8781695138458540515430),(1201,1482916),(1203,9076829517442761146470),(1205,633895425929192633554361434208),(1212,9076870068531105128550),(1213,4353827965997123420182),(1214,14698422455),(1215,129208187396260),(1216,129207985578148),(1217,32989040255012),(1218,32989040255017),(1222,9445602259984987791520),(1224,38387896309796549945917471),(1226,999917329072070758),(1227,864791196161343640),(1231,34088551882790),(1234,463904850171043881),(1236,819752450236145826),(1237,35892401450574632006053279001638936614),(1239,414377898519330841),(1240,9224389968582357172326),(1241,468407899102953480),(1244,218262923395076),(1245,118780872923781789647544352),(1248,3984965149811403989012),(1251,382838957232504857),(1252,486444290798067748),(1253,1153027620231053408),(1260,1108014716319056050),(1261,109961364119641),(1262,35737685082153),(1270,99517815996548),(1273,3579064689608527872017),(1274,38387305919409498479771664),(1280,1837526928593756245),(1283,486445391383273513),(1285,46733271146515),(1286,125909316288644),(1287,100067035119783),(1288,436899197540278292),(1289,108312969625746),(1296,100615448084504),(1297,864790645533081752),(1298,12953510069),(1300,1031445275444158597),(1302,1062975420436652134),(1307,1044961022464073892),(1308,1765480877145907216),(1310,1153027620230922289),(1315,3837377657284981891077),(1320,468404601037856803),(1329,3726688208735562776580),(1332,1153027618216861745),(1335,58830852235305),(1343,106115154387040),(1350,12282388612),(1353,55617339782617703767531593),(1359,16778772627),(1361,8707854107422362206348),(1365,436884902009823263),(1369,436884902143983641),(1373,12013813892),(1379,4686026979260921790480),(1380,572010484829167638),(1382,4353854988144777797702),(1388,7969898771131109802080),(1392,1031445275444158665),(1393,3984965149812410720297),(1395,148568824678609120487421378564),(1397,8449577176790941769861),(1401,106115154387046),(1403,16624242828372074685399044),(1411,12953436321),(1417,30829600855720030204313616),(1424,454892702174224403),(1426,2056396),(1427,38387453524891685003911241),(1443,15705284821),(1452,14765154444),(1461,1112518865903722660),(1469,32040113307019470459617296),(1474,463901001746030614),(1477,15906676954),(1487,12148170884),(1489,15369412771),(1491,1507509),(1494,1031445275242553477),(1498,31435650374687562276347921),(1506,106115020243113),(1513,454903697760395289),(1514,118210453495961),(1516,12282405017),(1520,55616823431440966698057874),(1528,117112149655684),(1538,15705284692),(1543,12885401653),(1548,819750800968704165),(1553,125908511531209),(1557,1031443076219551877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480832 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2de1d181c31119 0xc9c19583610c3d 0x3be45781150d26 0xe741b982f90fa9) (w 0x226400487c308d6 0x10440a80070fca 0x22cc08a882c81fb 0x2fc4077410d85aa)) (q (w 0xb5416d81cb105a 0xde41be825d0f22 0x1f0c0b08151021a 0x543e1819d002a) (w 0x1f9407e87a1010a 0x1041068007102a 0x3be46481768083 0x1eca07ec1eb0329))) (q (q (w 0x2384162825108ce 0xe1a086c26f037e 0xcb419d838f077e 0x9d2091c2dd115e) (w 0xe1c1c6838b028a 0x516457832d080e 0x8b410b824104f5 0x1a14448817d064a)) (q (w 0xcb44578123071e 0x44c0ed412385ba 0x48c14d8753021a 0xa6c091410d915e) (w 0x205408687c28293 0xd5a086c041000e 0xa6c4c6838b02fa 0x10416e87b3061a)))) (q (q (q (w 0xa0c091415b821a 0x79c0da85dd042a 0x56c16e813d0faa 0x1040038815021a) (w 0x43642a87b2800f 0x1fca09ec68b1275 0x3c41ac87530672 0x101a0adc2cf05b6)) (q (w 0xb741678163915e 0x1e00382db0082 0x1064cf866f0f11 0x257a021c0630085) (w 0x18e4a880ed0d2a 0x720b1c68502c5 0x760dc85eb11fa 0x1eca0b7c2dd04ed))) (q (q (w 0x14240934171861a 0x44c3a941778a3e 0x272a0bec38f064e 0x67e1a4819d8506) (w 0x1bfc37b8147031d 0x20542c6858f14c6 0xdc3f24147800e 0x3f441b41b9800e)) (q (w 0x2a4237824b0526 0x189c1518889041e 0x2dc2c588e10c4a 0x1c34b84c7111a) (w 0x1eca05bc815037e 0x205400381bf0172 0x436376810c8173 0x2da05cc0b90371))))) (q (q (q (q (w 0xa8c40a81bf122a 0x1437b8038816f 0x29407e83a50dea 0x1e8440487ff09aa) (w 0x7c427824b016e 0x2384444888d0c4e 0xdc0df82a30006 0x1c40a85dd0b16)) (q (w 0x7e0578074800b 0x238431386250f42 0xe62ee81bf098e 0xd240738b071171) (w 0x1f543d98075860e 0x1605c81b9000a 0x22341cf8219078d 0x1ffc29184a10fe6))) (q (q (w 0x6040df82a3122a 0x29fc3ea40b78dda 0x1f943d980b701cf 0xdc40a80050f42) (w 0x362002c0b9000e 0xf2c26d814f023e 0x51a05bc45d0d62 0x10a42d387c90732)) (q (w 0x17a400381bf0d2e 0x134c56340d9902a 0x13340ca83c903d2 0x1d5c41b8a630e92) (w 0xa8c0df8007012e 0xb8207ec8150c4e 0x18c433e8661086a 0x3f435d818f028e)))) (q (q (q (w 0x36431186270496 0x2dc3f985e9004a 0x222446087ff014a 0x13543408919109e) (w 0x1e84404829b0bf2 0xa8c00181b90f66 0x20540df869705b2 0x2bcc3d94025800e)) (q (w 0x2e401281b90faa 0x246440a4025800a 0x251c0328808814b 0x1ffc08083c70666) (w 0x1f9401f8181014a 0x20540168007006e 0x1e843f287b301ce 0xdc05c8005004a))) (q (q (w 0x7740814005800e 0xe241418753042a 0x9618481790692 0x38400e81b90faa) (w 0x7640a81bf0bd6 0x85452381e10749 0x17ac0df802104ba 0xb65908a070c4e)) (q (w 0x27d457381a1119d 0x25414281e110a2 0x96c1f5803d04aa 0x1e8426a81a7005a) (w 0x17ac2c58a6f0072 0x1c4468a070c4e 0x7600e8815037e 0x138c1d0821d1355)))))) (q (q (q (q (q (w 0x443f9829308e2 0xbec0dd80a908da 0x20542f58037098e 0xc40480e10d2e) (w 0x5dc4ca4011800e 0x219c571402d829e 0x443ff84dd08ba 0x1f54001880914de)) (q (w 0x17ac012826f0592 0x6e40bc8815037e 0x1d3c1344039800e 0xd043e98ac70e02) (w 0xec01a89f50082 0xe43138251048a 0x78c01687f309a2 0x443ff84dd1356))) (q (q (w 0x214416480031012 0x6fc012826f0faa 0x1c34b8a6f006e 0x38400e88150bd6) (w 0x111a008c1b902f2 0x1a5c15181a9036e 0x2bc108801e805b 0xa945238296803f)) (q (w 0xb2431382510cf2 0x17ac0108b211382 0x10a40a34035837e 0x20542f586971076) (w 0x3d41234039800e 0x49c191868702da 0x8ec602809d03b6 0x774074841512a6)))) (q (q (q (w 0xad42098215048a 0x1fcc2fb87ff0692 0x17ac537801f006a 0xee3d084d5037e) (w 0x1bd43d889910e25 0x9440d584290072 0x2ac160803b050a 0xb43ea8021006a)) (q (w 0x135400f8b21034e 0x440dc801d0f42 0x17ac003869714de 0x25a00fc815037e) (w 0xd0c38981ab11b2 0x1e414281591626 0xd2400f825b07d6 0xb43ea8413056a))) (q (q (w 0x1e8426a8b21034e 0x20542f58037037e 0x6e400e80070d2e 0x16c00640118022) (w 0x7742c488870346 0x99c18f8115063a 0x4ac09382150b52 0xe6c1af89c904a2)) (q (w 0x83422685eb037e 0x15c3ff401d8dda 0x113412787f3003a 0x5ec10681d5102a) (w 0xdc00280110fca 0x99c093401d800e 0x24541378349003f 0x8637687a10302))))) (q (q (q (q (w 0x2f4c14188750311 0x843ff84a10fe6 0x8340df844d0dda 0x1f9400e87a10302) (w 0x205401b80050022 0x184a002c7c3000e 0x57c03e40118c66 0x2d45648a20803b)) (q (w 0x1438f81b8805b 0x44404d40358f42 0xe637e88370e52 0xcc01dc171174d) (w 0x15e51287d48083 0xd400281b90082 0x6d40b882d68083 0xef4462405b834a))) (q (q (w 0x1e0c42f8113022e 0xb540cb86870d1a 0x17dc1e58955055e 0xec10682650fe6) (w 0xb6400188090d62 0x15c00380e1102a 0x6e40208005006a 0x140dc881500b6)) (q (w 0x1fcc202817080cb 0x120c15784db05a2 0x202422e888d072a 0x1f600388150006) (w 0x2d1c01e8261127d 0xabc05b82330fe6 0x1a0401d85eb034e 0x117402d807d0d62)))) (q (q (q (w 0x28943ea80031012 0x13540dc80650ffe 0x2054002803501c2 0xebc3f2405b800e) (w 0x16c0028007006e 0x14ac071836e80cb 0x5942fb82591012 0x1f942268005088a)) (q (w 0x1943d98007006e 0x10401a881500b6 0x163c13c875e8083 0x29c2368627087e) (w 0x2ec4e483e50b52 0x1043f9803d0736 0x6d401a84cf034e 0x16c03287b30bd6))) (q (q (w 0x10f43314041902a 0x120203ec0670c62 0x1f54180835101b6 0x5d4436875300fa) (w 0x1bb422284e50942 0x1943d98815089a 0x1043ff803501c2 0x16c00380370fca)) (q (w 0x8dc404407d800a 0xa0c32f83670c62 0x22345e98623072a 0x1f43f9860511c2) (w 0xd422686ed0b16 0x205403287b3036a 0xdc3f280410ffe 0x5a203ec05b000e))))))) (q (q (q (q (q (q (w 0x5541748809025a 0xf40da8037009e 0x1c5e9828d050a 0x1fcc1b788150bd6) (w 0x1ffc03e8101013e 0x19422687b30082 0x1f9400286ed006a 0x1c40a805b006e)) (q (w 0x1e199801e800b 0x7e28183d70949 0xb2201ac04d0285 0x207a01bc2a70152) (w 0x100460c83cd06a6 0x173c1d4806b053e 0xb740b3841f0ba2 0x17c402c82db059e))) (q (q (w 0xb52020c0050b2a 0x734049404f82a2 0x142ca85f511e2 0x17c402c8b2480b7) (w 0xc40482af1362 0x2e7a032c0050b2a 0x132035c005175a 0x49c03582d503a2)) (q (w 0x1f5403285230302 0x232c02080051746 0x142f8897e809b 0x13602687c280cb) (w 0x16e070805b132d 0x1a4c1e684610839 0x16420f85cf1362 0xb6c2ca85f1059e)))) (q (q (q (w 0x13402d406b800a 0x7f4481404d8f86 0x42446e887b019a 0x1374189817901ba) (w 0x7e44b3405b800a 0x16c3418bf1079a 0x16542fa88f10486 0x10203ec005017a)) (q (w 0x27b4169404183e2 0x23c418881cd11aa 0x24e00285950bea 0x7bc31e89a90849) (w 0x7440e4841b0272 0x24c2ca85f1103e 0x140b585bb09ce 0xf34575800c8127))) (q (q (w 0x173c34882b30562 0x17c4167806b01d6 0x1ae00282db0b2a 0x120c1f18b9f0f15) (w 0x117426e86b11856 0x24c03580031012 0x1f0c3d080050faa 0x52c1de404d809a)) (q (w 0x24e300800480d7 0x1204ac3ad0009 0x17fc0024097839a 0x2962cb80048137) (w 0x12053c5990009 0x16cc00240a98b72 0x2e62d88004816f 0x1205dc3b90009))))) (q (q (q (q (w 0xecc00240d98b5e 0x3761d8800481b7 0x12071c5fd0009 0x74400240e78392) (w 0x3ae0e7800481d3 0x1207ac1c70009 0x18ac00240fd8b6a 0x40e47880048203)) (q (w 0x12088c9390009 0x2e2c002412d96d6 0x50e47380048273 0x120a3c8ab0009) (w 0xfb4002414b9856 0x2060408004829f 0x120aaca290009 0x2240024159847a))) (q (q (w 0x57e4ec80048113 0x120b2c25f0009 0xe9c00241698a4a 0x5c6410800482db) (w 0x120bac9350009 0x2414002418f8be2 0x6865708004832b 0x120d1c92f0009)) (q (w 0x165400241ab9236 0x6e63b48004836b 0x120ddc8610009 0x1cfc00241bf946e) (w 0x2b605680048387 0x120e3c8e90009 0x16fc00241c9906a 0x73610480048397)))) (q (q (q (w 0x12005c00b0009 0x11ec00241cf91aa 0x4ee09d800483a3 0x120eac81f0009) (w 0x22c00241d786b6 0x76651680048117 0x120f1c7ef0009 0x84c00241e98a0e)) (q (w 0xbe017800483d7 0x120f8c59b0009 0x6bc002415d82ba 0x7de1188004835f) (w 0x12039c0730009 0x2f400241fb9846 0x7fe5d18004817b 0x12104c9810009))) (q (q (w 0xadc0024017802e 0x1de03b8004841f 0x1202cc0590009 0xc3c002411b8236) (w 0x54e0a980048423 0x3f2002ca0d0009 0x752109c0bb01d2 0x104c0da80e70192)) (q (w 0x2c94108421d831e 0x16410e821317e2 0x1343e181b5031e 0x84636281f0809b) (w 0x202435881690af5 0x2ec22f81b50006 0x45c0bb850e82d3 0x30140b4818108be)))))) (q (q (q (q (q (w 0x75403287d508d6 0x1960c781b501fa 0x284c0e38c050fb1 0x2c944d881f1057a) (w 0x202422e86b10092 0x6d402c846b0006 0x47c2054049831e 0x40c07a81ef001a)) (q (w 0x1dc0c48317043e 0x1643ea82bf0092 0x134032818f036a 0x7540b480fc8093) (w 0x74a032c18f036a 0xafc59281f100b6 0x137422e814b0d62 0x16403280031012))) (q (q (w 0xe02681b5031e 0x6d40c7816b03a9 0x68406c828e80b7 0x148c1ed87190d06) (w 0x139c0da807d0486 0x1243ea800300b6 0x12600a87e48007 0x16e02680030f42)) (q (w 0x1f543f2832f09dd 0x56a001c04d0006 0x543f281390596 0x1961e981d90f42) (w 0x173c09c83530799 0x7dc20f81c10752 0x6d416e82cf031e 0x1f9402d806505b6)))) (q (q (q (w 0x1043d0804d002a 0x1e8402680150fca 0x3fc006404180b6 0x19605d87d880b7) (w 0x354257806b0145 0x16e15c845d00b6 0x324005c00b0815 0x2bcc035c18f00b2)) (q (w 0xafc0208413036a 0x13400a87e5009a 0x7dc20f40158f42 0xc8416e82cf01e2) (w 0x2f400b40418826 0x1640054017802a 0x1aa005c1b5031e 0x104c02682bf002e))) (q (q (w 0x26c2001c1b50006 0x52c00640179576 0x16622f81b30422 0x40c4bc80170799) (w 0x6d42e78015017a 0x13a424d83aa802f 0x117c1088059040e 0x173c2e880170016)) (q (w 0x540da82cf031e 0x13415f88af05b6 0x7f40dd40038006 0x10c402a810a8017) (w 0x6aa00ac1550902 0x6d42fb83cb032e 0x7cc09440178d62 0x1ecc057807a809b))))) (q (q (q (q (w 0x1563ff87a10faa 0x1dfc0f481cb0099 0x6d43628403022e 0x2bc16481a50006) (w 0x1543ff87a1007e 0x7a201fc0030f86 0x26bc23b81a5072a 0x1f0c3ff87a1015e)) (q (w 0xc3cf803f0a22 0x1f5c0b6806e807f 0x65444a827f01a2 0x138c2fb89610796) (w 0xa4006404d836a 0x7cc36281f101fa 0x5e408f8117024a 0x1ac40c78003036a))) (q (q (w 0xfc0468463009a 0x22240d281b88053 0x1f543e180af00aa 0xfe00187ff0f42) (w 0x221c4cf81dd1089 0x13618985bd0666 0x7cc05c40598bf2 0x26ca035c003036a)) (q (w 0x1bc57b81830062 0x19841e08645176a 0x4cc0df8753032e 0x144429484230226) (w 0x6d4035812b024a 0x1ecc0bc87d50006 0x1fcc2f7818f0fe6 0x222401b80b1002e)))) (q (q (q (w 0x1643d981b110a2 0x1f0c26382a302f2 0xa400187ff0faa 0x2a200bc03f0d62) (w 0x4e400b4031872a 0x2d6200bc08d0052 0x68c0f983bb084e 0x2e404b80e91426)) (q (w 0x6d40c781750102 0x6e2014c0170006 0xabc349403f812e 0x6d409c84630d8a) (w 0x5c01480598d62 0xc02e4017811a 0x1ae00180688053 0xb34179406f802e))) (q (q (w 0x20405c80b71426 0x1f94229818f00b2 0x6d4014806f011a 0x103400bc003002e) (w 0xb6c1a2800a80b3 0x59414f81668017 0x1be16782dd0672 0x173a03dc0590051)) (q (w 0x2334082864f093e 0x11c0e484ed036a 0x7e4006815d0116 0xc18881cd039e) (w 0x2c03585f9007e 0x1ec02c801705b6 0x2840ff82068017 0x63c2e8403f941e)))))))) (q (q (q (q (q (q (q (w 0xfc16d81b5059e 0x2e005807b002e 0x35c3d0401782ae 0x11144b584df1012) (w 0x17e41e386ed011e 0x60400b87c3004e 0x43c3f240178016 0x166001803f8f86)) (q (w 0x271c3d0406b802e 0x1ffc13182a3181e 0x5c1a387c30006 0x254200bc00b00d6) (w 0x1e243688071018a 0x6b41e38333110e 0x604444876b037a 0x1f54224806b815e))) (q (q (w 0x116c3e187ff0f42 0x9c00580170006 0x9e001803f0016 0x6d4167827d0269) (w 0x75c20f407185b6 0x1c40da82cf04fa 0x17e400b802700e3 0xc5c0c440178016)) (q (w 0x1ee00b800b004f 0x93c222813b04ad 0xfc005807b0dda 0x29a4172407b8006) (w 0x1f615481df14a2 0x6d42e784210ba5 0x254c12b4081831e 0x1ac403f81dd0b02)))) (q (q (q (w 0x60440480c709c2 0x1fe376818f0f42 0x18f43688257000d 0x12241e680810c62) (w 0x1e376818100fe 0xe044438139026d 0x14440938267022e 0x1aec3ab839708e2)) (q (w 0x1c8400386730d72 0x62403e86f50dee 0x1fcc0c0818f0dda 0x6c401b82a30f66) (w 0x245444480b10f66 0xa8c2f784cb0362 0x1ffc3ea87f30f66 0xc22d800b0f86))) (q (q (w 0xc01f807b002e 0x63c0378070800f 0x63c03840178016 0x5e0038016806f) (w 0x9f4098819305d5 0x1f9400087a1059e 0x5ec01b80030ffe 0x1ffc3f280010f42)) (q (w 0xc0058007002e 0x59409d814c8003 0x63c13e8071088a 0x25c4b14007859e) (w 0x1840838088802f 0x49c092853d011e 0x1bb40c08003036a 0x63c0a982d4806f))))) (q (q (q (q (w 0xfc0f9812a807f 0x6d40ba80fd011e 0xfe0c781810006 0x3a40068115006d) (w 0xde0c7803f01ce 0x18431e844b010d 0x49409c853d04ae 0x3408a811f08d2)) (q (w 0x5ec15781ff015a 0xc01b8069031e 0x1ffa000c0010016 0x56444b400b8006) (w 0x20244b081950036 0x6c41648675044e 0x1f0c3d087b3015e 0x17dc20981b50016))) (q (q (w 0x6e00080290e8a 0xbfc0ee81b107d5 0x2bc4878037816a 0x1f0c3d087f30f66) (w 0xad41a48af30016 0xa400d80010826 0x5f40888b248017 0xad40c081b50dda)) (q (w 0x6e00580010692 0x6c43768a3d04b5 0x1eec3f4879b0f56 0x3b2014c3490302) (w 0x1ecc057803d006e 0x11243e187a10fe6 0xad41a48af30052 0x400d84130006)))) (q (q (q (w 0xc04287e50016 0x17400080410017 0x2e00580070006 0xc3ff802d1141) (w 0x418480e10826 0x2c00081910016 0x3c407b813c8037 0x6c19083090826)) (q (w 0x2e000800b02f2 0xc6c4bd401b80b2 0x2c02e80068053 0x1a2003c01b0006) (w 0x1c0008003144a 0x6000800717b2 0x74424280eb17e1 0x50a001c1e3012a))) (q (q (w 0xc5a3851f0272 0x1e052840a8007 0x79c10181fb1011 0x1f0c3ea87b30546) (w 0x2e00080030f42 0x40ed809d01f5 0x12140b886830037 0x22bc00d402d8692)) (q (w 0x2943aa81c28037 0x2540fd802d168e 0xc0058349056a 0x2e23081ea8007) (w 0x2d1c05281390385 0x25400584850a3e 0xe3ff8003005b 0xa6402888eb0655)))))) (q (q (q (q (q (w 0x29c0fa82bb042e 0x45c36284090126 0x82c475834a806f 0x3443d804b046a) (w 0x10240498037023a 0xde0008117023e 0xdc07a80eb0019 0x10c11f4037823e)) (q (w 0x280441b80390e12 0xe5407e40398a2a 0x6b40de803908ee 0x29405788891422) (w 0x46c20540398c0e 0x1e843e187d50072 0x24c10684c707a6 0x18243ea4037806e))) (q (q (w 0xdc0d287a10f86 0x1f5401987b2806f 0xc00080370f42 0x20dc007800c806f) (w 0x76c30387b9022a 0x25f41a48b250816 0x17c0cc81d28073 0x56408d8aa3112e)) (q (w 0x14441ca80390272 0x25341fe84751422 0x245433d82a5054e 0x1f0c3d980af0362) (w 0xdc4be80750f42 0x2f1201bc003098e 0x15a01cc09302a6 0x1e8401c87b30066)))) (q (q (q (w 0xe140be40338002 0xb7419688af0073 0xcc01b403f8246 0xa6c07740038006) (w 0x38c18980530b7a 0x71c0d740338002 0xde04a84e9029e 0xedc1c480cf0ea5)) (q (w 0x5e45ea834912fa 0xda020c30902de 0x10e3ff803781c6 0x5bc16e8163007d) (w 0xc0bc80328097 0x18cc4dd8a388067 0x212402586cd07fe 0x18c410a8285051a))) (q (q (w 0x17940d881e7130a 0xa8c01987b307de 0x1f0c26380e10faa 0xce00080030086) (w 0x1ecc2f281b10049 0xc3e1803301a6 0x284c05c40258002 0x46434782bb016e)) (q (w 0xfc181864f053e 0xce0258123115e 0xe001871f0049 0x5041da8281078d) (w 0x23c09c81010b06 0x11143768157069a 0x82012c1810002 0x6c426780af0e8e))))) (q (q (q (q (w 0x1ecc3d080770ffe 0x8600187c3004a 0x1d4c2c185490271 0x18c432e8665011e) (w 0x1bb407187d500ce 0xec0008181088a 0x8600180210242 0xfba012c0030049)) (q (w 0x23c32e86310446 0x93c22286ed01c6 0x9400080030042 0x102c07a859e8007) (w 0x213408a8117001a 0x86406d8325064e 0x2ac3ec877f02e2 0x86000800300ca))) (q (q (w 0x74353833f00c5 0x6f40d68253049a 0x444482c7034a 0x1ee454f8a12803b) (w 0x301410481c70d86 0x7405580210432 0x9bc04d829b0fe6 0x43ea800313b6)) (q (w 0x284a010c7c30f42 0x4e409680cd01ea 0xf8c241801f0212 0x23422e84dd0e32) (w 0xc4c00183cf0136 0x1ffc010800102f2 0x1b341f485a2803f 0x26945c281e712a2)))) (q (q (q (w 0x1ecc0d481b70c6e 0x1fcc3ea87a107de 0xc42b89db0f86 0x62010c01f0002) (w 0x2343d984d1040a 0x3841b587f30faa 0x434f800310ae 0x8400f87c30ffe)) (q (w 0x7c0698074803f 0x1c28480a28043 0x2a3402d80d5095e 0x1943ec800d01b6) (w 0x435a845d079e 0x1c0b8820e800f 0x1e00f845d0006 0x147c20582b502bd))) (q (q (w 0x117435a80070a4e 0x10dc0f64007803e 0x124444586370c66 0x6c41e18533164e) (w 0x1c3d087b31012 0xc42b89db0fe6 0x1f0c00080210d3e 0x1e3ff801f0082)) (q (w 0x26c14d80af0039 0x1fcc3ea87a104de 0x11ac00187c300aa 0x21a200ec007098e) (w 0x19d433c85150022 0x26bc14282550492 0x27cc21588fb122a 0x1ecc01e81b1123e))))))) (q (q (q (q (q (q (w 0x1e8405780751422 0xc3e187f30bc6 0x400e8007098e 0x7604d804c8023) (w 0x64479834116f5 0x18cc0d881e7134a 0x741f787b30c6e 0x131c1b587d502f2)) (q (w 0x1f0c3f985e301c2 0x104000869f0006 0x1012003c011000e 0x1f540a487b30362) (w 0xc3f980070f42 0x512008c0010f86 0x22bc09182b50072 0x4416e82870642))) (q (q (w 0x194c0194011800e 0xb7402581230472 0x752003c011000e 0x148c38c401181ea) (w 0x29fc03587d48033 0x434c87a10ffe 0x7404f82de803b 0x1ecc11580030fe6)) (q (w 0x43440480070f86 0x12d44a3401d800e 0x2fc2f183c30546 0x1f0c3d087f30faa) (w 0x122442d869914fe 0x1ecc00080070006 0x76003810d003a 0x624215819f062d)))) (q (q (q (w 0xf410685e50dda 0x1c3d080030fe6 0x67200fc01d0002 0x79c4d282150666) (w 0x8600085e50362 0xd240e289230859 0x6c42f280210faa 0x7c3e180010dda)) (q (w 0xb8c00ec007003a 0x1c013401f800e 0x8940154021803e 0xc8400d402586c6) (w 0x841438025050e 0x6e003801d003e 0x5f41b286850055 0xd8c45789cb0ea6))) (q (q (w 0x6c00e832d030e 0xa45664007800e 0xb5450984848037 0x148c23481ff0016) (w 0xec003401d855e 0xe00187f2803f 0x79c00387af0f41 0x1f5400f80030002)) (q (w 0xc38f80068007 0x1f0a001c007144a 0x1e3d080030092 0x13a00fc0030fc9) (w 0x7844dc4021812e 0x8540d3800d0df6 0x1d640d280e9067a 0x288c0ff82f51566))))) (q (q (q (q (w 0x1e843d985e50516 0x7c01080030002 0xd2010c0070f42 0x7407380e902fe) (w 0x148c0a882d502e2 0x8400387a1003b 0x860018069003e 0x1ecc14382ef00f1)) (q (w 0xb440d280970632 0x544003802105aa 0x1fca010c003003e 0x13540b08021005a) (w 0x863d08007003e 0x7c010801d000d 0x1e00180690f42 0x44006401d81c2))) (q (q (w 0x52c23283e3000a 0xf3c144845d09ba 0x160008007006e 0xf8433681bd116d) (w 0xdc3f94011803a 0xf0c1764021800e 0x1419a88090586 0x8043f688391556)) (q (w 0x4268869909de 0xc2c549812e800b 0x26c00287d50106 0xdc1e787c30f66) (w 0x84268801f0bc6 0x1f0c60780070002 0x2cc15540058006 0x86c15381e50026)))) (q (q (q (w 0xdfc4ee8419042a 0x11ac3e1832f0362 0x1400f828b0bca 0x1eca002c001003a) (w 0xf640024013802e 0x2f6400240218002 0x843ea4025800e 0x7c0028013004a)) (q (w 0x7540a38876800b 0x140b584e70412 0x52009c09b000e 0x64121852308c2) (w 0x56003800509ce 0x179c21a852b0319 0x12041ca844f07ba 0x130400284e7090e))) (q (q (w 0x6600380010786 0x1092010c7ed003d 0x1f5406f82950c82 0x120424181470042) (w 0x3d407587c317e2 0x139c04d8013034a 0x4e003800502d6 0x1dc16c83150029)) (q (w 0x6200ac003000a 0x1e9404c80050a46 0x4c42b87a9002a 0x142358077079e) (w 0x9c2009c001003a 0x7c3e180010bca 0x90a009c0050026 0x1c00980050016)))))) (q (q (q (q (q (w 0xb9a005c7ff000b 0xbfa009c00709c2 0x37456c401585de 0x66003804709d6) (w 0x66c2be822507a1 0x413e844509d6 0x64006401d800e 0x860c280068033)) (q (w 0xe5427a81390151 0xf0c00dc0110036 0x1bc438180211012 0x6b40608a0b0eee) (w 0xa8c00780eb1306 0x1f5400685e30996 0x303c34c80190fe6 0x2c04d820d021e))) (q (q (w 0x3600180050002 0x7414e808f00e5 0x3e003827d00da 0x13d400881390061) (w 0x1ddc37885410e06 0x11441e180c31022 0x6f440480c11416 0x178c26589830042)) (q (w 0x3c3ea87f30546 0x26c006818b01ea 0x40878c0f041a 0x3600180050016) (w 0x463ea89850f65 0x303c00f8009001a 0xe00280030f86 0x25ec0b980b517c1)))) (q (q (q (w 0x179c1e1852b01ca 0x3c22884b70fe6 0x1a6409f830b005e 0x2421780f904fa) (w 0x14000800b000e 0x19e41b685c2801b 0x4c40488510786 0x179401183cf0fe6)) (q (w 0x9f400687c30f66 0x7c004842f01f2 0x2c00086990006 0x1fca001c005000e) (w 0x3c25b80f3025e 0x4005813f0616 0xa24232400d800e 0x6a009c00709c2))) (q (q (w 0x1bc437a87030eea 0xb140d281ad037a 0xa8c2f184cb0786 0x4c3ea87f31012) (w 0x83404d800f079e 0x2c07c80910d32 0x1f0c00880050002 0x7c0048003085e)) (q (w 0x77400a400b800a 0x179414581b1042a 0x3e4143800d0f66 0x32c15c842f0f86) (w 0xc00f80090016 0xe0028001000e 0x1a000c0450001 0x5c001400597b2))))) (w 0x1ecc00087d4800f 0x1c15782d5034a 0xc002801f0006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h60 h62 h64 h74 h93 h94 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u78 := (R (R (R Z3978 u14 14) u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480832 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4139,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u37 Z1885 37),Z2689⟩,⟨(R u7 Z344 7),(R u71 Z1175 71),(R (R Z2166 u74 74) u122 122),(R u121 Z2936 121)⟩,⟨Z591,Z1421,(R u101 Z2304 101),Z3328⟩,⟨(R u78 Z800 78),Z1637,Z2484,Z3816⟩⟩,⟨⟨(R u1 Z45 1),Z999,(R u101 Z1932 101),Z2748⟩,⟨(R u65 Z431 65),Z1235,Z2209,(R u57 Z3011 57)⟩,⟨(R u78 Z682 78),(R u93 Z1490 93),Z2366,Z3424⟩,⟨(R u65 Z856 65),Z1729,Z2541,(R (R Z3958 u62 62) u126 126)⟩⟩,⟨⟨(R Z163 u3 3),(R u93 Z1060 93),(R u120 Z2049 120),(R u120 Z2836 120)⟩,⟨Z509,Z1294,(R u60 Z2231 60),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z736 71),Z1572,(R Z2406 u39 39),Z3610⟩,⟨(R u22 Z883 22),Z1765,Z2613,Z4028⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u7 Z1135 7),(R u121 Z2100 121),(R u120 Z2908 120)⟩,⟨Z546,Z1358,Z2256,Z3261⟩,⟨Z777,(R u93 Z1594 93),Z2439,Z3691⟩,⟨Z921,(R Z1842 u164 164),Z2651,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4145 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z966 u67 67),(R u101 Z1901 101),(R u37 Z2703 37)⟩,⟨(R u71 Z365 71),Z1187,Z2170,(R u121 Z2940 121)⟩,⟨(R Z595 u74 74),Z1426,(R u101 Z2317 101),Z3359⟩,⟨Z804,(R Z1653 u94 94),Z2488,Z3823⟩⟩,⟨⟨(R u65 Z67 65),Z1007,(R u101 Z1937 101),(R (R Z2774 u56 56) u62 62)⟩,⟨Z450,(R u57 Z1250 57),Z2219,(R u57 Z3015 57)⟩,⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u93 Z1497 93) u94 94),(R Z2376 u126 126),Z3446⟩,⟨Z866,Z1749,(R (R Z2565 u58 58) u178 178),Z3987⟩⟩,⟨⟨Z182,(R u22 Z1078 22),(R u120 Z2056 120),Z2850⟩,⟨(R Z519 u3 3),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2236,Z3225⟩,⟨(R u71 Z745 71),(R u93 Z1580 93),Z2412,Z3644⟩,⟨Z899,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2619 u179 179),Z4038⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1143 7),(R Z2112 u97 97),(R u57 Z2919 57)⟩,⟨Z557,(R (R Z1365 u28 28) u155 155),Z2264,(R u120 Z3299 120)⟩,⟨(R Z782 u14 14),Z1604,(R (R Z2460 u64 64) u176 176),Z3704⟩,⟨Z928,Z1851,(R u60 Z2661 60),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4151 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R u37 Z1907 37),(R u37 Z2716 37)⟩,⟨Z387,Z1199,(R Z2191 u171 171),(R u121 Z2944 121)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1434,Z2329,Z3382⟩,⟨(R u1 Z825 1),Z1657,(R u57 Z2499 57),Z3866⟩⟩,⟨⟨Z141,Z1017,(R u101 Z1941 101),Z2806⟩,⟨Z460,(R u121 Z1270 121),Z2223,(R u121 Z3039 121)⟩,⟨(R u7 Z714 7),(R (R (R Z1523 u14 14) u29 29) u62 62),Z2386,Z3503⟩,⟨(R u22 Z875 22),Z1754,(R Z2588 u122 122),Z3994⟩⟩,⟨⟨Z186,(R u22 Z1091 22),(R u57 Z2067 57),(R u120 Z2890 120)⟩,⟨Z526,(R (R (R Z1337 u74 74) u94 94) u122 122),(R u60 Z2240 60),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z751 71),Z1584,Z2420,Z3651⟩,⟨Z910,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2642,Z4044⟩⟩,⟨⟨Z334,(R u71 Z1161 71),(R (R Z2138 u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R (R Z572 u28 28) u140 140),Z1386,(R Z2273 u124 124),Z3317⟩,⟨Z790,Z1614,Z2464,Z3746⟩,⟨(R Z940 u3 3),Z1865,(R u120 Z2674 120),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4160 u62 62) u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1911 37),(R u101 Z2736 101)⟩,⟨(R u1 Z402 1),Z1225,Z2198,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u93 Z637 93),(R Z1445 u124 124),(R (R Z2354 u14 14) u62 62),Z3388⟩,⟨(R u65 Z843 65),Z1724,(R u121 Z2523 121),Z3948⟩⟩,⟨⟨Z159,Z1021,Z2026,(R (R Z2829 u39 39) u56 56)⟩,⟨Z497,(R u121 Z1277 121),Z2227,(R u57 Z3116 57)⟩,⟨(R u7 Z723 7),Z1560,Z2394,Z3524⟩,⟨Z879,Z1758,(R Z2593 u122 122),Z4022⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R (R u22 Z1098 22) u150 150),(R u57 Z2080 57),(R u120 Z2895 120)⟩,⟨(R Z540 u67 67),Z1341,Z2250,Z3257⟩,⟨Z765,Z1589,(R Z2432 u103 103),Z3666⟩,⟨(R Z915 u86 86),Z1825,Z2646,Z4067⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1169 71),Z2144,(R u57 Z2927 57)⟩,⟨Z580,Z1390,(R u37 Z2281 37),Z3322⟩,⟨(R u78 Z796 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2475,Z3754⟩,⟨Z947,Z1869,(R u120 Z2680 120),Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4140,(R u1 Z6 1),(R u1 Z6 1)⟩,Z958,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2692 120)⟩,⟨(R Z360 u136 136),Z1182,(R (R Z2167 u74 74) u122 122),(R u121 Z2937 121)⟩,⟨Z592,Z1422,(R u101 Z2307 101),Z3351⟩,⟨Z801,Z1641,Z2485,Z3818⟩⟩,⟨⟨(R u65 Z62 65),Z1000,(R u101 Z1933 101),Z2753⟩,⟨(R Z436 u74 74),(R u57 Z1239 57),Z2214,(R u57 Z3012 57)⟩,⟨(R u78 Z687 78),(R (R u93 Z1494 93) u94 94),(R u78 Z2368 78),Z3425⟩,⟨Z859,Z1732,Z2557,Z3981⟩⟩,⟨⟨(R Z164 u3 3),(R u93 Z1064 93),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨Z512,Z1305,(R u60 Z2233 60),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z739 71),(R Z1574 u29 29),(R Z2408 u39 39),Z3613⟩,⟨Z884,Z1773,(R Z2615 u179 179),(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),(R u121 Z2102 121),(R u120 Z2909 120)⟩,⟨Z547,(R (R Z1362 u28 28) u155 155),Z2258,Z3262⟩,⟨Z778,(R u93 Z1595 93),(R (R Z2456 u64 64) u176 176),Z3696⟩,⟨Z922,(R Z1843 u164 164),(R u60 Z2655 60),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4146,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z969 u67 67),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u37 Z2710 37)⟩,⟨(R u71 Z368 71),(R u22 Z1193 22),Z2183,(R u121 Z2941 121)⟩,⟨(R Z596 u74 74),Z1428,(R u101 Z2320 101),Z3372⟩,⟨Z811,(R Z1654 u94 94),(R u57 Z2490 57),Z3824⟩⟩,⟨⟨(R u65 Z68 65),Z1008,(R u101 Z1938 101),(R u120 Z2780 120)⟩,⟨Z454,(R u57 Z1251 57),Z2220,(R u121 Z3036 121)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u93 Z1498 93) u94 94),Z2382,Z3469⟩,⟨Z868,Z1750,(R (R Z2566 u58 58) u178 178),Z3990⟩⟩,⟨⟨Z183,(R u22 Z1085 22),(R u120 Z2057 120),(R Z2858 u103 103)⟩,⟨Z522,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 Z2237 60),Z3226⟩,⟨(R u71 Z746 71),(R u93 Z1581 93),Z2414,Z3645⟩,⟨Z904,Z1799,Z2629,Z4041⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1146 7),Z2117,(R u57 Z2920 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2267,Z3300⟩,⟨(R u78 Z785 78),Z1606,(R (R Z2461 u64 64) u176 176),Z3742⟩,⟨Z932,Z1853,(R u60 Z2662 60),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1908 37),(R Z2722 u181 181)⟩,⟨(R u1 Z389 1),Z1213,(R Z2193 u171 171),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u93 (R u78 Z628 78) 93),Z1437,Z2330,Z3384⟩,⟨(R u1 Z828 1),(R Z1658 u94 94),(R u57 Z2503 57),Z3868⟩⟩,⟨⟨Z155,Z1018,Z1957,Z2817⟩,⟨(R Z462 u14 14),(R u121 Z1271 121),Z2224,(R u121 Z3040 121)⟩,⟨(R u7 Z716 7),Z1553,Z2388,Z3505⟩,⟨(R u22 Z876 22),Z1755,(R Z2589 u122 122),(R (R Z3997 u62 62) u126 126)⟩⟩,⟨⟨Z187,(R u22 Z1093 22),(R u57 Z2070 57),(R u120 Z2892 120)⟩,⟨Z529,(R (R Z1338 u74 74) u122 122),Z2241,(R (R Z3234 u64 64) u191 191)⟩,⟨Z754,Z1585,Z2427,Z3661⟩,⟨(R Z911 u86 86),Z1818,Z2643,Z4045⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z1163 71),(R (R Z2140 u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z577,Z1387,(R Z2274 u124 124),Z3318⟩,⟨Z791,Z1620,Z2466,Z3749⟩,⟨(R Z943 u3 3),Z1866,Z2676,(R (R Z4112 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4161,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1913 37),(R u101 Z2740 101)⟩,⟨(R Z410 u137 137),(R u120 Z1226 120),Z2201,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z638,(R Z1446 u124 124),Z2356,Z3390⟩,⟨(R u65 Z845 65),Z1726,(R u121 Z2525 121),Z3951⟩⟩,⟨⟨Z160,Z1022,Z2029,(R (R Z2830 u39 39) u56 56)⟩,⟨Z499,(R u121 (R u93 Z1279 93) 121),Z2228,(R u57 Z3117 57)⟩,⟨(R u7 Z725 7),Z1562,Z2395,Z3602⟩,⟨Z880,(R Z1760 u97 97),Z2594,Z4025⟩⟩,⟨⟨(R u78 Z284 78),(R (R u22 Z1099 22) u150 150),(R Z2086 u33 33),(R u120 Z2904 120)⟩,⟨(R Z541 u67 67),Z1352,Z2251,Z3258⟩,⟨Z768,(R u93 Z1590 93),(R Z2434 u103 103),Z3670⟩,⟨(R Z916 u86 86),Z1831,Z2647,Z4070⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1171 71),Z2145,(R u57 Z2928 57)⟩,⟨Z581,Z1391,(R u37 Z2284 37),Z3323⟩,⟨(R u78 Z797 78),(R (R Z1630 u64 64) u160 160),Z2479,Z3756⟩,⟨Z948,Z1870,Z2683,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4141,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z961,(R u101 Z1891 101),(R Z2697 u124 124)⟩,⟨(R u71 Z362 71),(R u22 Z1183 22),(R (R Z2168 u74 74) u122 122),(R u121 Z2938 121)⟩,⟨(R Z593 u74 74),Z1423,(R u101 Z2311 101),Z3352⟩,⟨Z802,Z1649,Z2486,Z3820⟩⟩,⟨⟨(R u65 Z64 65),Z1002,(R u101 Z1934 101),(R u22 Z2760 22)⟩,⟨Z443,(R u57 Z1244 57),Z2217,(R u57 Z3013 57)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u93 Z1495 93) u94 94),(R u78 Z2370 78),Z3427⟩,⟨Z864,(R Z1734 u33 33),(R (R Z2562 u58 58) u178 178),Z3982⟩⟩,⟨⟨Z178,(R u93 Z1067 93),(R u120 Z2054 120),(R u120 Z2839 120)⟩,⟨(R Z514 u3 3),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2234,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z740 71),(R Z1577 u29 29),Z2409,Z3632⟩,⟨Z892,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2616 u179 179),Z4033⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1139 7),(R u121 Z2106 121),(R u120 Z2910 120)⟩,⟨Z548,(R (R Z1363 u28 28) u155 155),Z2260,Z3263⟩,⟨(R Z779 u14 14),Z1597,(R (R Z2458 u64 64) u176 176),Z3701⟩,⟨Z924,(R Z1844 u164 164),(R u60 Z2656 60),(R (R Z4077 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4147,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z970,Z1905,(R u37 Z2712 37)⟩,⟨(R u71 Z370 71),(R u22 Z1194 22),Z2185,(R u121 Z2942 121)⟩,⟨Z597,Z1431,(R u101 Z2322 101),Z3373⟩,⟨(R u1 Z814 1),(R Z1655 u94 94),(R u57 Z2493 57),Z3825⟩⟩,⟨⟨(R u65 Z71 65),Z1009,(R u101 Z1939 101),(R u120 Z2791 120)⟩,⟨Z455,(R u121 Z1265 121),Z2221,(R u121 Z3037 121)⟩,⟨(R u7 Z710 7),(R u93 Z1499 93),Z2383,Z3500⟩,⟨(R u22 Z869 22),Z1752,(R (R Z2567 u58 58) u178 178),Z3991⟩⟩,⟨⟨Z184,(R u22 Z1087 22),(R Z2059 u103 103),(R u120 Z2887 120)⟩,⟨Z523,Z1316,Z2238,Z3231⟩,⟨(R u71 Z748 71),(R u93 Z1582 93),Z2415,Z3647⟩,⟨Z905,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2638,Z4042⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1148 7),Z2126,(R u57 Z2921 57)⟩,⟨(R (R Z570 u28 28) u140 140),Z1381,(R Z2270 u124 124),(R u120 Z3310 120)⟩,⟨(R u78 Z787 78),Z1608,Z2462,Z3743⟩,⟨Z935,Z1854,Z2663,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4156 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1909 37),(R u101 Z2729 101)⟩,⟨(R u1 Z396 1),(R u120 Z1215 120),(R Z2194 u171 171),Z2999⟩,⟨(R u93 (R u78 Z631 78) 93),(R Z1442 u124 124),Z2340,Z3385⟩,⟨(R Z833 u145 145),Z1712,(R u121 Z2516 121),Z3940⟩⟩,⟨⟨Z157,Z1019,Z2011,Z2821⟩,⟨Z493,(R u121 (R u93 Z1274 93) 121),Z2225,(R u121 Z3041 121)⟩,⟨(R u7 Z720 7),Z1558,Z2389,Z3506⟩,⟨(R u22 Z877 22),Z1756,(R Z2591 u122 122),Z4017⟩⟩,⟨⟨(R Z190 u67 67),(R u22 Z1094 22),(R u57 Z2074 57),(R u120 Z2893 120)⟩,⟨Z535,(R (R (R Z1339 u74 74) u94 94) u122 122),(R u60 Z2242 60),(R (R Z3235 u64 64) u191 191)⟩,⟨Z758,Z1586,(R Z2429 u103 103),Z3663⟩,⟨(R Z912 u86 86),Z1819,Z2644,(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1165 71),(R (R Z2141 u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z578,Z1388,Z2276,Z3319⟩,⟨Z794,(R (R Z1627 u28 28) u160 160),Z2472,Z3752⟩,⟨Z944,Z1867,Z2677,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4167 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,Z997,(R u37 Z1914 37),(R u101 Z2742 101)⟩,⟨(R u65 Z424 65),(R u120 Z1227 120),Z2203,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u93 Z641 93),(R u93 Z1485 93),(R u78 Z2359 78),Z3412⟩,⟨(R u65 Z849 65),Z1727,(R u121 Z2529 121),Z3952⟩⟩,⟨⟨Z161,Z1023,(R (R Z2034 u39 39) u56 56),(R u120 Z2833 120)⟩,⟨Z500,(R u121 (R u93 Z1280 93) 121),(R u60 Z2229 60),(R u121 Z3142 121)⟩,⟨(R Z728 u143 143),Z1563,Z2401,Z3608⟩,⟨(R u22 Z881 22),(R Z1761 u97 97),Z2600,Z4026⟩⟩,⟨⟨(R u78 Z288 78),(R (R u22 Z1100 22) u150 150),(R u121 Z2093 121),(R u120 Z2906 120)⟩,⟨(R Z544 u67 67),Z1353,Z2253,Z3259⟩,⟨Z775,(R u93 Z1591 93),Z2435,Z3689⟩,⟨Z917,(R Z1839 u164 164),(R u60 Z2649 60),Z4071⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1172 71),Z2154,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z582,Z1392,(R u37 Z2287 37),Z3324⟩,⟨(R u78 Z798 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3757⟩,⟨Z950,(R u37 Z1875 37),(R u120 Z2685 120),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4142,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z964 u67 67),(R u101 Z1892 101),Z2700⟩,⟨(R u71 Z363 71),(R u22 Z1184 22),(R (R Z2169 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨(R Z594 u74 74),Z1425,(R u101 Z2313 101),Z3353⟩,⟨Z803,Z1652,Z2487,Z3821⟩⟩,⟨⟨(R u65 Z65 65),Z1004,(R u101 Z1936 101),(R u22 Z2772 22)⟩,⟨Z444,(R u57 Z1245 57),Z2218,(R u57 Z3014 57)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u93 Z1496 93) u94 94),(R u78 Z2373 78),Z3430⟩,⟨(R u22 Z865 22),(R Z1735 u33 33),(R (R Z2563 u58 58) u178 178),Z3984⟩⟩,⟨⟨Z181,(R (R Z1072 u69 69) u86 86),Z2055,(R u120 Z2841 120)⟩,⟨(R Z515 u3 3),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u60 Z2235 60),Z3211⟩,⟨(R u71 Z742 71),(R Z1579 u29 29),Z2411,Z3635⟩,⟨Z894,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2618 u179 179),Z4035⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1141 7),(R u121 Z2109 121),(R u120 Z2911 120)⟩,⟨Z551,(R (R Z1364 u28 28) u155 155),Z2262,(R u120 Z3298 120)⟩,⟨(R Z780 u14 14),Z1598,(R (R Z2459 u64 64) u176 176),Z3703⟩,⟨Z926,Z1846,Z2657,Z4078⟩⟩⟩,⟨⟨⟨⟨Z35,Z4148,Z35,Z35⟩,Z976,(R u37 Z1906 37),(R u37 Z2714 37)⟩,⟨Z386,(R u22 Z1196 22),Z2188,(R u121 Z2943 121)⟩,⟨(R Z598 u74 74),Z1432,Z2325,Z3375⟩,⟨(R u1 Z823 1),(R Z1656 u94 94),(R u57 Z2497 57),Z3854⟩⟩,⟨⟨(R Z87 u74 74),Z1011,(R u101 Z1940 101),(R (R Z2804 u86 86) u126 126)⟩,⟨Z456,(R u121 (R u93 Z1268 93) 121),Z2222,(R u121 Z3038 121)⟩,⟨(R u7 Z713 7),(R u22 Z1511 22),Z2385,Z3501⟩,⟨(R u22 Z871 22),Z1753,Z2583,Z3992⟩⟩,⟨⟨Z185,(R u22 Z1089 22),Z2064,(R u120 Z2889 120)⟩,⟨Z525,(R (R Z1336 u94 94) u122 122),(R u60 Z2239 60),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z749 71),(R u93 Z1583 93),Z2418,Z3649⟩,⟨Z906,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2641,Z4043⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1149 7),Z2135,(R u57 Z2922 57)⟩,⟨(R (R Z571 u28 28) u140 140),Z1384,(R Z2272 u124 124),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u78 Z788 78),Z1609,Z2463,Z3745⟩,⟨(R Z938 u3 3),Z1864,(R u60 Z2667 60),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4157,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1910 37),(R u101 Z2732 101)⟩,⟨(R u1 Z401 1),(R u120 Z1217 120),(R Z2195 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u93 (R u78 Z635 78) 93),(R Z1444 u124 124),(R (R Z2353 u14 14) u62 62),Z3386⟩,⟨(R u65 Z840 65),Z1723,(R u121 Z2519 121),Z3943⟩⟩,⟨⟨Z158,Z1020,Z2022,Z2824⟩,⟨Z496,(R u121 Z1276 121),(R u60 Z2226 60),Z3105⟩,⟨(R u7 Z722 7),Z1559,Z2392,Z3519⟩,⟨Z878,Z1757,(R Z2592 u122 122),Z4019⟩⟩,⟨⟨Z247,(R (R u22 Z1097 22) u150 150),(R u57 Z2076 57),(R u120 Z2894 120)⟩,⟨Z538,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u60 Z2243 60),(R (R Z3236 u64 64) u191 191)⟩,⟨Z764,Z1588,(R Z2430 u103 103),Z3665⟩,⟨(R Z913 u86 86),Z1822,Z2645,Z4049⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1167 71),(R (R Z2143 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z579,Z1389,(R u37 Z2278 37),Z3321⟩,⟨(R u78 Z795 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2474,Z3753⟩,⟨Z945,Z1868,(R u120 Z2679 120),Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z998,(R u37 Z1915 37),(R u101 Z2745 101)⟩,⟨(R u65 Z427 65),(R u120 Z1228 120),Z2205,(R u57 Z3010 57)⟩,⟨(R u93 Z644 93),(R u93 Z1487 93),(R u78 Z2362 78),Z3413⟩,⟨(R u65 Z853 65),Z1728,(R u121 Z2532 121),Z3953⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1049 u5 5) u29 29),(R (R Z2035 u39 39) u56 56),(R u120 Z2834 120)⟩,⟨Z503,Z1288,Z2230,(R u121 Z3143 121)⟩,⟨(R u71 Z733 71),Z1571,(R Z2404 u39 39),Z3609⟩,⟨(R u22 Z882 22),(R Z1763 u97 97),Z2606,Z4027⟩⟩,⟨⟨(R u78 Z291 78),(R (R u22 Z1102 22) u150 150),(R u121 Z2096 121),(R u120 Z2907 120)⟩,⟨(R Z545 u67 67),Z1355,Z2254,Z3260⟩,⟨Z776,(R u93 Z1592 93),Z2437,Z3690⟩,⟨Z919,(R Z1840 u164 164),Z2650,Z4072⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1174 71),(R Z2164 u122 122),(R u121 Z2935 121)⟩,⟨Z589,Z1393,(R u37 Z2290 37),Z3327⟩,⟨(R u78 Z799 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2483,Z3811⟩,⟨Z952,(R u37 Z1876 37),(R u120 Z2686 120),(R (R Z4138 u62 62) u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
