import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2480544 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 118761551708356) (lf 7986798679)) (node (lf 1302663) (lf 34638307581975) (lf 1826911) (lf 3244321)) (node (lf 972878684850667656) (lf 1153027620231119024) (lf 1062977070778040484) (lf 125354526933016)) (node (lf 8264866511433774596240) (lf 1925325) (lf 15906726117) (lf 15436611686))) (node (node (lf 2483200005) (lf 4228259887) (lf 6510288983) (lf 2056411)) (node (lf 10805715085) (lf 101717107974297) (lf 1843297) (lf 3195211)) (node (lf 88521223397517) (lf 55531042054213) (lf 9076870068535266394310) (lf 15436316774)) (node (lf 99517145063587) (lf 14832771277) (lf 9372022478413690945710) (lf 15436636262))) (node (node (lf 40133852274697) (lf 1450033) (lf 123709622395033) (lf 9445881521099734106302)) (node (lf 46730922074117) (lf 137450900242586) (lf 141302345474209) (lf 3252619)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 7047028777) (lf 1474627)) (node (lf 56628540137507) (lf 1695943) (lf 1071986469257216176) (lf 15302516836))) (node (node (lf 1155085) (lf 12148170915) (lf 1810525) (lf 3350935)) (node (lf 711652314142883974) (lf 12819292319) (lf 15772459235) (lf 15033491552)) (node (lf 1297054836638023696) (lf 114912455614661) (lf 4501501009324950700074) (lf 13893025846)) (node (lf 216195324652584968) (lf 6107603027) (lf 2023635) (lf 139653010145376)))) (node (node (node (lf 1335429) (lf 15772016811) (lf 47834326425623) (lf 17114783927)) (node (lf 1695919) (lf 531454995955236886) (lf 53332690001951) (lf 3326247)) (node (lf 155033153003538) (lf 1153027619828400288) (lf 1892455) (lf 1474716)) (node (lf 15235063971) (lf 1925315) (lf 69826438324327) (lf 1695811))) (node (node (lf 13221568645) (lf 7449468967) (lf 5973401625) (lf 2089087)) (node (lf 14026940553) (lf 106115288703145) (lf 53332555735073) (lf 3178833)) (node (lf 120957017759898) (lf 55531042021381) (lf 9076870068535266164902) (lf 12886278184)) (node (lf 125906229469349) (lf 15906480325) (lf 16040960177) (lf 116561655005256))) (node (node (lf 9740205143287027277828) (lf 11879702697) (lf 123159866572952) (lf 9408965512754617893054)) (node (lf 30238247673875) (lf 69823216672799) (lf 9445746397716005191840) (lf 1278087)) (node (lf 12819112095) (lf 12027664488512367419458) (lf 15638257865) (lf 1695924)) (node (lf 127004935774371) (lf 53331750395977) (lf 1007735) (lf 17047347326))) (node (node (lf 112159850864772) (lf 12282388627) (lf 6510321749) (lf 3211535)) (node (lf 18143619768329) (lf 140200551833775) (lf 15772442787) (lf 10470227992)) (node (lf 106113677910169) (lf 128107668906181) (lf 15906726059) (lf 125356540198966)) (node (lf 468400752277372936) (lf 14698586323) (lf 2056371) (lf 468400752277372936)))) (node (node (node (lf 1335443) (lf 401445) (lf 4353827965996922093590) (lf 1007723)) (node (lf 5435957261) (lf 7010591510958326464662) (lf 105784551419033653416149022) (lf 3350935)) (node (lf 10537361555) (lf 680003) (lf 56631493189671) (lf 1597596)) (node (lf 1351717) (lf 5436448837) (lf 16040943847) (lf 14228676692))) (node (node (lf 1122439) (lf 12819243183) (lf 48933972287513) (lf 572024230805094462)) (node (lf 1543675923) (lf 864792845495992488) (lf 436899747296051232) (lf 3277151)) (node (lf 1302559) (lf 117111747322053) (lf 57731273498697) (lf 116559507521576)) (node (lf 1026913085091496068) (lf 15906480269) (lf 17248936145) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 11879653521) (lf 16846135515) (lf 17248821441)) (node (lf 47832447000599) (lf 12953575583) (lf 1859683) (lf 1572999)) (node (lf 14966579355) (lf 1035941177349128326) (lf 15638241449) (lf 15302295652)) (node (lf 127005875298467) (lf 14027432137) (lf 1007699) (lf 126458065109076))) (node (node (lf 385055) (lf 12349513906) (lf 123709890978005) (lf 3326223)) (node (lf 396334361072533512) (lf 106115691389089) (lf 468429893160960036) (lf 12886147096)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 1597632)) (node (lf 97318121808009) (lf 414379549934633028) (lf 1126035161941164210) (lf 97318121808009)))) (node (node (node (lf 1089541) (lf 7315169293) (lf 48934106603593) (lf 17114816747)) (node (lf 3288604689) (lf 9076653869361651826838) (lf 140202833862815) (lf 3227975)) (node (lf 120407194820755) (lf 1728707) (lf 4353900032388126785574) (lf 14228357204)) (node (lf 2751766533) (lf 7315497029) (lf 16040911023) (lf 15033983072))) (node (node (lf 1122313) (lf 16040452267) (lf 5973286937) (lf 140204578824415)) (node (lf 10403111059) (lf 104465551409306) (lf 123710025179297) (lf 3244399)) (node (lf 2080595991) (lf 125907571875973) (lf 57731273269289) (lf 126455112319016)) (node (lf 30239724216359) (lf 647239) (lf 15906709681) (lf 704591))) (node (node (lf 6198790635083801870468) (lf 3691405347) (lf 14967070875) (lf 3252619)) (node (lf 10256777044239291965458) (lf 140200686117047) (lf 7181492323) (lf 1105999)) (node (lf 8191210140627843104918) (lf 3837319128084159971396) (lf 1925227) (lf 12214362166)) (node (lf 8486322024707295297670) (lf 14027399313) (lf 679987) (lf 15435874390))) (node (node (lf 1187975) (lf 1499191) (lf 123709890928797) (lf 3277079)) (node (lf 119309428072601) (lf 106115288670369) (lf 130307766132901) (lf 13892780056)) (node (lf 106113677861009) (lf 876623) (lf 893035) (lf 14228652116)) (node (lf 8560081976655523119240) (lf 119311307530437) (lf 974903) (lf 8560081976655523119240))))) (node (node (node (node (lf 1161964990027153412) (lf 7181000739) (lf 120960574963908) (lf 7986798647)) (node (lf 1433735) (lf 279253416822489110) (lf 53332690034775) (lf 3277089)) (node (lf 7969822190145161576584) (lf 1153027620231119008) (lf 1044961022799544484) (lf 126454038577176)) (node (lf 2617548835) (lf 1794255) (lf 15906676941) (lf 17047224446))) (node (node (lf 4630683653) (lf 7449485359) (lf 53332287348761) (lf 8255283293)) (node (lf 11879456909) (lf 106115288719529) (lf 53332690051153) (lf 3244363)) (node (lf 121506840682651) (lf 46734143692805) (lf 9076870068535266394278) (lf 17046929534)) (node (lf 125905424130211) (lf 15906513101) (lf 16040960233) (lf 17046683715))) (node (node (lf 40134926016521) (lf 3288719401) (lf 123159866671304) (lf 9445881521099733975230)) (node (lf 1243006692703223812) (lf 1126004372394033306) (lf 123709622460577) (lf 3187075)) (node (lf 3468267126628559306774) (lf 8412670172895966150788) (lf 15638257893) (lf 1597620)) (node (lf 56628540203047) (lf 1827023) (lf 1153052362329948336) (lf 15435874383))) (node (node (lf 86321394720901) (lf 12148170899) (lf 53332555817045) (lf 3178761)) (node (lf 819742003734659206) (lf 17114325175) (lf 15369789603) (lf 15301927012)) (node (lf 1297089471455674384) (lf 110514274869385) (lf 16040960235) (lf 116560447045686)) (node (lf 468400752277372964) (lf 5704933395) (lf 2023603) (lf 126459138850916)))) (node (node (node (lf 1597573) (lf 15771984035) (lf 52232641372183) (lf 16577781943)) (node (lf 927837191354318982) (lf 531458844581478422) (lf 69825498701855) (lf 3211583)) (node (lf 155037179559963) (lf 1597507) (lf 61029942616135) (lf 12215091254)) (node (lf 11476983971) (lf 1925339) (lf 69826438291503) (lf 1597519))) (node (node (lf 11074117765) (lf 7449600047) (lf 6510288981) (lf 69827243663423)) (node (lf 11879587985) (lf 106115288703129) (lf 436900847076180048) (lf 3342673)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 9076870067985174806694) (lf 13087604776)) (node (lf 125905424130181) (lf 13758931085) (lf 17248936169) (lf 13422477384))) (node (node (lf 9740205152083120300036) (lf 12953460911) (lf 6376104027) (lf 17249067233)) (node (lf 47830433718291) (lf 1432213954964602910) (lf 9445746397716005126304) (lf 11275395112)) (node (lf 14966595743) (lf 12027736546106405347394) (lf 15638257833) (lf 14228553812)) (node (lf 100617059377319) (lf 53331750395921) (lf 974947) (lf 14227783764))) (node (node (lf 112160656171140) (lf 1466531) (lf 6510321741) (lf 3244303)) (node (lf 396334361072549908) (lf 140200551833759) (lf 1876069) (lf 92369177608216)) (node (lf 123705863954585) (lf 128107668971721) (lf 16040943787) (lf 126456051843126)) (node (lf 468400752277356552) (lf 14295916691) (lf 1859795) (lf 468400752277356552)))) (node (node (node (lf 1597587) (lf 401421) (lf 4353854988144777674774) (lf 1007707)) (node (lf 2214731785) (lf 9076653869361651925158) (lf 105785658223678075989245982) (lf 3178821)) (node (lf 120407060603027) (lf 811075) (lf 61029808136231) (lf 13423050824)) (node (lf 2751766563) (lf 6241787981) (lf 17114718443) (lf 704579))) (node (node (lf 1237127) (lf 16040468655) (lf 5973385241) (lf 572024230804963390)) (node (lf 3422724115) (lf 833265998702641304) (lf 123710025212121) (lf 3318163)) (node (lf 2214846487) (lf 125907840344261) (lf 57731273498665) (lf 11274993704)) (node (lf 1368103) (lf 8707854109071898083468) (lf 17248936113) (lf 139651399532616))) (node (node (lf 92919001391241) (lf 12953460881) (lf 14832853147) (lf 3187075)) (node (lf 47832446984211) (lf 17114341567) (lf 6913040483) (lf 1105987)) (node (lf 12819095703) (lf 1646665) (lf 128108474212521) (lf 15436513382)) (node (lf 127005875364007) (lf 15101206733) (lf 1007667) (lf 139652204838996))) (node (node (lf 647199) (lf 101167217918116) (lf 123709890977949) (lf 3195157)) (node (lf 88520954929289) (lf 141300197744825) (lf 486444291670442020) (lf 10201096216)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 1941613) (lf 13423345736)) (node (lf 128104984289445) (lf 414379549934632980) (lf 1040503) (lf 128104984289445)))) (node (node (node (lf 1409359877) (lf 892941) (lf 5973401685) (lf 17114816731)) (node (lf 5436088337) (lf 9076653868811560468630) (lf 1144037465621479630) (lf 3293511)) (node (lf 14698143899) (lf 1859779) (lf 4353927054535982366758) (lf 1278038)) (node (lf 6778331173) (lf 7315628109) (lf 17114718383) (lf 15301640259))) (node (node (lf 22541666164741) (lf 12819226791) (lf 123709622493385) (lf 140204310257855)) (node (lf 14161240211) (lf 137451705614506) (lf 123710025113761) (lf 3285391)) (node (lf 6375596059) (lf 125908377247941) (lf 7047258185) (lf 139649252048936)) (node (lf 56628003282983) (lf 778319) (lf 15638077617) (lf 1695830))) (node (node (lf 7379382255801213173892) (lf 3691405331) (lf 14698569883) (lf 3260675)) (node (lf 100615582834835) (lf 140200686117039) (lf 6913024035) (lf 1695879)) (node (lf 1318945) (lf 3837319124235667931144) (lf 7449976939) (lf 13087719478)) (node (lf 1384489) (lf 15101206673) (lf 549504032302579762) (lf 17046683734))) (node (node (lf 1302673) (lf 34638307680295) (lf 123709890863261) (lf 3326231)) (node (lf 828750302635278472) (lf 141300197695665) (lf 128108474179749) (lf 116558433779736)) (node (lf 123705863905425) (lf 12175328519692063703106) (lf 7315693645) (lf 1572950)) (node (lf 8560118005452542083208) (lf 121510330785989) (lf 8523800679) (lf 8560118005452542083208))))) (node (node (node (node (lf 1106053) (lf 11745452195) (lf 120960776315076) (lf 7986667575)) (node (lf 1433759) (lf 531458844581576742) (lf 69825498701915) (lf 3326241)) (node (lf 972878685320454280) (lf 1153027620231053472) (lf 1062975421309026468) (lf 139648178307096)) (node (lf 11208532131) (lf 1925327) (lf 130307833233612) (lf 13422362691))) (node (node (lf 4630814725) (lf 7449468971) (lf 5973401673) (lf 893021)) (node (lf 14026940557) (lf 106115288719513) (lf 53332690051105) (lf 3260747)) (node (lf 87971467575436) (lf 55530236715013) (lf 8781695141208057757862) (lf 12080971816)) (node (lf 125906229436579) (lf 14027432077) (lf 17248936173) (lf 17047249022))) (node (node (lf 40134926082057) (lf 3288670225) (lf 123159866671256) (lf 9445881521099197104318)) (node (lf 1243039678052057092) (lf 1564735) (lf 9445746397716005191888) (lf 3219847)) (node (lf 10805829787) (lf 1630279) (lf 128108608659657) (lf 13423247432)) (node (lf 10847144907794660253730) (lf 1958095) (lf 1153052362061512880) (lf 15436734566))) (node (node (lf 112710479126669) (lf 1499315) (lf 6510321755) (lf 3211529)) (node (lf 1253401) (lf 17114325167) (lf 15772475619) (lf 15436144742)) (node (lf 106113677910173) (lf 128107668906183) (lf 15906726115) (lf 12214517814)) (node (lf 3837138962656239321096) (lf 6107619411) (lf 2056419) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 128654538793122) (lf 4353854988144777773126) (lf 2056315)) (node (lf 1187857) (lf 105015777091735) (lf 69825364451415) (lf 3244351)) (node (lf 10671595675) (lf 565315) (lf 57731273252903) (lf 1573020)) (node (lf 15235113123) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 1695939))) (node (node (lf 13221601413) (lf 11879702699) (lf 53332287332377) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 101716973658265) (lf 436900847076180000) (lf 3277149)) (node (lf 120956816408716) (lf 97926681079912863791333380) (lf 1908841) (lf 109962437656616)) (node (lf 125906229436549) (lf 15906611405) (lf 16040927441) (lf 123158724870216))) (node (node (lf 84122371432581) (lf 106114751733905) (lf 4501428942933745877018) (lf 17249067201)) (node (lf 30238650343447) (lf 12953575607) (lf 9445746397715736690848) (lf 1474695)) (node (lf 10671579287) (lf 12027736550504854511682) (lf 128108608430249) (lf 1474646)) (node (lf 127005338443943) (lf 53331750363153) (lf 974899) (lf 123159530176596))) (node (node (lf 253969) (lf 1466515) (lf 6241820749) (lf 3260687)) (node (lf 396330512580509704) (lf 9371810785588483047582) (lf 486445941139456068) (lf 12080840728)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 15772442795) (lf 139650191573046)) (node (lf 97318121824421) (lf 1744981) (lf 1859763) (lf 97318121824421)))) (node (node (node (lf 1597603) (lf 892977) (lf 1777753) (lf 8523833451)) (node (lf 3288473609) (lf 9076653869361651925142) (lf 140202833862875) (lf 3227973)) (node (lf 14698127515) (lf 1614019) (lf 4353927054535982596166) (lf 1278031)) (node (lf 55528088969251) (lf 7315529805) (lf 16040943791) (lf 1597526))) (node (node (lf 1368199) (lf 11745452199) (lf 6510288969) (lf 572024230268092478)) (node (lf 5570207763) (lf 864792845495894168) (lf 123710025212113) (lf 3195235)) (node (lf 4228128799) (lf 125908377215173) (lf 7047274569) (lf 123156577386536)) (node (lf 30239321546787) (lf 1695823) (lf 16040730801) (lf 14227767375))) (node (node (lf 110512261177481) (lf 864788446912512144) (lf 14967070931) (lf 3195139)) (node (lf 47832447049751) (lf 106115691372719) (lf 7181475939) (lf 1597575)) (node (lf 14966579351) (lf 44535120453701) (lf 15638012073) (lf 17047126142)) (node (lf 6715398561535624495238) (lf 15101206729) (lf 811091) (lf 15033172054))) (node (node (lf 647215) (lf 12148162724) (lf 121510733455517) (lf 3277077)) (node (lf 119307817394327) (lf 141300197744817) (lf 486445941139210276) (lf 13087473688)) (node (lf 123705863938193) (lf 647245) (lf 7315742821) (lf 1572943)) (node (lf 6789194545579406164104) (lf 396363501956268052) (lf 974951) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 486415150853947404) (lf 48934106603545) (lf 2089211)) (node (lf 5436219409) (lf 106115288719541) (lf 1008928926708908190) (lf 3342663)) (node (lf 14698111123) (lf 1613893) (lf 135805324288167) (lf 15033663584)) (node (lf 55528088969221) (lf 3984911095072614285324) (lf 140203773485287) (lf 15302418532))) (node (node (lf 40134925950981) (lf 16040452263) (lf 123709622493337) (lf 140203773386943)) (node (lf 945853788618670227) (lf 137451705614490) (lf 123709890961617) (lf 3309935)) (node (lf 4228112407) (lf 125908377182341) (lf 7047258153) (lf 12215287862)) (node (lf 56628540153895) (lf 909391) (lf 1153052362330144976) (lf 15033172047))) (node (node (lf 7379454313395251101828) (lf 12282405043) (lf 16846119067) (lf 3285391)) (node (lf 100615985504407) (lf 140200686117023) (lf 106993846205060452603936802) (lf 14228185172)) (node (lf 53328528793625) (lf 3837319128084159971336) (lf 7449960547) (lf 109963377180726)) (node (lf 26940786663433) (lf 1728595) (lf 2056439) (lf 125359358771296))) (node (node (lf 1433745) (lf 34638307680279) (lf 121510330736797) (lf 3277083)) (node (lf 972865490711134344) (lf 141300197695649) (lf 130307497435301) (lf 10201251864)) (node (lf 123708011454617) (lf 1695949) (lf 893029) (lf 15033958496)) (node (lf 8560118009301034123400) (lf 990910679573217476) (lf 8523800663) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204357) (lf 129204361715875) (lf 52232641470535) (lf 17114783975)) (node (lf 1695903) (lf 531458844581576726) (lf 69825498701911) (lf 3309863)) (node (lf 1269787) (lf 9445602264933327044768) (lf 1062977070777794724) (lf 11275567144)) (node (lf 11476967587) (lf 1794243) (lf 1957999) (lf 13423370312))) (node (node (lf 11074084997) (lf 4228243495) (lf 48934106505241) (lf 8188166236)) (node (lf 11879456905) (lf 101717107875993) (lf 53332689952801) (lf 3342667)) (node (lf 990879889489084556) (lf 55531042086981) (lf 9076843046387410583718) (lf 100066832859176)) (node (lf 99517145063557) (lf 14832738501) (lf 16040960209) (lf 13893173320))) (node (node (lf 9740061028098951421956) (lf 106114751783081) (lf 119311240331416) (lf 9445881518900173848766)) (node (lf 1237015) (lf 69823216672815) (lf 8302034753247350751392) (lf 10201653272)) (node (lf 10805829783) (lf 56630687899719) (lf 128108608659625) (lf 1474639)) (node (lf 96218610196643) (lf 1712209) (lf 1153051262549885104) (lf 17046683727))) (node (node (lf 112710479093893) (lf 12282388643) (lf 6241869909) (lf 3162383)) (node (lf 18143619768341) (lf 17114325151) (lf 15504007331) (lf 17046757502)) (node (lf 123705863954589) (lf 128107132035269) (lf 16846266603) (lf 123157516910646)) (node (lf 468396903785332744) (lf 5839151123) (lf 2056403) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 352293) (lf 4353854988144777773078) (lf 1040507)) (node (lf 2214731789) (lf 105015642742935) (lf 69825364418591) (lf 3277119)) (node (lf 120407194837147) (lf 581699) (lf 61029808365639) (lf 1278019)) (node (lf 8338730055520019054755) (lf 1679437) (lf 13503584176538449985582) (lf 14227767363))) (node (node (lf 13221798021) (lf 11879702695) (lf 5973385289) (lf 572024230805094494)) (node (lf 1204243) (lf 106115288604825) (lf 436900846807679008) (lf 3211615)) (node (lf 120957017759884) (lf 97926681115943859833552900) (lf 7047274597) (lf 13892911144)) (node (lf 810740302977712260) (lf 14832738445) (lf 16040927409) (lf 125357748158536))) (node (node (lf 92919001325701) (lf 12953460905) (lf 14967087323) (lf 141304358772929)) (node (lf 47830836387863) (lf 12953575599) (lf 9445746396616225063072) (lf 12214919222)) (node (lf 12819095707) (lf 927851487757353094) (lf 15638241481) (lf 15033860192)) (node (lf 127005875314855) (lf 12396576851988690042896) (lf 1007715) (lf 125358553464916))) (node (node (lf 647185) (lf 101167217918116) (lf 12839366271999406669900) (lf 3293455)) (node (lf 396334361072549896) (lf 106115691389105) (lf 486445941139456036) (lf 100065759117336)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 16846250155) (lf 1572931)) (node (lf 92919941079177) (lf 51132995510293) (lf 1728691) (lf 92919941079177)))) (node (node (node (lf 873787397950718084) (lf 892965) (lf 53332287348821) (lf 8523833435)) (node (lf 5435957257) (lf 9076626847213796245654) (lf 123710025195679) (lf 3211591)) (node (lf 10671579283) (lf 1630403) (lf 4353927054535982596134) (lf 1695900)) (node (lf 6778298403) (lf 6241755205) (lf 17114718439) (lf 15033172035))) (node (node (lf 1630343) (lf 12819226795) (lf 6510288921) (lf 572022031244836926)) (node (lf 3025491222364862709779) (lf 864792845361676440) (lf 123710025212065) (lf 3211631)) (node (lf 6375612447) (lf 117111478853765) (lf 7047274537) (lf 125355600674856)) (node (lf 56627600613411) (lf 663631) (lf 17248919785) (lf 14228774996))) (node (node (lf 110512261243017) (lf 1466419) (lf 16846151899) (lf 3227907)) (node (lf 10256777031044749778962) (lf 106115691372703) (lf 6778806307) (lf 13422878792)) (node (lf 14966841503) (lf 40136939708425) (lf 1049465172316979368) (lf 12886392886)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 811059) (lf 15301640278))) (node (node (lf 1216014783430770704) (lf 12349513892) (lf 123709890928845) (lf 3211543)) (node (lf 119309428007063) (lf 141300197744801) (lf 130307497681093) (lf 109961363914776)) (node (lf 123708011454621) (lf 745551) (lf 7315742821) (lf 1695936)) (node (lf 8560118009301034123428) (lf 414379549934518292) (lf 974935) (lf 8560118009301034123428)))) (node (node (node (lf 4630585349) (lf 1433647) (lf 53332287348809) (lf 2056427)) (node (lf 2951695242168969035784) (lf 101717107974313) (lf 1144036915530023070) (lf 3162443)) (node (lf 981871590655615122) (lf 46734412161093) (lf 135805726941351) (lf 15302099044)) (node (lf 6778298373) (lf 14027432133) (lf 140203773452463) (lf 15435874371))) (node (node (lf 22541666230281) (lf 8781505959783715651750) (lf 119311307448473) (lf 9445881521099734106334)) (node (lf 46730922074131) (lf 137451705548954) (lf 141302345474257) (lf 3342703)) (node (lf 6375596055) (lf 7822338331541218279556) (lf 57731139051561) (lf 1573044)) (node (lf 30239724199971) (lf 1712335) (lf 1153052362330144944) (lf 15034081376))) (node (node (lf 7379454317793297612932) (lf 1482931) (lf 9224371956933029675162) (lf 3326211)) (node (lf 100615985488019) (lf 12819292335) (lf 15504023779) (lf 1106006)) (node (lf 53328528744465) (lf 3837319128084159954952) (lf 7449960491) (lf 12214460470)) (node (lf 57727112241161) (lf 5839167571) (lf 2023651) (lf 126458870415456))) (node (node (lf 1695889) (lf 30239992635415) (lf 1008927827197329612) (lf 3178785)) (node (lf 972878685320454294) (lf 869299194036617376) (lf 1062977070778040516) (lf 123155503644696)) (node (lf 123708011454609) (lf 1794253) (lf 893005) (lf 15302393956)) (node (lf 8560118009301034107016) (lf 120960776315090) (lf 8523800631) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bf23f4c33507f9 0xa1a3f5c421086e 0x10423f6c40f0bb2 0x1fbe30280d10846) (w 0x6f428b85d70509 0xe261c480168fe3 0x1fce2a581cf03f9 0x1fd60ba81670115)) (q (w 0x197a3fbc2af0611 0x1a8a32fc0030cc2 0xc1bd86570d82 0x195a3fdc3270ff3) (w 0x19a232bc0030cb2 0xc03b86550d8a 0x1c00881b08cb3 0x7fc05485c68ffb))) (q (q (w 0x13ba3ffc55104a2 0x200e26988018336 0x1fc2402c3db0995 0x9042e347f18c06) (w 0x20260de8284900f 0x198603b86610ce1 0x175c14446718d3a 0x198a405c6030a2e)) (q (w 0x1dc02586670d86 0x78c0c88500901b 0x203e12085af0b52 0x9ba408c5370f61) (w 0x10a43d5481384be 0x205e0de8516902b 0x18ba40cc14f08bd 0x151c291481b8902)))) (q (q (q (w 0x98c138481d89be 0x208623c83fe903f 0xfe62f583f90a05 0x208e33486c50d41) (w 0x47a412c07706f6 0xab4394482782a2 0x93c0fe48298556 0x20b62a787509057)) (q (w 0x22a417c3eb0179 0x5a418c6dd0f6e 0xabc39f47918f22 0x61c0d84833855a) (w 0x20de2f58400906b 0x9ba41cc3e907fd 0xb4c15e483b84c2 0x20fe0d0826e907b))) (q (q (w 0x7f2420c2470115 0xa42421c2470396 0x524045484585aa 0x178c14c42318462) (w 0x72c42282d5108f 0x2126168808a908b 0x212e16c86090c81 0x2136269852f09e1)) (q (w 0x1dfa427c3350a05 0xaf2426c781109a 0x214e14a88518bba 0xb0a42ac3eb0801) (w 0x137c27f42c38c3a 0x216611b808a90af 0x22a42dc2c50579 0x6140ff485d8396))))) (q (q (q (q (w 0xb74045485f83fa 0x17ac1ff486185b6 0x2196171829490c7 0xaf4160814910b1) (w 0x18ca433c14510b3 0xb3c4244869890e 0x21ae12782fe9093 0xdea436c6090529)) (q (w 0x138c280486f8d42 0x21ce19a84fe90e3 0xaf243ac23b03f9 0x1df243bc10d05c2) (w 0x171243cc16f02e2 0x18ca43dc59b0492 0x18d243ec5cd0ba6 0xd622e4c6370b92))) (q (q (w 0x103a31ac35b012e 0x1574276463787be 0x134c277487f8ab6 0x194c34f837a9103) (w 0x2ac119808a8ca7 0x220e1ec808a8d3f 0x2216129824b0115 0x221e29085e50c81)) (q (w 0x1604444c4e109fd 0x2236124808a9117 0x22a447c1a30a01 0x1394290489181ba) (w 0xb4c32048938b22 0x6ac19e8502912b 0xcd42a28502912f 0xcec1fe489989be)))) (q (q (q (w 0x19b435d868e9137 0x227e1558812913b 0x5e412682af060d 0x99416682bc9143) (w 0x14cc0de81e29147 0x20263018808914b 0x223e26f8547111d 0x140a453c5cf09dd)) (q (w 0x197435248a98672 0x1a96356865d86f6 0x7d2356c19903d5 0x151c28048ab81e6) (w 0x10c402280f0915b 0x13c42ea83f4915f 0x22ce25280ea9163 0xfc245ac4d309d9))) (q (q (w 0x1a8c1bd48b787be 0x22e62fc876c8d47 0x140245dc5e904e9 0xaa413748bd8a86) (w 0x153c27f48bf8352 0xf7c1f948c18666 0x23160e782929187 0x1da463c4d30a29)) (q (w 0xd1c28c46698cd2 0x34430282869193 0x22d619088b49197 0x233606680c90cb1) (w 0xfca467c5d107e5 0x136c3fc48d188d2 0x177414948d389b2 0x235e2f7840091ab)))))) (q (q (q (q (q (w 0x187c45148d984e6 0x23761e6835c91b7 0xdea46fc25f04e9 0xaa413b46a78d4e) (w 0x238e224840491c3 0x2112411c82300ed 0x165c29048458546 0x32407648e58c0e)) (q (w 0x23a602b81fc91cf 0x208e1bd81351045 0x18ca34ac6c10d29 0x174c31348eb8c1e) (w 0xf94241840c91db 0x94402a81fc91df 0x23ce088812891e3 0x239247ac56b0419))) (q (q (w 0x93418448f789be 0x23ee1c5847e91f3 0xfc247ec3df0821 0xb4c18248ff8ba2) (w 0xf141df85c49203 0x160427085009207 0x191c2ee8644920b 0x191e02980ac8c8b)) (q (w 0x241e17482eb0115 0x1b5a420c24d1081 0x1912484c6cb0a82 0x2044396490b8932) (w 0xc5418b836c9023 0x150429a8738921b 0xb4c32248119022 0xb5c16a808a921f)))) (q (q (q (w 0x244e2c3881a9223 0x245616285870c61 0x171c1d685630719 0xb3418149178b8a) (w 0x37442e4919854a 0x171242ec2950526 0x106c1f8491b8b0e 0x56c182491d87be)) (q (w 0x15242cb85c4923f 0xd0e18a83429243 0x2122486c90d122d 0x245e16288eb0dce) (w 0x248e22884530579 0x22e2492c10d0249 0x17a415c48b98be6 0x165c44342b9857e))) (q (q (w 0x221e2a4876a857f 0x19b2493c40b0a31 0x227403b466d8d76 0x194c349489d8596) (w 0x24a62ce86408d27 0x19fa495c5430f01 0x58433fc6670d86 0xd54206492d80ee)) (q (w 0x19fc03b43558956 0x19342cb85be8cff 0x9ac47a8640925f 0x43415c82bd0bc6) (w 0xb4c125864d110a 0x123441249318c3a 0x178c15d4933891e 0x24de4988900926b))))) (q (q (q (q (w 0x24e612983db0b85 0x158c2b489350c81 0xeb42e149358c3e 0x15c082493b8742) (w 0xcc01a8290927b 0x6432b493f84ca 0x250629e877e8033 0xd437386090535)) (q (w 0x10cc37e49438066 0xa9418149458836 0x25261c0820c928f 0x163435086c50d6d) (w 0x187c15d437b86f6 0x252e30786268d43 0x8c24a6c5d709dd 0xc8427a42318156))) (q (q (w 0x25462348626929f 0x25424a9c1bd03cd 0x15cc4a849558c1e 0x195632a800292af) (w 0xa224acc5df0a09 0x19b403b495b81a2 0xf7c068840e8cdb 0x257e269851692bb)) (q (w 0x258616c864d060d 0x17a47ac23911e9 0xf142d0405f8062 0xd3e18b834e8b43) (w 0x126a1a8c31706a1 0xf0c24e449b8786 0x127e1e1849e893b 0x7621a0c3150681)))) (q (q (q (w 0xd40ea41d9806a 0x75e01a81d683ab 0x382071c03301c5 0xc402d40e18066) (w 0x166018805880b7 0xcfa02ec03100b9 0xf1434f433f862a 0xcae186832a8d3f)) (q (w 0x1242197c30d065d 0xeec24944918776 0x16361de858c8927 0xf3a196c30d0659) (w 0xef42c743cf876e 0x137618984dc8b1f 0x2202421c2a31085 0x155447848818a5e))) (q (q (w 0x214e132885291e3 0x200a4aec41d12b9 0x21c43348038a66 0x219e20d88c2810f) (w 0xdea469c31311a5 0x240c486437b877a 0x2176153885c9207 0xa1aac41f06a9)) (q (w 0x19ac03b40038cb6 0x199e33380768cb7 0x137203bc66f00ed 0x1b0c33344dd8d6a) (w 0x19ae36286728ccf 0x21ba32ac6c50ca9 0x1b1426e466f8d8a 0x19ce360869889bb))))))) (q (q (q (q (q (q (w 0x1a6a001c6bb0005 0x1acc03b46998d66 0x19ee348867a80ef 0x1a22342c6910d09) (w 0xc6c00b46898d22 0xc5618a80168637 0x5a18cc319002d 0xc5c00b430b8616)) (q (w 0xe1e1c38016862f 0x5a348c78b002d 0x1e1c00b469b8f1a 0x1ad639580168d67) (w 0x5a35dc7a5002d 0x1c4400b46c18f3a 0x1b163d080168d87 0x5a388c795002d))) (q (q (w 0x1dc400b472b8e86 0x1d6e3ad80168e87 0x5a37ac6f5002d 0x4c1c640178f32) (w 0x2e005838c8027 0xe3200ac0150719 0xc3c1a4438d8daa 0xd2e187834a8693)) (q (w 0xd221a6c30f0699 0xee41a543498772 0xd361dc834c8697 0xd3a34dc6db0d35) (w 0xf041a8434f8782 0xc2e369830a86a3 0x1a4218bc037062d 0x1b6c1c646918db2)))) (q (q (q (w 0x1ace36b86b2871b 0x1aea35ac6cb0d69 0x1b8c36046bb8dce 0x1b0e36486c28d83) (w 0x1c42362c6e50d89 0x1b743c846c98dbe 0x1b6e366872a8dab 0x1d6a36ec6d10e85)) (q (w 0x1b1c37a47118d9e 0x5e37080168d8f 0x21a370c60512b9 0x193449b40878102) (w 0x1cae18a84028deb 0x1b523a1c5ef04d6 0x4741c3475b8026 0x14942ef85288ee3))) (q (q (w 0x14a62f784028a4b 0x10023c3c0e301f5 0x43415c478b8bce 0x21423c6c8490116) (w 0x187441e47918bc6 0x1e6630e82ba8f2b 0x1e7631087710579 0x1e861d683a90805)) (q (w 0x228a3d2c3ab0805 0xb0a428c1150c42 0x17c2161c26505c6 0x10d437b486f89c2) (w 0x10e43d6490d886e 0x1bf249bc90d0dfe 0x1bda4aec4250872 0x1eca40ac95d102a))))) (q (q (q (q (w 0x117a4aec7050872 0x10a437f445f8c42 0x1bba4b1c7eb0faa 0x1b224b2c767086e) (w 0x1efa4b3c6c70852 0xaf24b4c7a7086a 0x11f408880130c3e 0x1be24b5c26d1246)) (q (w 0x19624b6c7bf086e 0xffa185c30b0d22 0x2e407146918bce 0x14f439a40e3829a) (w 0x1674290496f8fba 0x66c0f549718c0e 0x14041d4833e92e7 0x19c41a649758a06))) (q (q (w 0x64c0f346718772 0xc8c1fb4977836a 0x25e60da88cc8647 0x1b8416284810c85) (w 0x1ac4248497b9196 0x25e60dc897892fb 0x1b0a3adc0150eb5 0x1b724bfc0150026)) (q (w 0x260600a80130016 0x54009800b0db5 0x26161f183f29307 0x261e1f180c9016d) (w 0x262601f815f01e1 0x262e242848b1049 0xd2a4c6c1890be1 0x21a24c7c65b0ce6)))) (q (q (q (w 0xf244c548698bfa 0xc842784991879a 0x265612e826e9327 0x5400580130e21) (w 0x1d244c149978ec2 0xf3c32986a89307 0xd142c385208ca7 0x25fe005897e9333)) (q (w 0x26024cdc52b0f89 0x31c14d49818eee 0x2c3ad499d8366 0x13440d985228eb7) (w 0x13fa4cfc4ef03c6 0xfca4d0c3330a8a 0x22124d1c3e108c6 0x4c35a49a585ae))) (q (q (w 0x269e397800b002a 0x26a61de83bb0c5d 0x18ca33fc67f02c5 0x113209bc135026e) (w 0x26ae1f08463090a 0xfd2248c6af0921 0x7aa357c311061a 0x17c2012c03b004a)) (q (w 0x3c24d6c3190636 0x97415a49af8076 0x9c24d8c27504ee 0x14624d9c25d053a) (w 0x118c25649b589b6 0x26de02281e688c7 0x26e60f1801d03d1 0x9ba4ddc13d01d5)))))) (q (q (q (q (q (w 0x13ba4dec25d053a 0xb1c33449bf832a 0x17e439e49c18592 0x27161ea84ca9387) (w 0x7aa4e3c5f70c6d 0x1edc3ad49c9848a 0xa7416c82928eb7 0x78a4e5c60904ba)) (q (w 0x1ab24e6c193036a 0x1ab64e686570076 0xa7418489a50605 0x137c2a28500934b) (w 0x26fe26b89be939b 0x3c41fb803b0659 0x1abc4d18693115e 0xc4418683f0865b))) (q (q (w 0x1a4e131871087ef 0xede1db83bb0955 0x21b2357c04506b9 0x1a94237486d85b2) (w 0x1a9621c87a888df 0x3ba4d1c04506b5 0x20924e7c15d019a 0xf841f849d18f46)) (q (w 0xca40ce88b093a7 0x275611588249163 0x182c27381d10a45 0x1c3c41249d78a92) (w 0x1a8c26b865693b3 0x27762ea851893b7 0x277e114822303c5 0x1fea4f0c3e30bb5)))) (q (q (q (w 0x135440047fb937e 0x17cc48985bc93c7 0x2796034812e9227 0x4ba4f3c3610b79) (w 0x39c25649e98756 0x17f424388d1081e 0x176a4f5c46907be 0x107446149ed8aba)) (q (w 0x13b42ea83f09187 0x8f611e81d493df 0x18ba4f8c57d1001 0x26662fe840d1332) (w 0x27ce2fe84870c5d 0x27d619a88370a05 0x19524fbc0d10515 0x19624fcc25904b6))) (q (q (w 0xc524fdc0cf0196 0x63a4fec26704d2 0xf9c3fc49ff8416 0x15dc4f14a0187ca) (w 0xa540e9889093c7 0x224615289110526 0x1a42501c5d30c61 0x22323c5c78b074e)) (q (w 0x62c106425184a2 0x9b408882bc911b 0x223611a888c940b 0x281e32a86970691) (w 0xc09e867901ad 0xc52504c289050a 0x98c1308505067a 0xd7a505c2750bda))))) (q (q (q (q (w 0x6a44704a0d808a 0x28462f783fe941f 0x23e2509c1bd12b5 0xd1c28a48f982e6) (w 0x285e017833e942b 0x168250cc3450825 0x8ce2e385bd0466 0x108c46585d9081d)) (q (w 0xcdc2004a1b81a2 0x287e30b862e943b 0x1452510c4e50be1 0x185c4124a238baa) (w 0x289e1ef840c944b 0x13fa512c6151449 0xd8c07e4a17942e 0x28a60c8827486c7))) (q (q (w 0x100a515c5cf0c4d 0xcd42024a2d863a 0x28c623083fe945f 0x28ce24484831049) (w 0x195251ac44b06f5 0x3b451bc0bf0182 0x3441a388fc9473 0x6543fc4a3b8c06)) (q (w 0x176420841958aea 0x28fe4fc8668947b 0x10b621684690959 0xd1c20885d90511) (w 0x290630180d1084e 0x1962516c4611459 0x3ba32cc1b9036a 0xd1c2064a4382ba)))) (q (q (q (w 0x291e4ee840c948b 0x292604b8093095d 0x181c31f81570c81 0x150c47b4a4b8b2e) (w 0x2484525888291ef 0x24860b2808a9107 0x29362c884e50a45 0x293e12782a903ed)) (q (w 0x1902490c1731241 0x212a2cfc59f05b6 0x182c448484b8b26 0x167e303859e9123) (w 0x244404580dd0531 0xa66157824d048e 0x13b24edc4d513b5 0xc02528c3f50baa))) (q (q (w 0x189a529c64d05b2 0xaac13848cf919e 0x20ea52bc26314ab 0x182c0eb483b834a) (w 0x211c1484a5983aa 0x1c5e38b897e8523 0x211e0fb80a703f5 0x190a4bfc267062d)) (q (w 0x101252dc4950c36 0xd942954a5d887e 0x53407043658a46 0x297e02a81fe829b) (w 0x18fa530c41d0ef5 0x1b72531c3c50786 0x122c3194a6584c6 0x299e2ff89c10cd2)))))))) (q (q (q (q (q (q (q (w 0x29a616d859b0c81 0x832535c2cd0601 0x23d43244a6d846e 0x20fe130883e94df) (w 0x29c60d081a70d75 0x532539c3a90b8d 0x277420840b98172 0x7dc01381fc829b)) (q (w 0x72c174829293bb 0xcc01a829694eb 0xffc1d3834094ef 0x69c18c43a78802) (w 0x17bc1394a798342 0x127253dc3eb14f2 0x29f6320863f02ae 0xa4a53fc60f0c5d))) (q (q (w 0x232214bc29702a6 0x148a464c53109a6 0x24820e4c4e70392 0x2a061808303048e) (w 0x9940e582df0525 0x1f402d88429507 0xd3e01b834e80b7 0x91c02d802703ed)) (q (w 0x244202dc8430396 0x22220fbca8111f2 0x13fa444c3350aa6 0x99414948f98aa6) (w 0x177c2804a81859a 0x288e5118410950b 0xe2c3ce8a6d0581 0x4741368011000e)))) (q (q (q (w 0xb040c3820c800f 0x4c35d411d859e 0x9ca3cec7c9002a 0x14c44c94a6d834e) (w 0xec51f499389a6 0x2c3ce4a3f807e 0x44435d479d8f92 0xd4601b8350950f)) (q (w 0x21a4b8c4e512e1 0x106c4e3408780f6 0x23062c188c0938f 0x26aa4d0c4df1341) (w 0x9ac4ff49ab8c2e 0x22f626f88bc93ff 0x29a253ac60914e9 0x14c445a4a698c9a))) (q (q (w 0x1e31080068a63 0x261a3a1c26d0e85 0x181c15f48b584b6 0x261e20c8a3a857f) (w 0x276202dc2a300b5 0x1f1c4e849d98e2a 0x28061888a0093a3 0x288a0fbc2a303ed)) (q (w 0xeec4c54a238c02 0x24ce1dd89329317 0x286a4fbc60513ed 0x18143f64a1b8c0a) (w 0x28ce1dd8a328fdb 0x27aa4c8c3bb1321 0xf1429249eb882e 0xdc2924a3b8782))))) (q (q (q (q (w 0x13a44ff4a89806a 0x1e006800693ff 0x20da45ac0bf1169 0x13fa41bc335087e) (w 0x45422f4a8b8bd6 0x25ce29f8972951b 0xa52547c87d1011 0x14cc4f84a91854a)) (q (w 0x2a5613082709527 0x1d8a54bc4611295 0x18c0974a9992a2 0x15a4350406382e6) (w 0x179c2018a988d43 0x200c44388e29533 0x254439385c50ec6 0x221e3b382a905fa))) (q (q (w 0x2a6415d88f504e2 0x2a663b3825f0012 0x193454dc49d0c89 0x183c15d876d11ea) (w 0x5dc4428a990c1a 0x1da4097816502de 0x160c1d480670746 0x21243508573132e)) (q (w 0x1d84367800900c6 0xaf254cc73d04be 0x2a6454ec621022a 0x1cf412f80631092) (w 0x265a54cc6cf0ec2 0x265a54fc47d08ea 0x1c42550c47308f6 0x2a8e50282bb0416)))) (q (q (q (w 0x2a9642482090571 0x1d72553c5e50c85 0x14b418e8367141a 0x21a43b24367878e) (w 0xb143b3876d0c1e 0x4940158068941b 0x2aa6177814f04ee 0x282a555c4791419)) (q (w 0x97c30f8aa3035a 0x252c2b9857d0ed2 0x1cf423086cf1556 0x2182505c76d153e) (w 0x2aae184830304a6 0x1b3c3b086f51415 0x5cc0918aa49417 0x1b3c3b08a0b1242))) (q (q (w 0x82415d4123953e 0x2a7e30f8a0b859e 0x189a35ec0770d79 0x237c0d687690afa) (w 0x3ba556c73d08c2 0x18ba557c15f007e 0x208a558c6330456 0x208e256863302be)) (q (w 0x1d92349c2610d25 0x9c415586ef13d6 0x1d8c39e8aad0d26 0x2ace3b3860f0246) (w 0x24c636787611261 0x1914227893b08fd 0x193418289210b36 0x2acc3b6893105a6)))))) (q (q (q (q (q (w 0x48e09186cf0ec2 0x5dc36787610de9 0x24e442449318246 0x252c2b986310b0e) (w 0x24c43b688b90c1e 0x1b3c3b08305058a 0x48c0bb865108c2 0x2ab403489249263)) (q (w 0x1d84367888504a6 0x48c0bb847b1262 0x242a492c76d0c1e 0x94c55489250b26) (w 0x5dc5508931110a 0x1cf4091865108f6 0x1912091c6cf0ec2 0x4a2485c64d0b26))) (q (q (w 0x24c60918925821a 0xaec2f68a990ae1 0x1654424861f0412 0x1d84367808b0246) (w 0x24e408a89969273 0x1a449881230252 0x237a498c123025e 0x1cf43b48939834a)) (q (w 0x100c3b189510afa 0x194415d87670bce 0x183c182826b040a 0x1db4442808b0e22) (w 0x1bd4424810d0222 0xeac09486cf0ec2 0x24c4091812f00ce 0xc842178a508e23)))) (q (q (q (w 0xb1447549318a76 0x201418284811277 0x1db2402c2530ca2 0x187c5514a518dea) (w 0x1a4c5068115132e 0x4bc03286290e7a 0x1c4409180630252 0x1a4c45c88048d27)) (q (w 0x294431487110246 0x1cf2349c6cf0ec2 0x2016350871184be 0x14bc2e285990ed5) (w 0x16644434a0d8a5a 0x27c444085cf0ed6 0x1cf415487270336 0x9c2443c2fd141a))) (q (q (w 0x1da44438a0d84be 0x15cc1d483a30b06 0x5dc40289970246 0x24840b2888502de) (w 0x45436787610d26 0x153c54548058e7a 0x1cf2443c40311c6 0x3645574a51941a)) (q (w 0x2fc245898b0cf2 0xcb4411865d13d6 0x15f42bf85791356 0x11a44a5860f0be6) (w 0x19e62cd8a9a865b 0xd9c202836b11c5 0x259437785c30b7e 0x161c4f9876486cf))))) (q (q (q (q (w 0x1c9c196876306ce 0x1d644b2873d0552 0x1d9c377815b0ebe 0x5bc0838885043e) (w 0x45433c876d0c1e 0x5dc36787611242 0x1a4c52882fd02ca 0x16fa083c123100a)) (q (w 0x29a2196c5c50746 0x1c4442c436b8c3a 0xd9a1d1c6cf0ec2 0x170a1b3c7630f42) (w 0x25440968573074a 0x1cf4154872706ce 0x179c3068621132e 0x5bc09182fd0746))) (q (q (w 0x5cc55281770ece 0x221415c820511ea 0x1a4c490810702ca 0x41e52886cf0ec2) (w 0x41a091c5e914d1 0x1d8434981731092 0xb3c15c41078d9e 0xe8e169879886cf)) (q (w 0x28ac277819104ed 0x1a4e05f89848cf3 0x23ea388c0c11161 0x28403447598702) (w 0x10323ccc129025a 0x146428d85d50c5a 0xd1c30284251012 0x2372402c539037a)))) (q (q (q (w 0x183c43448238086 0x175c2e582849163 0xf7c06884108b97 0x8a411181e491bb) (w 0x1cc429e87ce83cb 0xa2c2e6828291f7 0xa5c541808a8507 0xdf40b787168517)) (q (w 0x298a14bc383070a 0x9d43a445cd8c0e 0x96c064828892cb 0xf0c1e2890e930b) (w 0x1c5c0bb84ca921f 0xf0c1be862708c2 0x183c1c18385077e 0xbb631482ec8787))) (q (q (w 0x22024d5c2a904e1 0xa7c4ca4a518322 0xa7c12e8270932b 0x15440d48a4e94c7) (w 0x16145078748949f 0x1cbc3bb838506fa 0x2a6e05882889533 0x2592487c64d121d)) (q (w 0x1d2412f81e30322 0x1d22550c537037a 0x2a843b08aa39366 0x178c0c289649543) (w 0x137c51d852114b2 0x17141208aa10f8a 0xf0404483bf078a 0xbf44f2408983b6))))))) (q (q (q (q (q (q (w 0x97c13a8271035a 0x189c23087490e2e 0xe0c03f838506fa 0x1f2203fc60f0112) (w 0x15cc3bb807f121e 0xe141be85851532 0xe141be858480ff 0xa041ab81e68113)) (q (w 0x121c434840f081a 0x25a42e785d50f76 0x152440084f50f4e 0x14b43df88810f8a) (w 0x25ca1c1c5f90336 0x97c4b24385808a 0x1fc04484f90e92 0xb1414b82fe80ff))) (q (q (w 0x1eec044c60f10d2 0x13e65518776852f 0x227c3d380450df1 0x66c3e087490a9e) (w 0x14b40f181e90322 0x15f41c149658482 0x6f43e285430f82 0xe0e48787c912ca)) (q (w 0x1be414bc2ab052d 0x13444f849e5808a 0x28ee1e083c50a56 0x196c1f380190681) (w 0x1edc557840f0802 0x11244f5848701a2 0x273c51d85e10f76 0xdf44f282970df2)))) (q (q (q (w 0x1d842fc8789076a 0x1e9c3e0890f0f92 0x15243a484a112d2 0x6f40dc87c50a86) (w 0x14b41c181b3036a 0x1ddc27c87610942 0x22615580888033 0x1d2214bc4090a31)) (q (w 0xe0c48787c90112 0x2832044c7770942 0x2243dd437d8556 0x3b2044c4f90ec2) (w 0x28fc4fc81e70042 0x2abc16382c914ce 0x1e241da82890506 0xed62be88808707))) (q (q (w 0x25b41c180d10f75 0x183c00c80890df2 0x1ddc296890f0f92 0x128427c87610bf2) (w 0x1f140de89648033 0x1f22044c7610a86 0x22943e285cd0786 0x2243e0857d0336)) (q (w 0x22612086510ec2 0xf140d981bd1335 0x25942ee85e50782 0x19442e187610112) (w 0xf1427c80190f7e 0x663bb807f077e 0x238441f81a70d35 0x1ddc3a482a9103e))))) (q (q (q (q (w 0x9c200cc0190e5e 0x9d2044c25f0542 0x6f4141438384ba 0x281414680bc8783) (w 0x61c13a428d8222 0x28343a443c3841a 0x16f42e0877705f6 0xf141df807f0032)) (q (w 0x1fe06384128033 0xc621dfc18b03a9 0xf160d281ad07d6 0xaf227cc0b90521) (w 0xbcc409411d823a 0x1a6e18e84f48b9b 0x1a7237cc1a704ed 0x19cc1a4472f8cbe))) (q (q (w 0x12b41c984ae8e93 0x1d861a2835a8727 0x17c23bbc175025d 0x1194337445788ae) (w 0x1e9e00c87f48f13 0x2122045c0190115 0x6442c47b78032 0x1efe00c88848f77)) (q (w 0x245a3e0c01910b9 0x6437a47c58032 0x1f2600c88608deb 0x8c23fac019120d) (w 0x6448842318032 0x5600c80149027 0x25aa3c6c0190f19 0x6400948498032)))) (q (q (q (w 0x2e00c800a8027 0x94242cc0191349 0x6444842518032 0x218600c892090bb) (w 0x7da441c0191105 0x6414c41f78032 0x221600c8aaa8533 0xa2a420c0191081)) (q (w 0x112c24940198032 0x165c291428b8962 0x9041e385c69123 0x241e0c281d4914b) (w 0xa42487c0b90579 0x49a488c1b3058a 0x4f4077491788c2 0x259613285f09243))) (q (q (w 0x25924b4c0150d65 0x99443249658c3a 0x25ae27185f090cb 0x4c00a800b0d89) (w 0x4c00a831492db 0xcf419d838d1337 0x27961e784aa934b 0x1eba51dc00b035d)) (q (w 0x5a52cc5410a7a 0x2a66009800b002a 0x2c00980150d91 0x25fe134897e9543) (w 0x25fa551c9a50a05 0x17b40e7852713ba 0x2776083870a92ff 0x2a962ce84e50a55)))))) (q (q (q (q (q (w 0x1a92554c5970a49 0x17fc3ab46a58866 0x12743244aab8f06 0x1360268104955b) (w 0xb142c384810c89 0x29dc3fa87c09567 0x2ad60e885268feb 0x1b0255bc4751349)) (q (w 0x2ae60058013002a 0x22a55dc0130d8d 0x281255ec17902d2 0x18644944abf8c3a) (w 0xa660e782989253 0x2b0630c861b0029 0x2aee00580151575 0x1f2a032c065025d))) (q (q (w 0x2ad2561c7d30bfa 0xb7c14d4ab589ce 0x22a562c60b03a6 0x2a32562cac510ee) (w 0xdec3174a8d87d2 0x9c02e4ac79562 0x1ec0a480fb00bb 0x263e1dc898e9593)) (q (w 0x1a1a565c487144d 0x22439f46998d32 0x6940d686dc959b 0xaec11a81d6959f) (w 0x62c15d4ad18536 0xd1c389418b8536 0x62e0c58ad095a7 0x176a340c68102c1)))) (q (q (q (w 0x1032568c9f30a1e 0xc443c98ad5890e 0x29240f54ad7861e 0x2b6e04d892c95b3) (w 0x2ac425684ab026e 0x6b40d2801695bb 0x1cae18c872a95bf 0x175431989110a31)) (q (w 0x1dea488c40d0ba2 0x69c3644ae1890e 0x69c36a4ae38342 0x1b72572c2770342) (w 0x5a573c1a1034e 0x1462574c1a1034e 0x2c42084aeb8306 0x6144d64aed87ce))) (q (q (w 0x118e242846295df 0x2bc62e083c70961 0x62a579c5731005 0xcdc52e418b84ca) (w 0x2bde04e84ae95eb 0xdb257cc487081d 0x2a4a57dc3350a9e 0x91456c4a9389a6)) (q (w 0x2bf652481e895b3 0x14d41a3807f1221 0x24461ee83fe80ff 0xdc2080c0310201) (w 0x2bfe02b83350aa6 0x1f92580c4691239 0xbc20049939326 0x2b3c13a4b03874e))))) (q (q (q (q (w 0x6b40d286b4959f 0x28142f380bc8d6b 0x18ac28b4b058222 0x1dfc2698b078bb6) (w 0x9f412f8b05159e 0xf7c5478637058a 0x1ca43bc81bd0a6e 0xac407b84150eae)) (q (w 0x1e043bd8487159a 0x2c2e19484f09613 0x2c362c381b30a49 0x185414281b90b19) (w 0x121c434887d0b92 0x2bde04c8af6961f 0x2c140f48acf1281 0x263c5248af704be))) (q (q (w 0x2c3c16282c70502 0x3541a586730d72 0xd4c24386371596 0x1ca43bc84430ef6) (w 0xac458485090eae 0xac607b8415159a 0x2a3c1e085cb124d 0x8f231bc1bd0a6e)) (q (w 0x8f62938521030a 0x1df2493c39b09e9 0x19d406142b18562 0x1cbc1a540c38006) (w 0x12b456d84aa8e5f 0x2b6e506873e9283 0xb41a042b18562 0x2c3e4d284029613)))) (q (q (q (w 0x1dfc56c89e31049 0x3dc0c88b05159e 0x1cfc12f827104ea 0xb14164846b08ca) (w 0x183c4588ab115ba 0x1dec3b984870a82 0x1dd43b787570e52 0x10fc20a8acd01ca)) (q (w 0x3de386877d0562 0x9d40d281ad0d89 0x6760ce8b0a8563 0x250256ccae111d5) (w 0x1dd4072846915c2 0xb1c16487790856 0x2506566875715b2 0x19824afc1bd12bd))) (q (q (w 0x16341bd86bf0796 0x2b3c01788348797 0x97c50282750576 0x118434884050e7e) (w 0x10844588add058a 0x394307877b090e 0x1c343ba894101ee 0x14e41a38a4681ef)) (q (w 0x2c0c13b441f883e 0x3de07b877c8d7f 0x7ec29380390ec1 0x207c37c86dc8073) (w 0x7ee419873f107e 0x231a37cc81f15c9 0x7ec07b47618a5e 0x20d6131827281ef))))))))) (q (q (q (q (q (q (q (q (w 0x231e40f8ae904ed 0x19624a0c6970695 0x250447e4a478086 0x22641e284009283) (w 0x29c413b43c5866a 0x6b413b4a71903e 0x2c3a56cc6bb159b 0x2b762f386210c3e)) (q (w 0x249a07bc0f70f05 0x19940254927872e 0x2924077404b8caa 0x2b962c385c095c3) (w 0x19844c586ab13c9 0x168611c85a08d57 0xc4c18684f30f35 0x279612f82ba89e7))) (q (q (w 0x23d4106822d0b81 0x2c2e15a8a0c9607 0x12c2587c1b9147d 0x15ec3134b11872a) (w 0x15d62ba86269627 0x2c56022854103d5 0xcfa4d7c0c1135d 0x15741bd433f805a)) (q (w 0x2c6646f874e962f 0x2312438c1a510e1 0x6a435a48c58c16 0xf7c20c8a448d6b) (w 0xc3c18985148833 0x2c7640f86b49637 0x4120c4c1890635 0x297c0454b1f80a6)))) (q (q (q (w 0x7a252fc55504a2 0x9042df4b21808a 0x4c00589689647 0x2c4e2368b1292d3) (w 0xefa4cec99d01dd 0xeac5844235846a 0x2ad63058ab4877f 0x24a2552c6071549)) (q (w 0x182443249298c0e 0x2596304896490cb 0x2872464c6011191 0x99443b4a1d887e) (w 0x1066300841890ef 0x25fa442c64d1109 0x182c14c497f8bc6 0x1fd615387f48533))) (q (q (w 0x2b2a582c26d1609 0x14cc4af4acb8bfa 0x6653b80188a67 0x276a0a9c1531591) (w 0x33c52143138626 0xa36134828c819f 0x107a4afc2651589 0x17f431b441f8c02)) (q (w 0xf2e1de83ca8c6f 0x1fd21dbc3b70d55 0x105c56546ab8c12 0x14ce30185328feb) (w 0x33a00cc2650031 0x14ec4a740cf8846 0x11361f0844c8847 0x4ec09c887d050d))))) (q (q (q (q (w 0x4dc2e982868c07 0x544d641338266 0xfc4c742878016 0x107447e80ef008a) (w 0x17fc50188ca935b 0x280e086812a93b7 0x1eba521c57b09d9 0xe9a53bc5350a5e)) (q (w 0x291a027c057009e 0xbc18a43a7807a 0x22f427f8ab5148f 0xa0a55ac4df0a86) (w 0x2b1606889db161a 0x103a564c3bf025d 0x28f44654acb87ca 0x18842f84a3d81a2))) (q (q (w 0x2c362c184fe9613 0x2c962bf85790d4d 0x141a593c47d0805 0x15a41604b298b06) (w 0xb6016812e9657 0xfac0c5887701c1 0x9c4fa40e18bce 0xdc41b680a900b2)) (q (w 0x121c50d4027866a 0x19bc2488ac680b3 0x1436340a99352 0x15542e24371801a) (w 0x2cb650686ec8923 0x2ca24e9c46713a5 0x2b943174b298666 0x2cbe10582ba95cb)))) (q (q (q (w 0xcfa50bca170a01 0x1204563433f8756 0x13c40ca84ec9663 0x2caa0cac9d30626) (w 0x68413a4b2b8c3e 0x2cd60e3818e9667 0x1b824d4c60f1351 0x119c2264b378902)) (q (w 0x15ac446444d8c26 0x11ec032808a8ad7 0x2ce60d6827480cb 0x82c00a87a700c9) (w 0x11644134065840a 0x209e2fb8a268f4f 0x26ea513c5970c91 0x116424e49bb826a))) (q (q (w 0x66c0f14b3b82a2 0xe340098286967b 0x5440a58916850f 0x245e240849d095a) (w 0x2cfe4e284470991 0x2d062c1854f0b79 0xa1a5a1c2e30525 0x120420c4b458b26)) (q (w 0x2d2602a836e968f 0x23f251ec6051479 0xb8c15a4b4b8696 0x2d3e51584ee969b) (w 0xb9415d82390c91 0x4b4050812896a3 0x11ec239838c8143 0xb9410682c0825b)))))) (q (q (q (q (q (w 0x11f423a8a9896a7 0x2d5e2f0840296ab 0xffa586c9a51619 0x4a255bc401156e) (w 0x10404f4b59822a 0x9a444b838696b7 0xc442084b5d8bda 0x1af42c74311861e)) (q (w 0x4d449043bd877a 0x97414e82928b1f 0xd1c29a85188d7b 0x10f408249218bee) (w 0x288630c8a2096bf 0x22640d281ad062d 0x2d8e227840296c3 0x2d16324847d1689))) (q (q (w 0x2d124c6cac11319 0x18241718ac188ea 0x11d423c849d04ba 0xa6c0158aee968b) (w 0x5440aa8125105e 0x2041758ac10296 0x9d4304861d168a 0x14bc36042eb84ba)) (q (w 0xa7c53646c18d8a 0x12745374a6d84ba 0xb8c15d8877030e 0xfa41c1860904ba) (w 0x6c413a43838bce 0x112419b829f04ba 0xe0c175840307fe 0x263413a4a6f8542)))) (q (q (q (w 0x1124198825d14de 0xe0c175840307fe 0x6221c1c6090542 0x25945028943005e) (w 0x18a4171861d11be 0xbe175840304ba 0x1ca437883850ee5 0xac3bb41898efe)) (q (w 0x19405c872b12be 0x2a74017894301c2 0xaec15e8a0510ee 0xe0c171861d11be) (w 0xbac304825d0c52 0xc62032c2a1053e 0x2ce44a180e1834a 0x187446f8a05005e))) (q (q (w 0x19412e862905c6 0x19621d83fe805f 0x9c2070c1ad01c1 0x14aa175c25d005e) (w 0x66c39443838b2e 0xcc08043858efe 0xe0e30383828203 0x1874502811116a5)) (q (w 0x2d405985da8e57 0x3ac077801b018a 0x2d629f89f08167 0x103c20680d5131d) (w 0x1034069872e8eef 0x1cbe20d83df138e 0x19cc069834b0821 0x1cbc24686a30ff2))))) (q (q (q (q (w 0x1612397c41b07be 0xaf243bc37f0716 0x1794270820d046e 0x22463038890846f) (w 0x2d0a4a1c7b70d41 0x13e43c8495f8c12 0x2596243841289f3 0x17124c6c61f0be1)) (q (w 0x18442ba4a6f87b2 0x2aae55580f68aeb 0x2b0640f883b0db9 0x104a577c4870dc1) (w 0x34451e8a231566 0xa241158a3e9567 0x2d0e0de83c10a66 0xc8a590c5391641))) (q (q (w 0x28e434b43238182 0x5044c7834b007e 0x232c0da81bd0372 0xf7c20886e10512) (w 0x2ce45604a3981a2 0x1e0426f8890968b 0x100a5a9c1b3037a 0xad456d4a97952e)) (q (w 0x1dfa56dc0e503b6 0x2d9639487811006 0x266e19b83311335 0xa24142813d01ad) (w 0xc040bc87b681af 0xf41ae4b678612 0x209433483c90caa 0x25fc462403d9046)))) (q (q (q (w 0x6643fc48c58a96 0x137c456497f8326 0x2da620d8826915b 0x28825b5c4210ef5) (w 0x28a44264b6d8c0e 0x172c1e489d4909b 0x23bc1ac851b0912 0xd1c20f89211046)) (q (w 0x6f442683350ee6 0x97c5b687810a6e 0x11d418e89810ab2 0x1dbc1ff840108fa) (w 0x1cfc17587570eea 0x208e3bd85f716d6 0xa2411580d30079 0x175c26d84d90b96))) (q (q (w 0x2484477851b0912 0x17dc0de8347083e 0x137c564403d8a82 0x100c50685f101f2) (w 0x181c21f84750c36 0xeac07c812e883f 0x213623e8403141a 0x29f411a85b70ae1)) (q (w 0x13942ce8971154a 0x15c630389810c32 0x98407c802d0db9 0x107c2018a0d04c6) (w 0x1e04426857108ea 0x10fc3b9834f007a 0x3dc17587571046 0x1dd43b7877b0bee))))))) (q (q (q (q (q (q (w 0x2dac39f84a103b6 0x19c0c281b0883f 0x9d4567812f0706 0x17bc2f580f908fa) (w 0xfa42b88a0d07d6 0x17dc07b82eb069e 0x13d2033c4a10ef6 0x1dfc1c280f98afa)) (q (w 0x19c202831d0676 0xf43c0857108fa 0x1dbc3b9834f0a82 0x1d5c1f481db0eea) (w 0x1cfc25080f705d6 0x107c3bd85f716d6 0x14f42be8b4e80cf 0x1b441e2877f070a))) (q (q (w 0x19c21f873f03b6 0x2a4c567877e8707 0x297423083830f02 0x107c03383eb0bde) (w 0x14f407c43838e7e 0xc7419a877f070a 0x19e0ed80670706 0x1a5c3c1834b15a9)) (q (w 0x9c433782b5005e 0x13d45a7839708ca 0x14f4549857d13c6 0x1dd43b7877f070a) (w 0x17dc1ee85ef0e7e 0x76c0338b6b0ef6 0x17bc39f8353159e 0x17bc56740f987d6)))) (q (q (q (w 0x249c3c4438387d6 0x9141218b4f0cd2 0x6241c2857d13c6 0x11406783830efe) (w 0x1dec07c87730a82 0x1bc439f87750ede 0x13d2067c1db00ce 0xe142be8b4f145a)) (q (w 0x2b7414640f98efe 0xbc3c1894b08c2 0x6b436e8ac1056a 0x2c52017c9b1034a) (w 0xbc4d88191042a 0x33c2a086f101f2 0x1dcc0ed873f00ce 0x6262a78872805f))) (q (q (w 0xbac56d43838ae6 0x13841c1894b0f06 0x118423e84751302 0x1bc439f83350806) (w 0x1dfc29e80f8883f 0x19c067802f083e 0x28b44a5402f83b6 0xc840ca406789ea)) (q (w 0x2740f540cf9626 0x3e60af803f0962 0x107e10a82171629 0x24ac5a945718de2) (w 0x78c3ab8aab037a 0x128410a82170112 0x15c42a0857d0efe 0x1d643cc45718e7e))))) (q (q (q (q (w 0x2ce439581110702 0x22412f8aab159e 0x21c401784a10b3b 0x1cfc2b887730a9e) (w 0x19a62b9857d0efe 0x13fc54585e50519 0xad43bd891d063a 0x97c59c8b450dba)) (q (w 0x1dcc2a788710cd2 0x15cc2be877f0ae2 0x1de4234873f03b6 0x2d3455f428d805e) (w 0x15c612f8acf168a 0x15c43bf853d0ff5 0x233c34983f10182 0x25442e886110c26))) (q (q (w 0x1dbc378894b0f06 0x10ac39f81db0eea 0xa34017877908d2 0x19a651589f08ae3) (w 0x11a4146872b8a7a 0x1672146c02f0ef2 0x1dfc12f8275034a 0x12840178571051a)) (q (w 0xd1c559402f8e7e 0x2cca146c5f50a6a 0x160c005457184c2 0x187c4b6459d8b02) (w 0x1e2646087598c42 0xc2418182d71081 0x208e4d987808ff7 0xc02116c22d0419)))) (q (q (q (w 0xb4c3f3484d8496 0x177c553492b8c1e 0x275604c867e92e3 0xaac38184290fb1) (w 0x15cc4a54a2d941a 0x3ba555c461154f 0x19b451f868302c6 0x1edc3f3808d091e)) (q (w 0xa0c3f681b905a6 0x1f0c3cf86e51196 0x128439c82c501a2 0xaf430f83c282c7) (w 0x94c3df878d021a 0x1b940bb83050496 0x97c15481630ca2 0xaac38187d9145a))) (q (q (w 0x1c8450688230ed6 0x24d4491896c82c7 0x252c49587e704be 0x1a0e2b984610c4e) (w 0x24ac12f8a9d0e41 0x20f2491c5730c4e 0x21da41ec25f022a 0x100c12f827509fa)) (q (w 0x248c23487d107d2 0x25b434181630fbe 0x24ac49a87e690ef 0x248e2b986271296) (w 0x87249ac25f0745 0x8941218a2d80c2 0x644533812f0c62 0x237c0468173058a)))))) (q (q (q (q (q (w 0x183c12f89430576 0x119433789350fce 0x15a4390892308d6 0x1a0c43b85590ace) (w 0x1ce43e1879f0dca 0x17e40b187df0552 0x15cc411876b141a 0x1f640688af8844b)) (q (w 0x25443e887a107ba 0x58c3ef84370c1e 0x28342fc82ab0e06 0x15a62b988230ed6) (w 0x17842f3849d16a1 0x1e84294816510c2 0x11a43e88721025e 0xdfc0b187df0dca))) (q (q (w 0x1f9c1d483b1075a 0xac43f145698ad2 0xaa439c8a050e56 0x189c12f892b0c1a) (w 0x1c842b98a0d0ad2 0x3e43294225844a 0x10dc2bc841f042e 0x1f7c24387d881f3)) (q (w 0x1efa158c7e702c6 0xe841d282f91406 0x8ce1c082330b7e 0xf1c2dd891f095d) (w 0x94c1e1878c8743 0x8cc1d085c30496 0x29fc162858704be 0x10dc37282b111d6)))) (q (q (q (w 0xaac38181630fbe 0x208c3b58a0d0bf2 0x1f9c3908381044a 0x8e448b86448467) (w 0x1e540ad88610242 0x97c37a83a305a6 0x1b941bf87210466 0x1c0c0b187df086e)) (q (w 0x1efa090ca0d0556 0x1b9417782bd021a 0x4843ac825f141a 0x14140c881e48467) (w 0x13841ae831d0ce2 0x1ec42ab804506be 0x170c29683c707b2 0x22c424585870b7e))) (q (q (w 0x1f9c04688eb0c62 0xb1449582d30f6e 0x1b945058861060a 0x1f7c21b82a90e72) (w 0x17e4155870302c6 0x894411876b141a 0x8cc090875904be 0xb1445887d883cb)) (q (w 0x25b441e8a9d0fce 0x1f7c12f875903ca 0x486390812102c6 0x14f40f2c57d0cd1) (w 0x18c3f18461044b 0x434362808b1672 0xaec1058721140a 0x97c3ac82bd1416))))) (q (q (q (q (w 0xbcc15487390dca 0x18e50683810242 0x8ce30984650c4d 0x12b41ca848501f1) (w 0x1ce43e1879f0962 0x48432687e70552 0x1c0c0b187df086e 0xeda07cca0d0556)) (q (w 0x25b41c78579083e 0x57c0ae8721153a 0xaa439c879f01f2 0x1f9c12f806305e6) (w 0x1f7c21b81210c9a 0x2834155870302c6 0x1fe40748b1081f3 0x32412c89b903d2))) (q (q (w 0xa14242855b0446 0x6e455886310506 0x1f0c3cf80f9058e 0x1f9c30782a90e72) (w 0x1f7c21b81210c9a 0x17e4155870302c6 0x3a6411876b141a 0x1c8207cc5e50f11)) (q (w 0x17041e8896d022a 0x3e415d82bd0b42 0x14b429e88110fc6 0xbcc154873901d2) (w 0x484326806305f6 0x18942b9825f141a 0x61c2f382ba81d3 0x4441d586c50806)))) (q (q (q (w 0x2a74015812912da 0x1f4439088df025e 0x3a44a5895108c2 0xbcc0b187df04be) (w 0x183c0318a0d05fa 0x18e090864d0fce 0x108a074c263105d 0x18c3c040f98afa)) (q (w 0x2af409186aa80c7 0x19344b086091142 0x1eda090c2a3049e 0x58e181830904a6) (w 0x5cc43087b71099 0x10fc57f422382c6 0x2af407a88448473 0xb3413282ba81eb))) (q (q (w 0xbee16288ca8563 0xaf21cac24f0609 0x46008826b0f4e 0xaec15c826d0f4d) (w 0x1904321801111ea 0x18c3a940118c3a 0x1b3c14e86cc80c7 0x3400286dc8743)) (q (w 0x24fc1d083a3801e 0x3436143a18d9e 0x27121d2c00f000a 0xb3436e43ab8ca2) (w 0x3c002800d0742 0x5c436143a18d9e 0x5bc361417181fa 0x15a61f4838c8787)))))))) (q (q (q (q (q (q (q (w 0x5c21e1c3c301f5 0x3c0028033001a 0x344b384150062 0x1b7a0b8c00f000a) (w 0x340b880170842 0x1b720b8c00f000a 0x3436681010556 0x5a080c00f000a)) (q (w 0x34445945a188d2 0x244420745bb8dc2 0x16ec0758831094a 0x20c040807901a2) (w 0x16ee23083a10bf2 0x1b52312c2c50f21 0x1934321466988d2 0x103c24386bb0ce3))) (q (q (w 0x11a441883ff07ba 0x1e40078005001a 0x1b7423080830102 0x344040849d058a) (w 0xdc42fc81710dbe 0x3400b83a10202 0x19a2341c00f000a 0x5c23086831072)) (q (w 0x1a0e0078005001a 0x1400686910cd1 0x1682355c461001e 0x3140078005001a) (w 0x3bc00d80030cea 0x286c12c825b094a 0xe8406886d31196 0x1400680170dbe)))) (q (q (q (w 0xffc33440c5801e 0x1aac06286830bc2 0x5c23086df0b76 0x4041b88005001a) (w 0x1aea062c171001e 0x3437084870c9a 0x1b441d0800f000a 0x189c32f8b248b43)) (q (w 0x1b4c36c85d304b2 0x6f436545bb8742 0x181c13880630552 0xa244bd865f8bc6) (w 0x30406885a10b76 0x1b343688483017e 0x1b8424386bb1186 0x1400683a10bf2))) (q (q (w 0x197c1d045a1801e 0x342d080168b77 0x4041b880c5000a 0xd1c03145a1801e) (w 0x28bc27d86d70a4e 0x9d43f782a90362 0x17bc1ee85e104e2 0x14431840507fe)) (q (w 0xe8401b8035001e 0xf04162890a8363 0xe8413882a90d96 0xdc01a8aa500c6) (w 0xe3424e825f0cbf 0x1b0c0d8847d08ea 0x344002800d002e 0x3c08083710742))))) (q (q (q (q (w 0x20c04085a11062 0x15641e541b180f2 0x114c23e8513071a 0x1b0c1ff828913e6) (w 0x17642e883e5057a 0x103c12f82c507ba 0x259416482c70956 0x6c4373848700b2)) (q (w 0x1400680170da6 0x34406285f902e2 0x3c08083710742 0x20c04085a11062) (w 0x150c37140c580f2 0x3bc00d86568363 0xb2c0af868d01d6 0xf9636986d9113a))) (q (q (w 0x1b7c36880c50d99 0x18843c5838c818b 0x1e424386e11062 0x187c1d080830102) (w 0x187435d44538dbe 0x4041b880c508a6 0x3c002800d002e 0xcc459386c2818b)) (q (w 0x14006861b071a 0xa22080c5e7001e 0x176403184538a26 0x25942c3840f06ca) (w 0x40437389f3090e 0x17942ee860d0c3e 0x4061d080d1006a 0x2a24557854d0d95)))) (q (q (q (w 0x144c2c386e5131e 0x17642e8828913e6 0x259420782c70592 0xe84068848700b2) (w 0xda45b1436586a6 0x2043248a89093a 0x1b941b4c5970c0e 0x2b822d0c2c5018a)) (q (w 0x6c025466982be 0x12e36989bb0b1e 0x1b343718a0f0da1 0x7400f84f189e2) (w 0x8401184f0803b 0x12c185801d01da 0x6f40e086cb0cd2 0xd4c20985a10a1a))) (q (q (w 0x31408083650d76 0x3c002800d002e 0x89c1f385d507ba 0x176446580d10512) (w 0x12e1d085f902e2 0x13c636c82271139 0x28021b4c3690189 0x1b8c43f84ed0736)) (q (w 0x288c201831d066a 0x11842ea83dd0db2 0x1b0419a84028737 0xda403181c10736) (w 0x6c04b84b108c2 0x13c40af80eb01de 0xb140258489080e 0xf742ec88cb0512)))))) (q (q (q (q (q (w 0x4041b286bb01a2 0x140068017018a 0xe842fc8171001e 0x1b3452786dc8097) (w 0x3429b86c10d96 0x142401a800f000a 0x25642db884e86d3 0x191451f86b50bbe)) (q (w 0x161c11586cd0c92 0x1b4c36c82891016 0x3435d83a10bf2 0xcd4162800f000a) (w 0x16041e885688737 0x12c423088870806 0x20341b7815f012e 0x6f4365801d0aa6))) (q (q (w 0xcd41cd82270a22 0xd4c01b80310db2 0x103c24484810202 0xd9402587ef06d2) (w 0x1114002800d002e 0x5c406880c50892 0x3c1b883a10bf2 0x190c2d886488737)) (q (w 0xdc018836f16ae 0xc7431184ec880f 0x12c42308555080e 0x20342ed815f012e) (w 0xe8436c822704f6 0x1b2c26982c506a6 0x101e33a80b2812f 0x96412d822b07c9)))) (q (q (q (w 0x7404b82891016 0x1b8c5a184d30d96 0x1b4c36c83690736 0x120408083650d76) (w 0x1114025840f0912 0xdc406880c50892 0x5c1d085f902e2 0x25e0078005001a)) (q (w 0x25c3728607144d 0x4041b286bb058a 0x1114025840f0902 0xdc406880c50892) (w 0x5c1d085f902e2 0x25e0078005001a 0xe8436986d9161d 0x1b942a68aa88203))) (q (q (w 0xe8401b80350386 0xd2c34c81c48737 0xc0af840687cb 0xf941b4801d0616) (w 0x96c08086cb0736 0xa0c2e985d704b2 0xd4c36980971196 0x1fbc1b286bb07da)) (q (w 0x1114025840f0912 0xdc406880c50892 0x5c1d085f902e2 0x760078005001a) (w 0x1b3404bc2a91419 0x6f44c7430b8da2 0x17e44658289044e 0x83449a436981a2))))) (q (q (q (q (w 0x1b341b482570cbe 0x57c368830b0d96 0x1204244801d01de 0x20c02587ef081e) (w 0x1aec1a9844501a2 0xdc4062844906ca 0xe842fc8171002e 0x760078005001a)) (q (w 0x832025c04512a5 0x7436f40c58ada 0xcc15583c2803b 0x34007801d0062) (w 0x7636683a3000a 0x2560f1809503cd 0xcc36682ab01f5 0x2422019c16f0062))) (q (q (w 0xaa4415430b8756 0xd9629680350062 0xda637285910a49 0x1b2c1858537025a) (w 0xdc01a852d06ca 0x1b84240801d02ee 0x34361803306e2 0xd961d0800f000a)) (q (w 0xdc01883d506dd 0x1b5c4c383688737 0xe8401b80350736 0xc840d886e486d3) (w 0x27c20d8c3a1130e 0xe843698a390bae 0xe6c2aa86ca8737 0x6c436b854f0dc6)))) (q (q (q (w 0x4b448e831d06d2 0xcc1b8836508c2 0x3c002800d0d86 0xe842fc8171003a) (w 0xfb459f801c825b 0x3c1b886e10902 0x4b40bb86510742 0x3400786c30066)) (q (w 0x1436e801d000a 0xce36f800f001a 0xae415e856f0419 0x4ba096c083001e) (w 0xe3423c81770f4a 0x179c22e861f023e 0x20c0408831001a 0x2524034411f80f2))) (q (q (w 0x1423c8177025e 0x6c60418079001e 0x4b408f82bb0d86 0x14006825f0f8a) (w 0x741d085f9001e 0x20c04080331062 0x19436b400580f2 0x3c0be8371051a)) (q (w 0xcc41881710742 0x1b7c03c80830102 0x1b2a006c01d0c9e 0xaac15483711426) (w 0xdc2032c3a1001e 0x1945af830305f6 0x17e4018800f001a 0x20401988310742))))))) (q (q (q (q (q (q (w 0x193c36f80790106 0xaac5af400d803a 0x2a944d2406582fa 0x16ec37283bf14b6) (w 0x4bc21d800d0806 0xe94410847902ee 0x143278037006a 0xa243f682c507ba)) (q (w 0x17e40b8840f0bb2 0x20c4032837101a2 0x1e404180810066 0xe840078031003a) (w 0x27540f540058dbe 0xa0c4ef810101de 0xb1424788cb13b6 0xaec365830b0dce))) (q (q (w 0x47c0c882a9126a 0x97c46f8a0d0362 0x4a424081710db2 0xdc436f80d1000a) (w 0x1284007803100ca 0x11e436881770742 0x2040198831074a 0x1b3400e80790106)) (q (w 0x362c085bc800b 0x18a007c54300c5 0x14241a8401d8fe6 0xce26f80628063) (w 0x18a01ac4e500c5 0x165c03140378a3e 0x1e6290806280cb 0x18a040c52700c5)))) (q (q (q (w 0x149403140838a46 0x47e29580628203 0x75a096c50903b1 0x152403141718a12) (w 0x75e2a280628363 0x155a0ecc60b00c5 0x1534031428d8a12 0xc2e2a3806285f7)) (q (w 0x18a1a8c54b00c5 0x147403143658c0e 0x73e0e7806286d3 0x18a1b8c4e700c5) (w 0x1664031438d8b22 0x7460e880628737 0x18a0e6c1cd00c5 0x226403141d383a6))) (q (q (w 0xe8e44780628743 0x20421d2c8e500c5 0x267c03143ab8a12 0xf964eb80628787) (w 0x18a203c92f00c5 0x26840314445939a 0x139642e806289bf 0x18a273c99900c5)) (q (w 0x292c03144f191ee 0x147645e80628a1b 0x18a28fca4d00c5 0xafc031452190ae) (w 0x148e4418062857f 0x18a292c59f00c5 0x207403145279252 0xa6614c80628a57))))) (q (q (q (q (w 0x62a11ec23d00c5 0xe4031418b8a12 0xf161e280628073 0x18a0e4c1c900c5) (w 0x2b140314543956a 0x151e44980628a8b 0x18a2a4c89100c5 0x2d84031454b9442)) (q (w 0x155e46280628a9b 0x18a284c50916c9 0xb6c3224063915a 0xaa418445698b36) (w 0x15541ec8b488adb 0x122c09b84ac8adf 0x165e4ee87568b23 0x108a2ccc3491369))) (q (q (w 0x8bc0ea459f8336 0x22e002808a8b43 0x1eea2d8c0050f6d 0x143df45b7800a) (w 0x181e002869e8b77 0x1bd2305c0050f81 0x143e44623800a 0x8c600282308cbf)) (q (w 0x1e3233ac0051025 0x1418c4683800a 0xe2600283888633 0xc6a1c3c005070d) (w 0x1418a431b800a 0x1a360028742862b 0x216234cc0050ee1 0x14128469f800a)))) (q (q (q (w 0x139600284e484a3 0x2182355c00513f9 0x1429146c1800a 0x7de00281f68a47) (w 0x2212362c00514f1 0x1442046cb800a 0x1b3e0028abc8d9b 0x29ea14cc0050531)) (q (w 0x141e246d1800a 0x150e0028542878b 0x2d72369c00514bd 0x145b346d7800a) (w 0x1b7e0028a468db3 0x382371c0051335 0x1409040e1800a 0x58e00281628243))) (q (q (w 0x3d2111c0050445 0x143fd40f5800a 0xa6e0ec829a800b 0xf741a9844907f9) (w 0x104c2078669131e 0x16406882c70592 0x7a21fec4870942 0x191a108c1e70422)) (q (w 0x81459a46e5849a 0x2ac04546e784d6 0x2ae181822f028e 0xa4237ac0dd0115) (w 0xbd4366870381ba 0xb6409042f5855e 0x1c8633a83068243 0x155e2ab80530ce9)))))) (q (q (q (q (q (w 0x246418082d50d9d 0x1cae2d882bc85ab 0x231a081c6cf0205 0x1d0e3a787398552) (w 0x18fa3a9c3510201 0x38413a475980ca 0x5a60b485ba8ed7 0x98c00b42d585aa)) (q (w 0x3841fc401784c2 0x194320477187d6 0xfe4201478186ca 0x221a1fcc33513ea) (w 0x2a644d2858308fa 0x3c01985488f13 0x1e3615788e88f17 0x294a3cac4750f11))) (q (q (w 0x82c1c4479f849e 0x1e8636086228417 0x2ab23d2c9b30e9d 0x15ae446856b0716) (w 0x5c454988710fb9 0x7fa3d3c74f03b6 0x1e9c39a8ae900a6 0x16cc2cd80650116)) (q (w 0x190c32485a50b56 0x3742b582c31676 0x187443282e301b6 0x257c304874f0542) (w 0x7fe3a7825d0542 0x7fc3f085f301ed 0xdf407b41ff8f4a 0x1d3c0ff87670bf2)))) (q (q (q (w 0x1df443c862281ef 0x241a07bc0f70e3a 0xcc2038501045e 0x16ec29141ff8f16) (w 0xb0e534850d0543 0xd944608a990c36 0x7fc2c0834f0066 0x7fe0078033074a)) (q (w 0x1b2c18081790cbd 0x101e0bc8b1e874b 0x148e2f383e914f9 0x2ada2b5c19b0d35) (w 0xf1c2e0838d0892 0x3c18e84fd06be 0x222c3ca88e289fb 0x11458a824109fa))) (q (q (w 0x1bfc3d689370a82 0x644007873501ee 0x13f63a78adf07d6 0xcd444587950805) (w 0x3dc56f83eb09fa 0x5a27ec00f0e9e 0x13f413a8503067a 0x5e3a78033001e)) (q (w 0x62427ec04b0f59 0x11d43c4858109c2 0x14dc07b86ff0806 0x16cc19a84fc8b67) (w 0x2c640c88adf07d6 0x283c39a80170a6e 0x1d3c38e89b30b2e 0x294200bc0f70dfe))))) (q (q (q (q (w 0x13f600b87dd0afa 0x13f447088030e69 0x5c3ee857d0e9e 0x2d542b5840289fb) (w 0xd9403285230a96 0x97c39a84fd0c9a 0x5c3ee857d12de 0x1f52291c74f0e3a)) (q (w 0x6c44b1844b09ce 0x100c471846f0bc2 0x175418e8461124e 0x278c27a862709a2) (w 0x148c3f0860f1002 0x1ef43cb873512de 0x1f742be80f707da 0x2c640c884fd002e))) (q (q (w 0x1f5200bc74f0e72 0x66c4a6859f1472 0x7fc3ee896f0afa 0x1f3421987970c9a) (w 0x3dc37f8735002e 0x28e20ffc7670bf2 0x17e44a684fd8b3e 0x8f431285448a47)) (q (w 0x2b7c019800f0222 0x1d3c3b380f70dfe 0x15f44b785228a97 0x10441a2854b0fba) (w 0x1e5c1ef80d10e3a 0x3dc37f87350866 0x1f540c887670bf2 0x7fc3f0825f04ea)))) (q (q (q (w 0x26cc3a180170f9a 0x1e8400841ff8e9e 0x196a008c64d06d6 0xdae35681e9007e) (w 0x18b43f0864d0c89 0xf0440582c50b0e 0x1f5437080d10902 0x1d9c0ff8537037a)) (q (w 0x1f343a187351366 0x3dc37f874f002e 0x3de0ec8a80802f 0x62200bc0170ef9) (w 0x16dc09441ff8066 0x51442945238142 0x155c00e4147828e 0x72c4558844803b))) (q (q (w 0x19341d2454b8d9e 0x22bc05f80ce874b 0xf345ad40cf935e 0x15ae445879c8aaf) (w 0x167e1e4846b0961 0x1aba2d9c4251489 0x93c3c644398872 0x189606884128b6f)) (q (w 0xafa21cc5410871 0x2cec39542bf869e 0x187453485e302e6 0x5dc32686c10ad2) (w 0x10ec00b46238c46 0x5de0bb80168877 0x5a324c64f002d 0x194400b443d887a)))))))))) (q (q (q (q (w 0x12ce25980168c9f 0x5a0bac175002d 0x192c00b447988f2 0x11ee23d80168c97) (w 0x5a23bc477002d 0x125400b43d387a6 0x125e24b8016892b 0x5a24cc499002d)) (q (w 0x12dc00b44b5896a 0xf561ea8016896f 0x5a1ebc3d7002d 0xf6c00b44bb8976) (w 0x130e261801687b7 0x5a25ec4bd002d 0x110400b44bf897e 0x12e625c80168883))) (q (q (w 0x5a0bec17d002d 0x130400b447188e2 0x11ce23980168983 0x5a0b6c16d002d) (w 0x59c00b416b82d6 0x5fe0bf801682cf 0x5a0bdc17b002d 0x131400b44cf899e)) (q (w 0x13262648016898b 0x5a265c4cb002d 0x133400b44c7898e 0x126e250849a802f) (w 0x112224ec4a10939 0x128423f44498942 0x606250818088ff 0x2a32221c4a10885)))) (q (q (q (w 0x19342b444a188ea 0x15a61e88b40899b 0x1b92002c2a30009 0xabc203417982f2) (w 0x51e0a48146880f 0x25920a4c5550b6d 0xa9416a45b78bfa 0x46169801085ab)) (q (w 0x152a00ec2af0039 0x17fc301454b855e 0x180e1bf8b0c8bff 0x16ca025c5390095) (w 0x4d409945b38c02 0x4d609a892c8267 0x1fa328c6050eed 0x5f4267407f8bf6))) (w 0xe6c2e2469b8882 0x5fc357c08b0b76 0x1b0626284cf0296 0x175c2eb13b1))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134340),(2,1153027619761234080),(3,1794195),(5,128657491853445),(6,9445804951658792001744),(7,15638241382),(8,17114775745),(9,128657491853459),(10,128657491853475),(11,9445732883617782431840),(12,9076626847213192265872),(14,7121267467952061620326),(18,3837233542096906035205),(19,574473397201542202150809305240),(22,990900230655549573),(23,105563653152809),(24,1630311),(25,15369789542),(26,15772442726),(27,135805726416998),(28,2743307479010192540067842427035027538925133892),(30,2089328376143321533751472157024297),(37,3800358072196287201305),(38,7969822190145161535621),(39,68916741670855886178033801),(44,4685909891718998056985),(45,70125077104573321095487640),(46,900812295524974729),(47,900812294652502148),(49,1062975417483559014),(50,17114718310),(51,64383048099006494848884772),(59,1824000733125787664),(60,9076870068534930620518),(63,455617247499204227614418591817),(64,9076843043636752203878),(65,9076870068534930358374),(67,137450900168863),(68,12282405017),(69,11678236816),(74,468396903785332753),(75,12953493673),(80,120956816408721),(84,172883715516359266756832274683508545830942),(85,77378373754333815217905815),(89,5598247143644374306629473311858710),(90,55531914469417),(92,10403119255),(97,2435123353312540377092),(98,124806248095906),(103,166075077070104447184759185350969243467801),(107,688330328327437770552456183826),(112,1031440325292630162),(113,12215083159),(116,959366236768223379),(122,8006756223334684565657),(123,869295895434543206),(124,55531042054180),(128,1071984267951915110),(129,65289115531160426537730184),(131,106115087179830),(142,9224425985282399314074),(143,9076870065234516426854),(144,1148524020133863577),(145,1148553157863170223),(150,819750800901554279),(153,572022027553349663),(154,2877975827566196621328),(155,572024230804463647),(163,101167351996575),(164,905329639316308121),(166,292185285143085369019565654038),(169,60453338465722317271195801),(177,140750441873568),(179,88521357631584),(180,106114751668377),(181,88521357598816),(182,106113677910112),(184,783718705347706983),(186,88521223315552),(187,106113677893728),(188,7674714822310257369228),(189,88520954880096),(190,106113677860960),(191,106113677795424),(192,5940563246247708852321),(196,1062975421309165769),(197,75566940379783134308384871),(202,141574247927619703868542453075376634740740),(206,3837377684775725506565),(216,15638012006),(228,9076870068531105128550),(230,96218610196582),(231,100616656707686),(232,100616522457190),(233,100617059360870),(234,819750800968704162),(235,128108474212454),(236,16577388646),(242,57181383393321),(251,1153027619761234077),(253,12886286489),(255,1062975420436652134),(261,129204093075588),(264,57177356419080),(273,140750441873565),(274,6778748969),(278,128654740119714),(280,12819243169),(281,7248552027),(282,100067035119783),(283,8449631200742399557786),(284,8449568162993812086937),(286,609136625364764877852272533606),(296,11879653534),(321,34088551759894),(323,9224480051020600803506),(325,7099155351487940967603626408411166),(326,1049464070926041191),(328,855785096552431766),(331,292185285143130405016711774231),(332,7121267468501817434214),(333,7010587004609114587238),(336,633902378359392499852666716262),(344,137451906982058),(348,12752076954),(351,9445881511201042055270),(353,77380661420849019315822694),(362,1153027619761168537),(373,42373462972030533437511002771612221456),(374,7084410011900531949695),(378,77680605177708426292412569),(381,128106594902118),(389,128108473950310),(392,531473140380360726),(393,30529029805962833669799940),(394,108312768168068),(395,109412279795844),(396,116009349562500),(397,124805442584708),(401,3394597273063909433349),(405,11953868503918762827780),(406,1153052362061488304),(407,11953940565911115702276),(415,116561655931021),(416,1026932878649892996),(417,1026937276964839556),(420,179226167279687),(421,179227241021511),(422,179227241136199),(423,1638599),(424,15637749862),(426,292183169190877664491053064261),(433,65289410746632245154619542),(434,17114783846),(435,106114617524378),(436,135805323763814),(437,141570425950844525484663409120019629678610),(440,15235047526),(445,33551602663466231138893870),(446,12953493657),(449,1031448573777617005),(450,125357211844645),(451,120407396073604),(452,129203489095812),(454,16040943718),(457,436900846807654432),(458,1153027620230996128),(461,16040452198),(464,1031441426146426982),(465,1062975417483550822),(466,1148524020201029785),(467,1582208708279871308746537518120969),(469,109962437927015),(474,6913040420),(475,172881056634402428695323078028857616613392),(478,4649079464410648657936),(479,125357748953229),(480,463904850170945558),(481,40878588658308655252281199112474664996),(482,8449581680389965389926),(485,2251609940124851391568268228935710),(487,1513254010118275088),(489,14027432032),(490,14027399264),(491,114912455172192),(493,14026940512),(498,1071967224515027046),(507,50583441154115),(508,8560320695476474683556),(510,2453371924984154322602430798942474561223319577),(515,972883633726759057),(524,463922444504834121),(527,59928282996761),(529,486444290798067748),(534,436900846605959193),(540,360328107062009881),(541,119311307448416),(542,119311307055200),(544,119310501748832),(545,119311240331361),(546,1062975419631042662),(548,119310434631777),(550,51683154108442),(553,35667407319725722147635222),(555,9076816020391130185906),(559,999920078253867162),(561,4685909893919766388768),(567,262472305979671137239970709570),(568,121510733455456),(569,121510732996704),(571,121510330736736),(572,121510330343520),(573,121509793472608),(575,995415378645057633),(584,9445804936813304217769),(585,12913288357382577635358),(586,140202699612256),(587,122610244640864),(588,140202699120736),(589,139652943790177),(590,122610177523809),(591,139652943790238),(592,122060489269405),(601,122610379333728),(602,122610379268192),(603,122610378874976),(604,122610110439520),(605,122609573568608),(606,121510599204960),(607,141302076940384),(608,141302076547168),(609,119311038685280),(610,9445732885817342951520),(611,8191345279406278180960),(612,9445732885817342558304),(613,9445732885816805687392),(614,140202632290479),(615,9445723876418527690848),(622,14499618279578013556770),(623,1062975419899781222),(626,7121267469050499432550),(627,40878466949001495932560044426695204946),(632,140203102093414),(633,125351573872676),(636,9113547357509070930072),(638,160631223813367324832002776228693511839769),(644,1026926279431913575),(646,1153061709117907046),(654,129757741351014),(655,1108014716520022118),(656,1062977070777794662),(657,1126020865068343450),(658,9445881521096176820326),(659,1153061708111528038),(660,120960574849203),(661,9076870066881837711462),(664,486445391383535689),(665,495452590638030889),(673,8707894635969509474406),(674,574464024742419781414476505113),(675,1108014716520284262),(676,1148545463496261734),(677,58337423097463289532391577),(678,69218862391245859177250918),(683,29319144566479895058849804),(692,1153052361860161737),(693,76775349866223328952877182),(694,9445602259984987791520),(695,905332389907341457),(696,12148088995),(698,7181475932),(710,1648378493627318318),(711,396351403905458184),(712,38387896309796549945917471),(715,1490998),(716,807172572763133256171920867363),(718,130307497607301),(719,436897547534540832),(720,819752450236145826),(728,12953575568),(729,463922444504809545),(731,4685909892270431715350),(733,12953460894),(740,69826371108926),(741,54429986775078),(742,1157531219925573796),(767,571991241227755547),(769,8634121187518869840077),(771,131403519107230),(773,74355948493304303560368272),(785,17114341533),(786,35666780062882018712018969),(794,3837319124235667931153),(795,4685936913316762279977),(802,1153061708313116862),(803,62870636635070971071570060),(804,141304358510688),(805,17249067104),(807,17248559200),(808,2069038538899434169059723526389776),(809,262470492148165809933201719312),(810,1769950939722170372),(811,1787965338231652356),(812,1582191373794258791636246970105860),(813,1783468336479453200),(814,14794766178158820032578),(815,140200686117008),(816,1842015131635269648),(819,1751943139087859728),(820,3579091737044815364113),(821,3219733),(822,1805986334616305680),(823,14499618272979467206722),(824,9408965512753543913662),(825,3252551),(826,106115691372688),(828,6789217030038277103708),(829,3350807),(831,3542126168214151086096),(832,1783443596394037264),(833,869290397003915408),(834,3350817),(836,3350823),(838,120960574709892),(840,138003475005653),(841,414379549934166035),(842,3252549),(844,120407396147332),(845,77379369959587935748825184),(847,1153027619761332384),(848,130307900031154),(849,14610298737421724516418),(850,116561655046169),(851,15053020595190753755202),(853,108314177724548),(854,982955825699119860728643919890),(855,77379812681441304382668902),(857,900808995714924616),(858,1031423831544315944),(861,1144003375592931454),(862,9076667383459068944550),(863,68916741670855888258662581),(864,633895425929192633554361434208),(865,89070912028804),(866,950359038520238226),(867,729666712316706840),(868,89070240825430),(869,140200686059680),(870,106114751733918),(871,106114550341785),(872,959382731456159913),(873,7416419875631530279070),(874,954852191243370580),(875,574473397312222656696186904738),(876,1153027619828400281),(877,98966919331972),(878,105563989098628),(879,108312969625746),(880,423386199433338905),(881,1053962173867958469),(883,1017909734395904163),(890,824254399589310608),(892,954864288220389460),(897,7010591510957521100953),(904,31435797948646747076239365),(907,128657491853468),(912,77378373727311667630702736),(917,1126006021661343888),(919,11601985134577428216211374054145493223013330731012),(932,218258830065735),(937,1071965574308085862),(940,9445881521099733975142),(941,1053962173800874068),(944,531485236082286662),(949,1031440325292736658),(952,8560320693827207323829),(960,1153061709118160998),(963,55617303037778584379998344),(965,140203101831270),(968,16577446042),(972,990904078744895620),(974,1144042962843959422),(975,1148524020201087145),(1012,8449599696438547857609),(1013,10201342041),(1014,3468384250457521315862),(1016,4058752127206357917737),(1018,572010484829167686),(1019,9445602257235738886297),(1020,262470492037476332791580999684),(1022,125355601207443),(1023,77379960349964539169898641),(1024,486445941139456041),(1025,59380540940329),(1026,38387195193896963911598121),(1027,1153051262549884977),(1028,463904850171019305),(1029,4058752127205888016406),(1031,72241767348670681707782182),(1034,13423018073),(1035,35667370430758769427669033),(1036,75566055071195379099230367),(1037,1004372544080232558),(1039,12349513875),(1042,262470492037476332792386404368),(1043,423386749323616326),(1044,101716973527080),(1046,128106594992228),(1049,12416524441),(1050,101167217803411),(1051,1031449123533430937),(1052,120960977666261),(1053,125906430894243),(1055,101167217844387),(1057,8560158545546373832840),(1058,869295345141883030),(1059,8560118005452542083217),(1060,995412628389208211),(1061,9445881521098995540151),(1063,8560320698775009566884),(1064,120409476751517),(1066,118761551593619),(1069,137450900111423),(1071,8560118009301034098824),(1075,50583374045204),(1076,572024229395619902),(1077,869299194036560032),(1078,9408708773487305965718),(1079,9224480051571094864050),(1080,1062977070777671843),(1081,8707908163813708046537),(1082,70124745022643749386526856),(1084,88521223381088),(1085,9445881511201578803369),(1086,69825297104947),(1087,499958389490360388),(1088,59380540940324),(1092,8707921674611717644457),(1093,129208187396292),(1094,15704875175),(1098,9445881521099734106305),(1099,8560320698775009304709),(1101,8449599696438547857613),(1102,4648930821983445434384),(1103,106115020128409),(1105,137451906982042),(1106,1153051262548844593),(1107,554002134774620196),(1108,8560320698774203957381),(1112,69825498636350),(1114,382836206641291283),(1115,414379550068875332),(1116,17047142519),(1117,16845807780),(1119,1031430429688086697),(1120,125909249663177),(1124,463926292795432998),(1125,391847256133091353),(1126,1582191373794443236556237485244420),(1127,486439343197167636),(1128,436897548071485460),(1129,31133492715770148257153028),(1130,9261121310098747441318),(1131,118761551593651),(1132,7969952814327645249700),(1133,129205569773722),(1134,35666558697448435058401305),(1135,1482916),(1139,3246874668697624141832),(1141,69826907979838),(1142,7248511027),(1143,4353868500592994476102),(1144,905324691513983121),(1145,120957017759891),(1146,16040419490),(1148,8707894651363880632489),(1149,1026937274548166740),(1150,4353827965997123420182),(1151,553993337607725124),(1152,1153061705292841120),(1153,633895425966095133300089233584),(1154,129208187396260),(1155,819750800968704165),(1158,109961364119641),(1159,1126004372393885847),(1161,77379960363496781145694330),(1162,1076465322825826422),(1164,1153027619761160345),(1165,1153049061915754607),(1166,50583374045252),(1168,463924643527991334),(1170,120957017776285),(1171,468429892825489444),(1174,2877899259225504415760),(1176,486444290798067732),(1177,314468810017979606455774724112),(1180,15369412771),(1181,105011884245086),(1182,7969898764534040232089),(1184,970580657874948922719985008662),(1186,10201276501),(1187,9445602264933259804825),(1189,8523710556),(1190,486445941139071012),(1191,3984965149813551734820),(1192,67077457846357),(1194,69826236915797),(1195,130300315967573),(1197,4353823444802960932889),(1198,1144024266716463193),(1204,1053962173263970376),(1205,9224480048271284650147),(1208,1153061707574919358),(1209,454903697760395272),(1210,70126147164364328548991108),(1211,468404600568045576),(1212,1582191373794258791633498526580740),(1214,14757827656764711682078),(1215,262470492037476332792050917394),(1216,128657491853504),(1217,128657491853492),(1218,531454995149824019),(1219,3800421139085892444185),(1220,3579064689608527872017),(1221,314468810091802611547631894544),(1222,1108014716117729458),(1223,3763460089245669244944),(1224,314468810091802614296880889902),(1225,76775201828336747751743524),(1226,100617462030500),(1227,1053962173263822902),(1230,4989943235028163053393220659781640),(1233,31435318265738591692202009),(1234,1053968221517553861),(1235,1053962173263708200),(1236,8523792463),(1237,106115020243113),(1238,19608181959034339802322495421376831510),(1239,3247009785483343634437),(1240,864790645533081752),(1241,12953510069),(1243,3837251552646923583513),(1244,468400752277372933),(1246,106115154485412),(1247,486445941138989091),(1248,14462819353826146312208),(1249,12215287927),(1251,51682885672982),(1252,468396903650959368),(1253,1148524020133961894),(1255,3579064697305511960584),(1256,628911625031406149845175746576),(1257,50033685340228),(1261,4685968438514153873433),(1262,12953501750),(1263,499956736397221924),(1264,4501537032622934736915),(1265,58830852235305),(1266,137451705639082),(1267,77380034168492421826535621),(1268,990904631185113245),(1269,572010484829167641),(1270,4501537039771236974642),(1271,32644834507276465109377092),(1272,57181383442473),(1273,572024230268117079),(1275,391847256132993049),(1276,1769950941131726852),(1277,1764762774112797123438590556241924),(1279,129203757678755),(1282,137451705442451),(1283,25994561772653001140486148),(1284,19607857388478132929523073890685960196),(1285,1126029112412356783),(1286,1507509),(1287,125907034874025),(1288,120960776315059),(1290,35667370430758769427931209),(1291,71335183677961896250147016),(1292,7342335617775384059926),(1294,959382182840967301),(1295,572022031244836955),(1297,33249297426088779860983830),(1298,314473947325474125028840947728),(1300,12148162597),(1301,7248568412),(1302,635066924308709412),(1303,1031445275444158665),(1304,118761551708253),(1305,262472608284899501994368417808),(1306,274854729019137892834475524142),(1307,14499523684190199685141),(1308,19607898005299889638279854629165801497),(1309,70730204146705235390537890),(1310,3247018808627530489881),(1311,1582191373794627758048966672064521),(1312,3800421132487614578713),(1313,468429893161033796),(1316,436900846807162889),(1319,1031430429688012966),(1322,106115020243097),(1323,106115020038291),(1324,125357748199465),(1326,990909029500354713),(1328,105559089651737),(1329,12282405033),(1330,864790646271262852),(1331,970583378695953346030840692752),(1332,1148555360443310255),(1333,1153027619828457648),(1334,100617462030469),(1335,9445804950007443751057),(1336,1144015472569950334),(1337,9445777915215808602288),(1338,9408668240540568248489),(1339,125357748199527),(1343,69826908110942),(1345,1107986675685253289),(1346,1112518865903722660),(1347,9371675658906151977086),(1349,1062977070777917636),(1351,4685936917165052977193),(1352,74356059205296692592320662),(1353,6913040425),(1354,12349513891),(1355,959382182505209964),(1357,4353679326865300561939),(1358,120409275383965),(1359,129205569732783),(1360,128657491853398),(1361,70730720768154582065520804),(1363,15905841244),(1365,15906611327),(1367,3579064689608527888401),(1368,572024230804963375),(1372,1053967671761666148),(1373,1053962173263577112),(1377,139652204781652),(1379,2576168112700570624422408457125954),(1381,4353854989794112364566),(1382,125906430894213),(1383,1031429879932272786),(1384,2576168112700459921436119235354674),(1385,900805694293991495),(1387,572022030372372547),(1388,76775238983076559679799422),(1390,138004079018197),(1393,815244452360765526),(1394,584377823914875376269286883422),(1395,864790645600198802),(1397,35667149065323534627414051),(1398,4353827965996116385811),(1399,4685909891720541560857),(1400,589330793883280211041428635680),(1401,130299040931881),(1402,990909029500002437),(1403,436900846807425041),(1405,8449581680390435315910),(1406,257520848090868980952139612177),(1408,53332153114692),(1409,8707917172661021925538),(1410,104464141959315),(1411,2576158204948905274243567503949862),(1412,1108009767845642418),(1413,864791196161343640),(1417,67076987985997),(1418,328789163828871193),(1419,33551455076002842580369454),(1421,531485236149411907),(1422,1031425481885655080),(1424,3800358068347996520473),(1425,1153052362330144817),(1426,1837528577391312962),(1428,1044961021390299300),(1429,130307899932826),(1430,12349276184),(1431,1126029112211030179),(1432,4523291815260892398415288331763778),(1435,1004350551364132889),(1436,125906229543045),(1438,468429889805295654),(1443,1004359347591618633),(1445,807172572689278726433300611094),(1447,486445941139406884),(1452,120960977207453),(1460,51682885673030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480544,get4 s2480544 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480544 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf12372c3d50b8d 0x11c41ff43c58876 0x240a38ec3e90dff 0x5f407f47358b76) (w 0x1dd431187148e73 0x72238ac9a90f8e 0xfa418c86e3071a 0x72619b85e107d6)) (q (w 0x1d1c3e382eb0ebd 0x1bc38a85f30bf2 0xddc1ba807500e6 0x6a441a406f86f2) (w 0xee45b487b880e7 0x1be03787b50776 0x5a03ac00f0a05 0xaa43cf42eb87aa))) (q (q (w 0x211c41f812c86eb 0x197c16d82d90552 0x144414443778352 0xf7c06885db0822) (w 0x17c21bcc5f90866 0x115a1dcc45b08ba 0x9fc49043bb88aa 0xb5448c44558bae)) (q (w 0x115e00a8a3a85ab 0x14aa22dc17f0ce9 0xccc47c445d839e 0x14ae1e984ce8a23) (w 0x234a38ac06f1199 0x1bc32d474380de 0x1a8e03786a28cb7 0x199a3a3c06f12f1)))) (q (q (q (w 0x1bc03b466780de 0x19b6037866c80ef 0x1a9a330c06f0cc1 0x1bc33746a780de) (w 0x1976037865c8cdf 0x2092237c06f08dd 0x1bc4e0474f80de 0x19fe037867e8ebf)) (q (w 0x22723b3c06f13f5 0x1bc32c477580de 0x1dde0378a668cb3 0x24b23bec06f147d) (w 0x1bc189478980de 0x1e360378a248627 0x1fe21d3c06f074d 0x1bc592479580de))) (q (q (w 0x65603781948f2f 0x194a3cfc06f12fd 0x1bc09a465380de 0x1cbe037872e826b) (w 0xdaa01ec06f0079 0x1bc067436b80de 0x24e049867e80df 0x1d62067c6950d45)) (q (w 0x94c182475986ca 0xe3400647a182fe 0x9740ec85f0801b 0x11dc238879c8f4b) (w 0xfa423887e88f4f 0x230444584570f5b 0xcc19a83c50742 0x1ed64828aa28f63))))) (q (q (q (q (w 0x193c0bf816d0d5d 0x113c460879c8d5f 0x193c1ea8017099e 0x5dc34f47b78f06) (w 0xcc00687b68f73 0x193c3dbc3d50362 0x1eee220878302fa 0x1ef630f86210eb5)) (q (w 0x148e31081150a45 0x117235cc6b90b19 0x160c3ad445d83b2 0x9442e247bf8b02) (w 0x15602a81f88f83 0x132a372c5550dc9 0x1c823e1c17708e6 0xc12261c3db0986))) (q (q (w 0x82c3ad472182ee 0xb1454e8a050576 0x2ce441d86d48417 0x1f1612f82ab103e) (w 0x66412182450e29 0x1140258b2112ee 0x1f1437d87c7837a 0x1d2c3d485370f1e)) (q (w 0x9d40c8804a8f93 0x95c3a587c50df6 0x6f42fa87c90512 0xf6c00b42578f52) (w 0x16fc1208b3c8f93 0xa34299858715e6 0x14dc0ed82570f9e 0x5fc0454257837a)))) (q (q (q (w 0x2b0c475428d82da 0x1f3624084950fa6 0xc04181816d0d99 0x5fc00247d18552) (w 0x5fc18447d58cea 0x1f6616e865f0d9a 0x187c15c883f0459 0xc0c3668087028a)) (q (w 0x21e154825f0602 0x1fe212848700fd 0x1cc40a2c2a90df1 0x93c481425784ae) (w 0x155443d46f98aaa 0x1f7e54987ce8fbb 0x1f7c39881450ef1 0x88e1118718828b))) (q (q (w 0x134408f47df8556 0xd9400847e18366 0x4aa3f1c1450023 0x1a0c0868201145a) (w 0x189c38c82f908c2 0x94c398819b0446 0x9042dd824f0496 0x4ae30787cf0afa)) (q (w 0x1a0e0b282d10609 0x18c447581b91469 0x1f9e30785f3050a 0x91455780b10d59) (w 0x1fbe3a786a31312 0xb1c39084370466 0x249c3f382c50592 0x27c44f186270bae)))))) (q (q (q (q (q (w 0x1d8c39888fb0336 0x88c38c829d0552 0x1bec3e7857d0f1e 0x1f4c095860f0fbe) (w 0x4ae3bc81450fc6 0x285c58a83d3100d 0xcc28081910f52 0x1f0a0a2c12b001e)) (q (w 0x34105875b0f9a 0x3c46083d50f7a 0x1c8612f812b0066 0x11843ad86990f31) (w 0x252c2c18581034a 0x1ea40a28275083e 0x97c59c87790e42 0xcb20a2c12b0e32))) (q (q (w 0x2843cc808b0736 0x118412081110d06 0x69431381eb0daa 0x150420f80450322) (w 0x1de400787a904ea 0x4ac38c825f1672 0x82c43487ca8143 0x51405088c10f7a)) (q (w 0x183c38c825f1672 0x1cc409580330fa6 0x3c4f385208143 0xa820a2c06509e2) (w 0x1d6c30d850d0a4a 0xcc46081450b02 0x284278834f0256 0x88a050c12b0ef2)))) (q (q (q (w 0x2840a2c7790552 0x69440f86d48143 0x1bec155812b035a 0x12543ac420b8142) (w 0x1bec105889e8447 0x1712050c7790142 0xa7440f420b87b6 0x6b40d286d50ef2)) (q (w 0xaea150c12b11be 0xf643de84f18b62 0x16fc2e383d111ea 0x78c02582410f52) (w 0x1f1400386fb0f7e 0x98c1508763037a 0x6440d281ad0daa 0x1cc429b812b11be))) (q (q (w 0x5163bc80a1028a 0x153c3bc82570141 0x16ea050c12b028a 0xa7434f8a6b028e) (w 0x51623084ca8257 0x1de4050812b0ec5 0x93c1bb83068143 0x25c4407412b8aa2)) (q (w 0xe7c2de41478c8a 0x2b3436a425789fe 0x22a150c83b103e 0x14d450a437782ea) (w 0x1ce1568072873f 0x4fc114887f0779 0x23f446485150c6a 0xd1c26983210832))))) (q (q (q (q (w 0x1e0c1548a70877b 0x130e32784c28a1b 0x1e72292c553109d 0x1e5231ac47d08ea) (w 0x173c276819d064e 0x6762ba89bf0c4e 0x9b439581170115 0x20ec40f8ad8822f)) (q (w 0x1c5433985988d33 0x166606880cd0cb6 0x1c8620a87b712b9 0x3de15181cf01ed) (w 0x4fe09f865d12f9 0x24e075809301d9 0xc02075c64f0fa9 0xa8c12780eb0c9e))) (q (q (w 0x1d662438af681d7 0x1e3e327817d060d 0x1ede243875915f9 0x1ef61af839706f5) (w 0x10341a586730d71 0x21a42e485d10c2a 0x12aa35cc4870842 0x24425747bf8136)) (q (w 0x29243de408f811e 0xd14080852d0d72 0xf2c25581b30b0e 0x8a42e8840d0a26) (w 0x1fb406a887d050a 0x185c56b85c90c2a 0x121c2fc842110d2 0x11c00081c48123)))) (q (q (q (w 0x1a1c1cb835f074e 0x1dc328878d0cc6 0x14b425580910cce 0xd1428981010796) (w 0xa1420681b30452 0x174430b86150b0e 0x172443e80d501a6 0x17e456b87ed10d2)) (q (w 0x602c84870842 0x1c943a282390ea1 0x27ca023c74b0dda 0x2c1a02cc5cf0a1e) (w 0x1642064077852e 0xa22048c4870baa 0x9f4207407780ee 0x24403b80d58bb2))) (q (q (w 0x1402114c1bd0a6e 0x286408042398066 0x12b213ec1b30502 0xaa437542978f7e) (w 0x19421d3c8290de2 0xa5c1ef83f106aa 0xf2e21f87e886ab 0x17e452e83fd0dd9)) (q (w 0x8a21fec3350842 0x424384210bf2 0x104c22989f28453 0x8a402380d101aa) (w 0x121c21085f90062 0x21ca023c60f0002 0xcc0eb83fd1556 0x13ac1a983ed008e))))))) (q (q (q (q (q (q (w 0x8a6419886a808f 0x10844138297131d 0x11a406a87f515a2 0x121c21085f907be) (w 0x183c00082c70592 0xa5c2bd83b687fb 0x1e22206c5751296 0xd2c25785b701a2)) (q (w 0x1aa434e8589079e 0x121c33386610e9e 0x1b8c3468522879f 0x3443768af514ba) (w 0x16240d8827d0512 0x114e2c380d50ab2 0x1dc14085130825 0x406a80910a5e))) (q (q (w 0x143e2fc8421090e 0x1d04163845306f5 0x119423587090a1e 0x17e44f9840d08c2) (w 0xb1c16484870842 0x11c3a8860f0002 0x1d041a983fd0e96 0x91e12386ce808f)) (q (w 0xf240688acb0e9d 0xa5c255855b0f12 0x10842fc894b095a 0x416382c9090e) (w 0x1c9405a875086f7 0xa2413e8351001e 0x1d3c068855d0b12 0x1d0416382c90f12)))) (q (q (q (w 0x9f205ac58701aa 0x25cc3db8751001e 0x8a439288050a82 0x29243ac815f0dda) (w 0x1cfc162815b016a 0x11942c3848701aa 0x27cc000837b08d6 0x1d142fc84210c1e)) (q (w 0x170205ac741008e 0x16ec3a883b1001e 0x4342a089e31306 0x4bc0948725022a) (w 0x156439f816f0452 0x1bb406880b284fb 0x19ac2ae858904fa 0xf1c1e6875f0e9e))) (q (q (w 0xb1424380b5095e 0x119423087090b0e 0xb1c1bd846908d6 0x183c4f980010592) (w 0x11c3a285f90842 0x21c38340478e82 0x121c2fc8a7e810f 0xdec1ee8a308167)) (q (w 0x3445778779081e 0x283441486f10892 0x17e43b7870d005e 0x2cc1a984870842) (w 0x16cc58b85da816b 0x119423583ff07ba 0x18ac163837b08c2 0x121c00080d515ae))))) (q (q (q (q (w 0x112405985f90842 0x9f61a980b50556 0xf9c1af80230cb1 0x19a420782890952) (w 0x11406880ed01de 0x1cc437d837b0a82 0x406a8ad70592 0xdee2fc8421090e)) (q (w 0xdec20c846906a9 0x17e415582a904fa 0x416384870842 0x2ce50680b50166) (w 0x244285851300ed 0x35416382c9131e 0x19a42098077890e 0x1952048c48701a2))) (q (q (w 0x8740c181c50332 0x19bc344855f0ab6 0x144c1a586970d3a 0x2d6207828907ce) (w 0x15741a586730d45 0x2d420485db00b2 0x23c3ac846b08ca 0x2cc1638077052e)) (q (w 0x35456b860f008e 0x121c2108a7f0002 0xbc38640598bf2 0x2ce40d286c6805f) (w 0x11ac3db83ce80ef 0x1dc380840d0a7a 0x1ba412f88df160a 0xa041d3802f0556)))) (q (q (q (w 0x1642db88ef018e 0x17e456b8a7f0122 0x2cc16382c50842 0x121c00082c9008e) (w 0x16f2000c047141a 0x46c15c404787aa 0x1de30a89ec80b3 0x1c32047c64f002d)) (q (w 0x5f4327809182c6 0x1c3438480010556 0x2d6220893c8167 0x28e40c1c2590f29) (w 0xaa4383841f0af2 0x1234060839904e2 0x1b84433869307e2 0x97c38785f907be))) (q (q (w 0x118431384290e1a 0x71605986e90c1e 0x624383841f0e25 0x15f438f88bf09c2) (w 0x11c438b857304be 0x189c0e2871908ee 0x1c34307800108c2 0x1c1a0e2c0b30dd2)) (q (w 0x11ba13ec25f1356 0x1754207848d09fa 0x27c44f1894d124e 0x252c13e853d0336) (w 0x1c3c00085f90afa 0x1ba4068870d0852 0x91433f427d8166 0xb1c58a89ad06ab)))))) (q (q (q (q (q (w 0x17e446583791472 0x10a4068870f0002 0x2cc37486e1091e 0x91433f80ee86f3) (w 0xdee58a80450486 0xe9e16389df13b5 0x1df4077835503d5 0x1c3c0008379074e)) (q (w 0x123c307842901a2 0xd5605986e90dc2 0xf541bcc6af0995 0x1c4c29685370c9e) (w 0x123c514837b06aa 0x10a400086e10902 0x1c7c45f8707038a 0x1ba4068825f04fa))) (q (q (w 0x9a0e2c70d0166 0x10ec01880278a9e 0x28a41bd4355878a 0x1c4c02280ef0266) (w 0x1c1c0e2871906aa 0x1c3413e871f117e 0x97c21480010bf2 0x2ce05986e901a2)) (q (w 0x1c22099c64f0729 0x2d6424f40b38166 0xc142d883db0996 0x193c23c81770d06) (w 0x71449285ba838b 0x127a0e2c47902ee 0xdfc1e984cb02ae 0x10ec1ea84ce84fb)))) (q (q (q (w 0xdee1ed85b086ab 0x132c26483d5088d 0xfac19b831886ff 0xe9e1eb808a872b) (w 0x22a1d8c3eb0631 0xfe20b5c17b02d6 0xa6400e417b8aa6 0x3d41668228803b)) (q (w 0x14c33a82fe81eb 0xbd42a581f50533 0x1bd407f41f5854e 0x72c36782a7080e) (w 0x152a07ac0f503ea 0x1607a8005048e 0x3d603583af04f9 0x7bc02986750521))) (q (q (w 0x3ea0f7c005054e 0x3ee15388450d9e 0x3ea081c8450205 0x6843a241f581b6) (w 0x69c3a24247800a 0x140fa82470d66 0x5f421e8104848f 0x1d3403f875484fb)) (q (w 0xa9c0d3812104fa 0x69e00e8247000a 0xa4600e82a700fd 0x1e3c32787c90ce9) (w 0xa4413e42f582fa 0x2b8c3a6427d854e 0x7d4123800504fa 0x684090875484fb))))) (q (q (q (q (w 0x48435d41a1800a 0x7d40d3827d0342 0xf6c07a81788343 0x1e3c327867503ee) (w 0x4843e9807f02fa 0x7cc00e82a70f96 0x130c32340f5800a 0x5f43c781050cea)) (q (w 0x4843e987cb00fe 0x91c0d080f50056 0x140f9801d054e 0x40e153810281eb) (w 0x1c0a07ac55501e9 0xa3c17f417985ae 0x3ec06e86cd03fa 0x3d442186cf054e))) (q (q (w 0x140f682fe81eb 0xb3415381cb0d9e 0x52422180ea81f7 0x68607d80f507da) (w 0x113c33a83db099d 0xbd43c7864f093e 0x5e4366817d0242 0x69e0d080fb054e)) (q (w 0x1c6c389807f1325 0x1b3c17b823e80ff 0x7f416a85ab020a 0x3ec15381790d9a) (w 0x7b600281870342 0x6440a4812100fd 0x69c07d801d000a 0xa9c082816f01ea)))) (q (q (q (w 0x6ac361401d8342 0x14082816f003a 0x68408180db054e 0x3cc14c401d83da) (w 0x740f882a703de 0x10f42024005800a 0x1fe002877a803b 0x3ce2f785e10c15)) (q (w 0x6c407ac34f023d 0x5a07dc54900ca 0xa3418341038902 0x10f439c41218c9e) (w 0x105c24384e68293 0xd44c641a187be 0xa5c2c88788806b 0x121430b84631562))) (q (q (w 0x7b63258780834f 0x10ec1e2803115f5 0x138c29241ef87aa 0x7ce1ea84c483e3) (w 0x7d61ff83950809 0x97414f86c504e5 0x18740f641f787d6 0x193430c884a83db)) (q (w 0x91e2dd8304847f 0x18e424c85bb0b85 0x99c4b5427d8c9a 0x5dc23c8354851f) (w 0x193c37242918c9e 0xb5e1ed84ca8533 0xc020b6c16d0b75 0x5b418040ab8156)))))))) (q (q (q (q (q (q (q (w 0x2aa0b6c64f0606 0x15044db42f58c9a 0x5f415586ca85ef 0xf2612d89e0872b) (w 0xf362fc8537102d 0x23ac240837b0995 0x96c54d43cf858a 0x6c01081e687af)) (q (w 0x8652181948037 0x821e1c2410785 0x1a8a010c5d507c6 0x1d21f3c6110c26) (w 0xd4415f40758066 0x24ec54e42bf8c96 0x7c07843f98902 0x50a078c32b0046))) (q (q (w 0x50e06685ff0916 0xe9a195c43b0f59 0xa3426484cf0932 0x11640a8849c874f) (w 0x35606a828887fb 0xb240a1440793ee 0x1964144414382ba 0x10362d8816c8813)) (q (w 0x105e30f826b165d 0x1d32221c4490809 0x114e39e84478002 0x1d8a22cc4810995) (w 0x472245c7cb0002 0x437e449d822a 0x7c2261c7050953 0xf9407a41f18346)))) (q (q (q (w 0x3d61b881d103b2 0x1e521b8c16706ed 0xdde1f883e307c2 0x3ba1f0c485143d) (w 0x106020835d0136 0x26e18680cf065d 0x1d5c3bd80010f05 0x1a4c119819c865f)) (q (w 0x1d2432d419d88d2 0xa5c55883b686bb 0xf8e30e8894876f 0x131605f846d0625) (w 0xc84388802107e1 0xdda010c53f0862 0x14840f0831d036a 0x15e42bf8215042e))) (q (q (w 0x123c31943778ae6 0x10a43a644e78be6 0x142e0b5801689fb 0xabc0be8649060d) (w 0x148e42f812c8a1f 0xc5a292c78b0fad 0x14fe00a800b0026 0x4022a5c43b0f61)) (q (w 0x20a2adc38d069e 0x29fc16285870f22 0x128408a848111d6 0x132c24b85ba8abb) (w 0x157e32786af0b8e 0x3b22bdc3d50d35 0x1c6a076c0d1083a 0x6242c08aa10aba))))) (q (q (q (q (w 0x17e43d587cb1182 0xcc29e85250fb6 0x14b40de85410366 0x1c6c1fc87c2883b) (w 0x2544550864f07aa 0xfe630785730b02 0xd842aec2530b81 0xe345058101022e)) (q (w 0x148436f80071542 0x23041fc8a8510e2 0x17e42f185dd0f56 0xcc29e85250fb6) (w 0x6f42a081b3083a 0x216c31843618a5a 0x183c12f86210772 0x1f6c2fc88c11542))) (q (q (w 0x161c28f853d0a4a 0xcc0d983610106 0x1c4a1fcc52d037a 0xc5c47a82b90222) (w 0x9d416281ad034a 0xfe4307825f0c62 0xd8404080830b0e 0x1f6c2fc852d0066)) (q (w 0x6f42a0853d0a4a 0x14f43eb43178366 0xc5e3bd874d062e 0x1abc2bd844f002d) (w 0x23d21b0c3d50882 0xc1415d85a910e2 0x183c2fc8631058a 0x161c3b9828d0c9e)))) (q (q (q (w 0x1d143d980010736 0x40404085e30bba 0x152418b8541069e 0x6f401981b30a5a) (w 0x28418e8b0087f3 0x9d2292c1ff0a42 0x188412f8723093a 0x230429285810f3a)) (q (w 0x127601980010eaa 0x3b41a58a370d2d 0x1c1439080d111fa 0x6d43d187bb0fa6) (w 0xc5c2a085f903be 0x152c01981b30a92 0x76c0de852d07f2 0x34451b89408a4b))) (q (q (w 0xfc401183768b57 0x120426584611296 0x6f40ef852d138e 0x77e18b841b07be) (w 0x1dc2c684dd0d6d 0xa0413f86310bb6 0x219a03bc60f0bf2 0xc440ef8481028a)) (q (w 0xf7c20d8077138e 0x17e40de81b50372 0x1d2a0a2c3170a7a 0x14940a281df8142) (w 0x12742a583d50d5e 0x14b42a4831703b6 0xfe40de80330366 0x1d54003854c828b)))))) (q (q (q (q (q (w 0x16042d2879d0202 0xcc2a481891182 0x130c1be875484ff 0x1f4c1ef88d10b56) (w 0x108400087a304fe 0x17e40da81450c9e 0x14b42a483170a82 0xfe40de80330366)) (q (w 0x14b42a48783028b 0x9fe0de80330366 0x247408d846108bd 0x2304045831d1302) (w 0x16942f0808d0a42 0x2044c7839b071a 0xd14240848f0202 0x9fc03b88fd138e))) (q (q (w 0x14b40da81b90366 0xcc29e85410bf2 0xf7c0a283f9037a 0x142a08dc3170836) (w 0x9ec51c86f10882 0x4042c3839b0c62 0x271c18883450902 0x183c1ea807711fa)) (q (w 0x6d40dc81b30002 0x15042fc852d037a 0xc5c20d83df0a7a 0x14b42a4811b0f06) (w 0xfe40de80330366 0xcbc2a54077828a 0xfe40a280770ef2 0x6cc13c81db0a92)))) (q (q (q (w 0x1de0de80330a5a 0x1dfc1b2864d0585 0x6f40d985490bca 0x1dc52c853d0a5a) (w 0x1c0459b88fa8237 0xf542bd83550996 0x1cba0a2c0010c9e 0xe6443380230af2)) (q (w 0x9ee2fc894b123a 0x9ec47d82910165 0x1dfc357814508c2 0x46c3f2800107aa) (w 0xc5c03b8a590f36 0x76c29685410a7a 0x16203bc1bd036a 0xf54285405985a2))) (q (q (w 0x5162fa87608237 0x100a0dac4711305 0x23fc58940bb8176 0x75c454427b864e) (w 0x2ac14a427f835a 0x3c2c182568157 0xa061a3814484af 0xb0e1ea81b10d5d)) (q (w 0xc4632487d90fa1 0x9f218bc1ad0d8d 0xa3453484cd0976 0x20540f786fa865f) (w 0x1fac2998701128a 0x85c10a81e286ef 0x100c294876a8733 0xe0c51543f988c2))))) (q (q (q (q (w 0xe0e19a84d107f2 0x11840f182151455 0xfac13a84030322 0xe0e19a838304c6) (w 0xa5c00d86570d01 0x1bec23483f3095a 0x34c20586f70706 0x1c0437986fd007a)) (q (w 0x146c26d85d50a66 0x20240de8289027a 0x14dc1bb83cd0bae 0xf5c06143838bf2) (w 0x175437983f30036 0x193c18240c38bf2 0x34c3ca89b90482 0x1ba434b81770692))) (q (q (w 0x30c233846d0cde 0x175c14486f306a6 0x9143a740c38bf2 0xfd41ab81e90442) (w 0x19bc33b80d70162 0xa2409e846708da 0x17e429b8809037a 0xf5c50443f9868e)) (q (w 0xd1c1fc83f30036 0xfce2fc8537037a 0x1bcc1f980c30ded 0xb1426c84db0baa) (w 0x14dc2eb8809037a 0x9e21d80268187 0x9c37b83470df9 0xd141c180c30df6)))) (q (q (q (w 0x1c041bb83cd0a36 0x14dc0ed85f90a66 0xad45964027837a 0x1bb40ed8279004e) (w 0x2c844dc8a06804f 0x1f1c122835c8187 0x34406680c30442 0x1fc4405851b09b6)) (q (w 0x17e44c28b1b079a 0x9e01381bd0a6e 0xf841a4859f0e9d 0x1a3c16587890002) (w 0x394330866d0d3a 0x17e428d8b1b004e 0x1fc40de880b027a 0x30e1e684d90a6e))) (q (q (w 0x1f943bf86230e3d 0x227c3a8435d858e 0xd7406180950322 0x14dc3f881bd004e) (w 0x252061c5330efe 0x98413a435d8322 0xddc44f86dc86ef 0x2bc0c880270e9a)) (q (w 0x1d3412f8b3886ef 0x39450483770186 0x14dc2fc8b1b004e 0xf3426d85d7037a) (w 0x292402440c38332 0x34c20586550cca 0x3940cc80c3007a 0x17e428d8b1b004e))))))) (q (q (q (q (q (q (w 0x8441e684db1016 0x1dd201ec537037a 0x88404a880b027a 0x1fc40de803d03c6) (w 0x11ac1ce40498a6e 0xd24353899106ae 0x12400083e10c5e 0x85410986610d3a)) (q (w 0xf40f180950442 0x17e428d8b1b0422 0x1fc40de880b027a 0xf3426c85cf0a6e) (w 0x12614584ae807b 0xaac46c80e10801 0x1eac19a874d0187 0x10543eb877b0f96))) (q (q (w 0x35c05785330856 0x146c1a4869d0cf6 0x17e401380e5086a 0xf421083cd0bae) (w 0x146a01ec1bd0a6e 0x1d343a280af868e 0xf542a785c681a7 0xb14155816c81af)) (q (w 0x14dc013803d0fe2 0x84e3a6877b027b 0x1b2c24f815702d9 0x113c32783d5002e) (w 0x11041ea857b002e 0xaac29987af002f 0x14dc0de8213015e 0x193c013817d0bf2)))) (q (q (q (w 0x14cc3a84221807a 0x24743a542218442 0xdb457d8461063a 0x20b422083d50af6) (w 0x13ac327813d01a6 0x6f429b85f90442 0x84c018803d004e 0x1d0a09ec73f01a7)) (q (w 0xf5c1f889d308da 0xf7c1e683f50036 0x6f429b85f90836 0x7bc1b6831d0ef2) (w 0xc401e83d50a9e 0x6e09e80d30426 0x14dc0de80af0ee5 0x110400d40af8bf2))) (q (q (w 0x84c01e8027015e 0x14cc3bf401b81a6 0x1c6a00dc0d30036 0xc5201ec6e901a2) (w 0x295c41d80c3067a 0x1bb2057c2ab0542 0x1fc39440d389fa 0xc54200413d8eae)) (q (w 0x71c103818e83df 0xd142a2418f89d2 0xec32a41c7947a 0xd2c2d5869701da) (w 0x28e447e825904b6 0x2fc47340ed81a2 0x81e0228210817f 0x90c32b858f0cb5))))) (q (q (q (q (w 0x25dc0cc83c1048a 0x11402587c71642 0x5041654213837a 0x14641a486e10c5a) (w 0x8ac34586970bae 0x1c54122836a8443 0x8ac1108289019a 0x6f44c281990caa)) (q (w 0x3441a4425b8326 0x96c2e582830a32 0x6640c986550d2e 0x8820c9c1bd130a) (w 0x16641e0828913f2 0x79c04a89df0076 0x6c21982130326 0x17e40de8537130a))) (q (q (w 0x64e01f89c8812b 0x7f20ccc3d91235 0x5a436c41fd8a46 0x94c2d842138606) (w 0x4d2109c2130db2 0x21a425682971562 0x4d6234860f090e 0x58a110c0cb1695)) (q (w 0x12ba12dc5b102fe 0x137a145ca330ca6 0x222c3ce80310b06 0x153c19a8afb0656) (w 0x48214bc43b07aa 0x93c2a882a300b6 0xa860e2872280b7 0x842165c7a30129)))) (q (q (q (w 0x150402280ef0e8e 0xd5e07687da8693 0xdae16584330f46 0x97c1a48a290325) (w 0x150421989af0f46 0x1ee445c876d06d6 0x1f4c39187830c9e 0xd263aa850d0e76)) (q (w 0x1143d982911615 0x39413c80d101de 0x1cec1a487db0852 0x1e0a1a4c7550a1a) (w 0x1d541a4876d1366 0xd4c22443498e46 0x1a8c202869501e2 0x8cc230846b063a))) (q (q (w 0x189c3e989e309ea 0x1e8c07288a7033a 0x1cec0cd853d086e 0x15f43aa83490a1a) (w 0x64458a87b2833b 0xa221bbc51d03fe 0xec0ee89850306 0x1e8c4e880cd139e)) (q (w 0x60e10a8232819b 0x2ce40d28a870239 0x118412f827515ba 0x18444a886270fa6) (w 0x15aa0eec5590af2 0xfc43e983350942 0x12041c885d10a9e 0xe4c25886270f66)))))) (q (q (q (q (q (w 0xe3c235859f0afe 0x90c0c180cc8707 0x1f6a066c437048a 0x19844e780450516) (w 0x1db421b850d0e76 0xa220c1c7a30d4e 0x1243ca80d104b2 0x2c540f086530076)) (q (w 0x1c40dc89850f3e 0x10dc286873b0306 0x1974358876d1172 0x10740f040498f46) (w 0x124c3cf86ad085a 0xfc55780d10192 0x1974358804900da 0x33421b87a30d46))) (q (q (w 0xa7445c876d03ba 0x143439d87830d32 0x12b424187da8093 0x1c8c1c1804908ca) (w 0x10dc3aa819d0fca 0x178c13a40498692 0x1c64de876c80db 0x3c1bb838d1645)) (q (w 0x22941af40c98b02 0x222c0c8831d162a 0x11427085810f6a 0x2b433a40cd8a82) (w 0xa742008307097a 0x1ac02f83b10eda 0x6b40d284fb0096 0x143439d80e50322)))) (q (q (q (w 0x17e3d9847708f2 0x1db42e18587004d 0xc741af89bd078e 0x16040ad805f0a0a) (w 0x3242a0804509c2 0x1ecc072895d019a 0x1cec23887a7052e 0x1e0c32787550a1a)) (q (w 0x644038405f8092 0x90459081eb037a 0x1142a080c900be 0x193c14b87a70f66) (w 0x1e0c3aa850d0e76 0x22e41b5876c80bf 0x143439d864f0f72 0x1e0c3aa872300d7))) (q (q (w 0x285a038c05f0fa6 0x160427082cb001e 0x11cc3dc879d0eda 0x1c41a9872308f6) (w 0x143439d805f0fa6 0x17e3c1864f0eaa 0x3c29089e9142d 0x44c35d40718066)) (q (w 0x2b60d681a50f32 0x2b44ba802d00e9 0x1c42c185810f3a 0x1db4165800f0066) (w 0x56c28687b90e76 0x193c1f6805f0092 0x1c8c1a987550f06 0xb40358754805b))))) (q (q (q (q (w 0x1f4a016c7830e46 0xb63c1802d0542 0x65202fc50d0ea9 0x11b43528711017e) (w 0xd4c1908021008a 0x1db40e287d306d6 0x14f43d187b91172 0x1cec3c1864f0fca)) (q (w 0x1d54391802d00be 0x1db40dc81e28043 0xe5c4e889b30486 0x15f44f184f5169e) (w 0x1e0c3aa853d0336 0xb42be8232805b 0x84024815d02be 0xb402f873a805b))) (q (q (w 0xbcc1e080c8805b 0x21240638635058a 0x1aec08880e911e6 0x56c46f81ad034a) (w 0x1f9434c829d0eda 0x1cec3aa8723005a 0x1ae024878300be 0x25445c841f06ad)) (q (w 0x1c63d1873b0eda 0x39c06085d30811 0x1a4c03888cf0c4e 0x1e8c03587d308d2) (w 0x22e40af815d086e 0x1f9434c829d0eda 0x17c39d8755005a 0x8602480210f06)))) (q (q (q (w 0x1c5a016c3950e11 0xcbc2668583092a 0x12632483070242 0x1242dd8499028d) (w 0x1c1c29b8a930e3e 0xb644e581b306ea 0x1c2414e823f0c12 0xaa418840498c92)) (q (w 0x12438580950e0e 0x1c24387802d0dd2 0x1c2c04a86e8805b 0xaa414e82ab0e0e) (w 0x17e384870f0093 0x4b2035c70f0129 0x1ffc0c08871010a 0x4ac0d48551149e))) (q (q (w 0x15cc2be871f0c9a 0x1c7c297867880e3 0x1ac3838071141e 0xb4234870904f2) (w 0xb6072805f0e46 0x21b44e582d905e9 0xb402f870b04ba 0xe92016c7230e12)) (q (w 0x17c39186cb02d2 0x1c7a016c02d0dd2 0x98c361405f8afa 0x20ec13b8271035a) (w 0x1ae384857d0e3e 0xb4307895102d9 0x1d6166807180d6 0xb440c886d30e25))))))))) (q (q (q (q (q (q (q (q (w 0x1c44408531059e 0x1c1c12f88bf0e3e 0x1c2c384870f012a 0x1c603586e900ea) (w 0x25440be864f02c5 0x1c4035802d0c1e 0x1ae327857a805b 0x1c3c38480490059)) (q (w 0x2cc38d402d8e1a 0xd94038c7230093 0x14f423481e480eb 0x2ce0cd80f8815b) (w 0x2cc38982c30609 0x2da05fc64f005a 0x1c2c189810b007a 0x7c33e83ef0556))) (q (q (w 0x197427a816d0d3e 0x4c42eb85d503d6 0x66c4f1857d051a 0x90412585bb13e2) (w 0x193c29e870f017e 0x24200fc46708da 0x23aa048c2ef0462 0x16c439183db08b2)) (q (w 0x1a7c38585f91202 0x2463278091058a 0x10cc391860f00dd 0xb0c374865f0e26) (w 0x2440ad817d02fe 0x2b41128461003e 0x1c34384802d0e1e 0x186c38b401f8a7a)))) (q (q (q (w 0x237a037c7810a4e 0x1d4041823b120e 0x161c016803304f2 0x183c16285f30c62) (w 0x244166870a8123 0xb400782d30e46 0x26cc024870a8123 0x193412b806e8093)) (q (w 0x244024872300ca 0x1c3400f871f0066 0x7e38481db005a 0x193c2e283db0819) (w 0x18c416281208093 0x17cc30785870736 0x93c01683510092 0x1c22024c01f0e0e))) (q (q (w 0x7c38380490552 0x1c1c507805e8093 0x1244a88709003e 0x44391401f8c1e) (w 0x46386802d003e 0x18ba00fc0750e15 0x76400f402d8896 0x10fc42a80c2803f)) (q (w 0x180c38b4049866a 0x7c019800f006a 0x23b200fc0110e32 0x1664201828908c2) (w 0x1c4c01d8215066a 0x64c10881e313be 0x14dc0de80270096 0x1b0c1d88007003e))))) (q (q (q (q (w 0x1c2c0c881a5035a 0x1c1c38789b304ea 0x97c52a86e9141e 0x1c3438480110e32) (w 0x9e4d9870a803f 0x7c38685f90e12 0x193c12d816c803f 0x191454980648097)) (q (w 0x93c2dd87070932 0xb64326801f0e3e 0x1874338405f8e1a 0x1be304870d05b2) (w 0x193403ac28d0609 0x246386805f05b2 0x15cc40181d301f5 0x24453485e504fa))) (q (q (w 0xf4c304801f0e3e 0x8fc03784950e2e 0x48c53a406f8e1a 0x182416c82a30242) (w 0x24403787068123 0x7b202fc70d00be 0x7c38f82d31526 0x10ec175406f8e1a)) (q (w 0x1940a2871b15a6 0x1334322828d0b0e 0x7c38f80110e32 0xe9a048c70d0c9a) (w 0x10ec1ea87dd0df2 0x2b4c15f40ad8c9a 0xf42148413015a 0x24424084950e36)))) (q (q (q (w 0x4438c850f0dd2 0x93c02f870b0bf2 0xb4c386806f0e0e 0xff415e40118e1a) (w 0xb4c1f186450bc6 0x44386864d0c3a 0x14cc16980868023 0x1c3432689cb0e16)) (q (w 0x17dc26985170366 0x19429785870e36 0x1c2400f871f0022 0x1c34384802700e2) (w 0xabc41487248023 0x9e0bb8010803f 0x1e0c010837d0e09 0x3fc02986f48043))) (q (q (w 0x4201ec16b020a 0x17e05a805390f2 0xffc037c4790021 0x86010875480e3) (w 0x1cca043c3b107fd 0x88c01040918002 0x2de1a3814c815b 0x4205fc4250e65)) (q (w 0x1c9a060c7290c46 0x1ca414e80918122 0x1ca2060c0c10042 0x209c3c940c3805e) (w 0xdc400840c9861e 0x13542bb84ee819b 0x3a60be87f681cf 0x3ee29785370e6d)))))) (q (q (q (q (q (w 0x4207fc1670021 0x125c40c412382ea 0x200c298872c8257 0x51e26d8aea8263) (w 0x226a0a6c2910021 0x39440a415d88ee 0x59e0b7801082c7 0x414272802911ad)) (q (w 0x2a82026c2a5009a 0xcd446083e91116 0x5ae23a801082d3 0x5be1f482651611) (w 0x5d63d284510805 0x5de3b480010fad 0x443dc80ed020d 0x42076c41b0c9e))) (q (q (w 0xdf437b410788e6 0x60e08384ca8303 0x420cac3d90ab9 0x12455d419d90a2) (w 0x76414741c59306 0x287439e8451035e 0xfa41d080490796 0x1bb40ba86ee8093)) (q (w 0x222c0e283e90092 0x12619a80331182 0xacc2ee812b0241 0xee405e4121847a) (w 0x764355854301be 0x132421e834f0242 0xf6c2da808b092e 0x26941f484710abe)))) (q (q (q (w 0xcc1cd838d051a 0x193c290833d0472 0x1a7c22d816c817b 0x18c206fc29d0c9e) (w 0xb142d882ef0332 0x4ae09780108243 0x1bfa097c0e301f9 0x1e820bac3e9087a)) (q (w 0x15fc31341998c9e 0x17a446a41af88da 0x93c32780e8838b 0x180c2f5815c81d3) (w 0x153c57d888b0a7e 0xcac21d833507aa 0x776325802082bb 0x820f2c61d0041))) (q (q (w 0xe04301406580ca 0x7b61e98a7283d7 0xa7412e80ab0d79 0x84624a80208157) (w 0x9ca111c5e107fd 0x101a118c5e31052 0x8b211cc42901a2 0xa940bc422d830e)) (q (w 0x8ee2a78b2882f3 0x3211fc4310645 0x93c14c400d801e 0x98e019827e84b7) (w 0x8da138c2670dad 0xbec0e4418d831a 0x8de30786308393 0x46a13ec5ef0ed5))))) (q (q (q (q (w 0xcc12b411b8882 0xf6153803c84af 0x9ea13fc601073d 0x193c1b0427b88da) (w 0x16e002805a8513 0x5a205bc601016d 0x193c1bc41698bd6 0xa3e2f9862e8517)) (q (w 0x8e206ac60501a9 0x18041de42398c0a 0x4d62fe81348523 0x8214bc6050b55) (w 0x186401042998c12 0xafe30d80208543 0x82165c3650041 0xb8c01042cf8c9a))) (q (q (w 0xb8e31e802085a3 0x82175c5930041 0x18ec01042f58b36 0xb6616c802085f7) (w 0x82169c2d30041 0xb6c01042e985d2 0xb7616e802085b7 0x82173c2e70041)) (q (w 0x192401042e585ca 0xc8e24c80208623 0x82195c6450041 0x190c010432f8c82) (w 0x8631f80208693 0x126a1abc629093d 0x44400843618c52 0x44e08980108223)))) (q (q (q (w 0x42086c10d0021 0x454008410f821e 0xd9623e8010822b 0x420b9c1730021) (w 0x11ec008416582ca 0x4a6094801086d7 0x42093c1270021 0x23c400c4011824a)) (q (w 0x77403285bc8033 0xdc617a808a824b 0xa062c3828100c9 0x12421bac2f5065d) (w 0x2d1c3bd437784a2 0x15540f6856e86f3 0xc6045803104a2 0x26020c1c1230305))) (q (q (w 0x4340ac41ed86d6 0x23743bd415985c2 0x1012170ca61068a 0x5ac41c438180de) (w 0xd1c213835a8707 0xb9416881d486b7 0xe3e21e807083ab 0x11a1c9c3bf0255)) (q (w 0x8843bd40478362 0x119c33783130d2e 0x252c549827b0846 0x1c4407389f10afa) (w 0x17cc3b7853d0336 0x1943a942218866 0xe5e0d88a6e872b 0x52c1cec1730115))))))) (q (q (q (q (q (q (w 0x2141068058873f 0xb4c19740598716 0x19416782cb041b 0x14fc03c43a583ca) (w 0x179415f82a1074f 0x94c10543b98596 0xda401b823509e2 0x193c0ec85dd0bc6)) (q (w 0x46c0a98276806f 0x6c41b9420b82ae 0x82c2dd436987aa 0x5f40b683090496) (w 0x82e01987a482db 0x2ae21b9c2990041 0xcaa1dec2bf0542 0x7741b943cb85ea))) (q (q (w 0x2b416583a686e7 0x1f02056c1dd0772 0x8419784b502ae 0x22a0abc3510596) (w 0xc2216dc2dd05b6 0x252c03243a7804e 0xeb40838980879b 0x11841e643d98ac6)) (q (w 0x6c4d343cd8ae6 0xeb41e68107132e 0x7ba1e6c5630b0e 0x2c00a80130632) (w 0xf32005c471087a 0x28341ec82a9053a 0xf36007807883df 0x193c154824f074d)))) (q (q (q (w 0x1a9421786f687b3 0x11844a583a487c3 0xaac0b643e38ae6 0xb4a1f7c64f02db) (w 0x1bc3ad43f39556 0x12dc1e5828c87eb 0xfec01a43cb8c9e 0x2405383690686)) (q (w 0x8bc25981d504aa 0x1714010832f0106 0xf5412f81b10596 0xd6169832a8013) (w 0x15cc23089ef03bd 0x8bc19081de845f 0x10bc3e5422f83ba 0x8be037822f084a))) (q (q (w 0xd0e15f82a112d1 0xda63d4841b0f55 0x158c1fcc10712d1 0xfe21fdc22f075a) (w 0x821fcc22f075a 0x422036c1dd00da 0xc226867d0272 0x120420780b10f2a)) (q (w 0x1e140c8819700da 0xc9c01187ab07be 0x22041f187728007 0x22dc43385730006) (w 0x1eac2fb84610f52 0x8bc1b4834307f6 0x1bc1d683f90ab2 0x1cb2001c22f0e8a))))) (q (q (q (q (w 0x296403283b902ae 0xc2968a770a76 0x1dfa001c1dd075a 0xf9c313406d87c6) (w 0x115414281c10cae 0xcac1b982c50ed2 0xd1c240841115da 0x8c18f806d0832)) (q (w 0x17dc43383df116e 0x7742b984610fae 0x1f3c3d7842f0f36 0xeb400183bd00de) (w 0x158c0838ab88047 0xe1d680030046 0x16041d681071305 0x77a011c1ef0006))) (q (q (w 0x3c056406d836a 0x160408383f48163 0x2602084c3ad0006 0xf7c2d98481006a) (w 0x25a4084802303ba 0xc2c083ad020e 0x4c18d8aa10162 0x8c083859d002a)) (q (w 0xe1d680030b02 0x29c19582db1301 0xc541b6836f0966 0x14fc00a80130b8a) (w 0xeb42c0854f0b3a 0x4e00183d503ba 0x8e1f983cb0609 0xd600983ad0b09)))) (q (q (q (w 0x8e2dc81dd0045 0x2c614c82e9065d 0x6c42aa80230a11 0x8e00980030ae6) (w 0xddc19182e70655 0xc1ea81dd0e52 0xeb4004873e8213 0x15942b3800303ba)) (q (w 0x15cc284400983b6 0x26084800903b6 0x16ec16d83230655 0x8c2e2800904a6) (w 0xc1ea81dd006a 0xc8c2dd40038026 0x41c00140098656 0x158c1d689828007))) (q (q (w 0x2aac083800303de 0x16fc25f85c08007 0x44409440138006 0xd61c983808047) (w 0x426126817305fd 0x4e60e584f91505 0x55e03282cf065d 0x6d612982cf060d)) (q (w 0x706136826b0db5 0xd1c0db814703cd 0x55a06cc0d90cae 0xb2c03282db0772) (w 0xf1c2538ae4828f 0x79e2c883b6836f 0x1d42047c17d011d 0x5743a541ef9526)))))) (q (q (q (q (q (w 0x1084212841b0e8a 0x193c16a422f83de 0x56606e815884db 0x22c439e826d0e7d) (w 0xc2de42e78c6e 0x1cfc013864f0996 0xc6e275882d07aa 0x19dc01280cb01b1)) (q (w 0x19bc351809d0082 0x1141ad83911266 0xc6c3a283470872 0x16242c58481091a) (w 0x22c411b86330b0e 0x17d43a084e70c6e 0x1bb411781ef0a6e 0x3a439f40cb85ce))) (q (q (w 0x32e06587251162 0x4a206cc5f3079d 0x9c18285bb021a 0x8be01380d903df) (w 0xb9e39e86250dd9 0x51c269827f0e99 0x17cc48a427f8b0e 0x1d4413f860f060a)) (q (w 0x1d142d683db0c9e 0x274012427f87aa 0xd6c1c8809b0e9e 0x16c39280450872) (w 0x136411382c50e7a 0x146c11b80d10ea2 0x123451181450a2a 0x14d41a3828f091e)))) (q (q (q (w 0x1d1430785f30e82 0x1b7c08c845e804b 0x2f403185210746 0x16b42d3827f0116) (w 0x132c1f483db0b6a 0xe34146806d1306 0x10f437680250736 0x161c32784150876)) (q (w 0x132202dc74d07da 0xe6c1c6828d00da 0x1bc264409b8c9e 0x7cc012409d8c9e) (w 0x165437680d300da 0x26c04e828d02fa 0xfb42c3864f00b6 0x183c2f9881b0e9a))) (q (q (w 0xd44092405b8b0e 0xa64168829480db 0xb6414c80aa8137 0x2ae169877e813b) (w 0x51a05ec3ff0f9d 0x1942e2832d07b6 0x4962fc895a8233 0x516395810d0115)) (q (w 0xcaa0f9c1110021 0x187c55c427f87fa 0x283414e8176852b 0x7bc3bf431b8efe) (w 0x118418d864f03df 0x91a18fc77f1296 0x2f2193c10d004e 0x178416584b9012a))))) (q (q (q (q (w 0xf2c17a832f0656 0x794167879b051a 0x6c03240bd8efe 0x2f4123428d8b0e) (w 0xa34195827f0646 0x97c16781e5057a 0x8b445d40bd8efe 0x27a123c61f0572)) (q (w 0x64c122803f0432 0xe6a04fc4af1316 0xf1c2e185870036 0x594045821f013e) (w 0x15cc182815b02e6 0x434123409f886e 0x92c2dd8253028a 0x15fc12f879b013e))) (q (q (w 0x1cdc05e831f0af2 0x1dfc14e87690552 0xdac14a409f941a 0x97c0f78145020e) (w 0x56e04f877f0332 0x92c0ccc0270609 0x27e04f877f02b6 0x183c232848503cd)) (q (w 0x7be21b87ee82b7 0x90c0dc89850d59 0x6e62fc86a303de 0x50c0dc841f02b5) (w 0x15e404f864f086e 0x1e6c05e831f0afe 0x1da42fc82a90e6e 0x27e3bf8a0d053a)))) (q (q (q (w 0x7be04f831b0155 0x86626580030b85 0x87e3bf82d3013d 0xbbc179837b0431) (w 0x8dc2c381ef05e2 0x27c16286330902 0x1da42fc821f0c1e 0x27e3bf8a0d053a)) (q (w 0xa0c21d810301a9 0x10a406880ed0f9e 0x193c1ea82c30fae 0x150452c85f90f36) (w 0xa743b4873700ee 0x2834154809f01f6 0x283414e81770efe 0x1cdc05e809f8efe))) (q (q (w 0x283414e87690552 0x27e04f80ab0efe 0xc0c18482dd0b75 0xdf438040ab82ce) (w 0x5a04fc77f013e 0x29c02e401782fa 0x29e169834880bb 0xd6037843d0069)) (q (w 0x4ca05ec3110231 0x1d4206ac02705a6 0x6cc05b409f813e 0xb4404d8293018e) (w 0x51205bc29904ca 0x3b61328a830212 0x1b0207dc3230235 0xf540d880470006)))))))) (q (q (q (q (q (q (w 0x42619184ca8207 0x6c41cb832d028d 0xb941ba4119859e 0x200c023411b83ca) (w 0xdac001898105d6 0x11041ea84cf020e 0x14c0ee80f90ee6 0x2c2023c09f0afa)) (q (w 0x2604045812f05d6 0xc8c10883db0052 0x14ac26484cf0682 0x14c1df812703ba) (w 0x10f41c0806f0d22 0xa40ee83548053 0xe14023877900de 0xcaa014c0530e52))) (q (q (w 0xf0c2e2404785d2 0x1dcc1ea80b18362 0x200c16580650166 0x15f429e819b0ef2) (w 0x1f8440040b383ba 0xb2c032834f05ee 0x14f40cd87731006 0x2c207cc6f10afa)) (q (w 0x22c17a85090596 0xf541aa80ff0246 0x774059806f01f2 0x27c29e819b0afa) (w 0x3ea014c7290052 0xbd40234085810a 0x2e23b800a808f 0x2d2058c1b10105)))) (q (q (q (w 0x2ce0ed80531052 0x4f205ac82904ed 0xf5a07cc5f70bf2 0x134418980390366) (w 0x13b4236823106a2 0x27bc49889d30a62 0x6440cf873f1066 0x14ec190842f0846)) (q (w 0x27c2be81db01f2 0x2ce059873e8073 0x1de401480390ee6 0x73c3a940398eae) (w 0xd3c29d82910502 0x3e620d809f0ee6 0xa401c807f0166 0xcb44c040398ef2))) (q (q (w 0xb2c1a880650a8e 0xe4029803480ff 0x2940ee84ce806b 0xcc4071812700d2) (w 0x14c1c08af501fa 0xd402b843d00de 0xd2201ac0390052 0x284408284b70982)) (q (w 0x71430580f3009e 0xf403e81cb05d2 0x10f401a8299054e 0x131201ac0290072) (w 0x24c44f784ed033e 0x10cc2be89d30846 0x16f201cc3210a76 0xdac001898105d6))))) (q (q (q (q (w 0xdc41bb403d820e 0xf41bf80ff0246 0x1dec2aa83d5166e 0x1d5c3bc80390ee6) (w 0x27c01480350de2 0x65c3098794809f 0x2d3c2ba86270652 0x9ec2be869313de)) (q (w 0x77402740b38866 0x9441a3807e809f 0x120419182110826 0xd1c0d9875280ff) (w 0xcac1628a3d0506 0x1dcc1a7828100fe 0x1dec06884290bf2 0x22c0c7808680ff))) (q (q (w 0xfac36283370dc6 0x101450880ff0246 0x10ec1aa883907fe 0xa404f873f00fe) (w 0x1bc01a87570de2 0xdfa027c1dd009e 0x161203fc0ff0646 0xbac17a80650062)) (q (w 0x1fc12883770dca 0x3e42aa83d5007a 0x13c01a80290ef6 0x243c04d40318ef2) (w 0x99416881e5053e 0xc60ee8030806b 0x22041e983a900d9 0x100c0c8843b0682)))) (q (q (q (w 0x29b40fb899507fe 0x1bc02780290e7e 0xa604f857d0062 0x1ff40a9805d0f0d) (w 0x9dc1d380170606 0xaf200bc0270556 0x794169825f064e 0x79405340318622)) (q (w 0x13d418e801c807b 0x762be819b00de 0xa2027c1e513c9 0x11dc295405d85a6) (w 0xc14146800880db 0xa402e80270622 0x1bac00b87248013 0x9e401483110012))) (q (q (w 0x5c41338a908013 0x1cf203fc0dd02f2 0x241888947002e 0x5e02e802902fa) (w 0x5c377809d0dd9 0x2600480290622 0x6cc17b85cb0eb9 0x134408c834f023e)) (q (w 0x14f42be880313e2 0xb8c17d82c50336 0x5e16e85bb05b2 0xf6c03285bb0431) (w 0xb6c0bf80171006 0x5e2be831105ba 0x6cc17b81250f55 0xcbc1a785e5023e)))))) (q (q (q (q (q (w 0x200c4a682cb0232 0x14f42be8311051a 0xbda04dc0170336 0x1d742f2811f0366) (w 0x19408c832f069e 0x16ec04d88030596 0x66c2be83110646 0x26e04f8029002e)) (q (w 0x29e195880300c9 0x5c2be83110136 0x1d204dc09f0052 0x17941a7811f03a6) (w 0x2f403281570362 0xc4419185bb1006 0x27c01480170afa 0x29c004809b0532))) (q (q (w 0x240148311002e 0x1c92004c09f0afa 0x2600480290062 0xa412783110331) (w 0x30c004c00900ba 0x135406780f0802f 0x2d3c27a84ef08d6 0xbda014c4370466)) (q (w 0x9d202ec045133a 0x31203ac57114ca 0x17c415e82c105ca 0x5a04dc1e50222) (w 0x53c16040a783f6 0x734446808b009e 0xb841ca85470ade 0xfc4297831d0596)))) (q (q (q (w 0x17443b980b30aaa 0x1dbc2fc89510072 0x79423484370afa 0xd43ab40b384be) (w 0x1de4378873f0166 0xfac165809a806b 0x9d40c88ae71102 0xd42be825f0ae2)) (q (w 0x2404f80a70e7e 0xc742214017802e 0x10fc1c186e2806b 0x29e43a81fc8137) (w 0x22a059c2610629 0xa6436781b500fe 0xc1a03fc2a505b2 0xe7c1a440bd8496))) (q (q (w 0x794169811b060a 0x52c30340c5859e 0x8341a483030602 0x23d2067c1e505a6) (w 0xaec13f8145040a 0xc142f1879102e6 0xb3c16981e5018a 0x3b206ec24f018b)) (q (w 0xb4c0f282990546 0x66c06e872481c7 0x5c004809f076a 0xc040b982da81db) (w 0x3c6154824f0ada 0x3c607880c11419 0x3b400b8009059e 0x78c12080c481e7))))) (q (q (q (w 0x165c0de819b0a5e 0x3b407982cf013a 0x2600b8009013e 0x83204ec5e909c9) (w 0xb3c03280ed83ca 0x2600482cb002e 0x6e200bc1650739 0xc4c27740f388d6)) (q (w 0x3b62f180ec81f3 0x302055c2cf0155 0x4342dd40fb8552 0x21aa07ec305057a) (w 0xa8c1668139002e 0x3fe1938128802f 0x416392800508a5 0x278c56384870e99))) (q (q (w 0x22044a5846508d6 0x17cc082819b0a7a 0x183c04f857d0e82 0x1582082c73f0012) (w 0x57c2ab411b8b12 0x5c22980088247 0x49639f81050e4a 0x19cc014834d0871)) (q (w 0x1a8c24384a50946 0x14f440189e3158e 0x119423581250336 0x1d042f989511296) (w 0x24307809f0afa 0x14c1050dda 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(1,15906611296),(2,106115154387097),(3,1794195),(4,1867902),(5,1053963823135006816),(6,1153050712592744550),(7,15638241382),(8,10738679948),(9,1071984269495500896),(10,128657491853475),(11,106115154387096),(12,9076703408957552926886),(13,60480052191273),(14,7859002083324640100393),(15,106115288473640),(16,9445859000902036996222),(17,14765260947),(18,272257964813297280542673154266508491915289),(19,12953329760),(20,15302295649),(22,4686022498755334086747),(23,12885696553),(24,106115019817056),(25,15369789542),(26,8117526769114196746309),(27,9113560859510785753184),(28,55531042054169),(30,1153056759436812414),(32,31435318265738588806365201),(35,1153043562679885950),(36,4706086068967896597405394794889240),(37,12953518176),(38,534854479392446216914869461094),(39,104465752735870),(41,10805780576),(42,70125113921492577663877265),(44,120409476579487),(45,72241176953789932393980000),(46,40877614981350711733550390980802510873),(47,905324691513876576),(49,1062975417483559014),(50,16040050790),(51,64383048099006494848884772),(53,990902431893364832),(54,9445705860370549440608),(55,14832803936),(56,118761551708256),(57,1031423831812808851),(58,864790645600190596),(59,57728051781671),(60,9076870068534930620518),(63,58337423088455539783352423),(64,9076843043636752203878),(65,9076870068534930358374),(66,9445638276685834993760),(67,990910679572824196),(68,12282405017),(69,11678236816),(71,8191327260608715497568),(72,819747499681783848),(73,29017466504890150285393940),(74,3800412121440069165081),(75,12953493673),(77,1053959424283549849),(78,9261134820345860194406),(79,1867876),(80,140751716917332),(83,574461911225524617121948041319),(84,172883715516359266756832274683508545830942),(85,106115221364862),(86,589330189420595642534363709536),(87,8449581669393506705492),(88,9076870065234717753446),(89,887308644407984260),(90,99516809420840),(91,455617247462315248014429184073),(92,10403119255),(93,990909029164474515),(94,9445602264933327036576),(95,92364950020136),(96,833265448140939304),(97,12886278241),(98,106114684272737),(100,51682952781891),(101,54407307158369097782845502),(102,11678261344),(103,1153056757490581630),(105,12080840793),(106,106114214510688),(107,9445795941158921568352),(108,77379369892028441565323360),(110,106114214510689),(111,106115154485344),(112,1031440325292630162),(113,106115154387070),(115,58830852235300),(116,106114214731872),(117,106115154387040),(118,1153052359444029566),(120,9445602259981631758376),(121,17614380554937393557080548604037546009),(122,130854165962854),(123,106115154387046),(124,267426484283599788376403886084),(125,869296445055574056),(126,9445858971761757274272),(127,9445723863772936011872),(128,1071984267951915110),(129,77380034078403386311229536),(131,14832853088),(132,77379369959565393478533216),(134,1302683),(135,14698143899),(136,1269907),(137,14698111123),(138,1794203),(139,1126006021392851088),(140,8781555508725532311654),(141,38387896264766051968630826),(142,9224425985282399314074),(143,9076870065234516426854),(144,5192871323468699784114859615928438),(145,3578997139462407987212),(147,120957017735308),(148,14765260954),(149,14765260940),(150,819750800901554279),(152,7379454293601759830101),(153,869299193029853280),(154,4685909892270431838232),(155,572024230804463647),(159,262472306053458114634186244119),(161,572010482681241625),(162,1126006021661507728),(163,8560208090637752320102),(164,7859182271293690134624),(166,117111478820960),(171,9224480028478732746854),(172,999899733328912537),(173,2576158205553146791600099592568898),(174,125908377215072),(177,13422501913),(179,12953329817),(180,8560320691628049768534),(181,14832853205),(182,9445602259984450789472),(183,1108009767845666999),(186,120410818682976),(189,8449599694788474773668),(190,106113677860960),(192,900826040493473816),(193,9445732885267049750624),(196,1062975421309165769),(197,75566940379783134308384871),(198,1031449121184374938),(201,468396903651024913),(202,8781713156154645291153),(204,1153027620231053408),(206,14698422455),(208,4990047234985534171455083749498965),(211,314472436869247952884087824408),(215,8187977805),(216,15638012006),(218,7121298997546895679614),(219,4787223123837444722041542645784609),(220,17614380554936486346207003568289071129),(224,12081062020),(227,574442565386721367666364702745),(228,7859263345435784585318),(231,100616656707686),(232,100616522457190),(233,100617059360870),(234,860279899013005438),(235,128108474212454),(236,16577388646),(238,17248010336),(239,17181605972),(242,2056318),(243,172883715516359265245601222197226005659714),(245,1044961022799683789),(246,1053963823470870624),(248,1031441426146468003),(249,10738622604),(250,990910679573143714),(255,1062975420436652134),(259,468414496172720153),(261,9224403476630446973030),(264,122610244370528),(265,140750441873561),(272,7084121736988185665561),(273,135804451750101),(274,6778748969),(276,869299193029853337),(278,128654740119717),(279,1153042463838953568),(282,100067035119783),(283,69826908110910),(284,423386197419933721),(285,125907840344228),(286,609136625364764877852272533606),(287,414377899861417989),(296,11879653534),(299,1153052361860161638),(301,1062960025931423840),(305,1031434827734229094),(310,106115154255968),(312,70126147132839679772483753),(317,55531243479117),(318,125908242833554),(319,9445804926914612150369),(323,9224480051020600803506),(324,70125778116882415158607968),(325,70125888882923499357519968),(327,69827176546398),(331,16949442013730057892472240507531239445),(332,16577388670),(333,7010587004609114587238),(336,16846250110),(344,137451906982058),(348,12752076954),(351,16846119038),(353,905329638778912864),(357,16576921702),(359,17248559230),(361,12953575550),(362,140750441865369),(363,9445732885813584339040),(364,106115691372670),(368,7342668897341747421209),(371,450664581570102753222829203526),(373,16040943742),(374,7084410011900531949695),(378,16040452222),(389,128108473950310),(392,141300197212256),(395,69217681637475212269338648),(396,116009349562500),(401,122606217838688),(403,1153027620230881376),(415,116561655931021),(421,179227241021511),(423,1638599),(424,15637749862),(426,9445723874768790487136),(427,122610177523839),(429,31435871731112847029248008),(430,743151115872550929),(432,122610177269857),(433,65289410746632245154619542),(434,14832804045),(435,106114617524378),(437,14832738400),(441,9224444015624162623584),(444,1004408276932796489),(446,12953493657),(447,77379443800613471214829664),(448,118761551593568),(449,14698610901),(450,125357211844645),(451,120407396073604),(452,129203489095812),(454,16040943718),(455,117112082473056),(459,9445804932963335544934),(460,59930363371558),(461,16040452198),(464,1031441426146426982),(466,12953043046),(469,109962437927015),(472,117112149655684),(476,9261337509270549151846),(477,1108009768114151602),(479,125357748953229),(480,463904850170945558),(482,8449568162992670687328),(484,4501537032622934777875),(486,9076870066885663178854),(490,14027399264),(492,106115020169312),(493,14026940512),(496,954873082366599253),(498,1071967224515027046),(503,869294245160362080),(507,50583441154115),(523,15772139683),(527,59928282996761),(541,119311307448416),(542,119311307055200),(544,119310501748832),(546,1062975419631042662),(547,98964570120247),(548,119310434631777),(553,100067638763617),(555,8634058123377103929509),(558,1071982617677865062),(561,4685909893919766388768),(567,32040076413534074370097218),(568,121510733455456),(575,995415378645057633),(581,954863185084293204),(587,122610244640864),(596,684616968858689560),(611,8191345279406278180960),(612,9445732885817342558304),(613,9445732885816805687392),(633,125351573872676),(644,1026926279431913575),(648,8707894651364149108905),(655,1108014716520022118),(660,120960574849203),(664,486445391383535689),(674,574464024742419781414476505113),(675,1108014716520284262),(685,1058473469204021350),(692,1153052361860161737),(696,12148088995),(712,38387896309796549945917471),(715,1490998),(718,130307497607301),(720,819752450236145826),(728,12953575568),(729,463922444504809545),(733,12953460894),(742,1157531219925573796),(795,4685936913316762279977),(807,17248559200),(814,1806001730732261442),(823,1769972933713297474),(831,432370855209844752),(834,3350817),(848,130307900031154),(858,1031423831544315944),(863,68916741670855888258662581),(866,950359038520238226),(868,89070240825430),(870,106114751733918),(872,959382731456159913),(874,954852191243370580),(877,98966919331972),(878,105563989098628),(879,108312969625746),(880,423386199433338905),(881,1053962173867958469),(883,1017909734395904163),(904,31435797948646747076239365),(910,120411020501088),(922,5192871329514251331994331001659550),(935,32039854976030799500132368),(941,1053962173800874068),(943,1765480877145907216),(947,215421515808933400127878594564),(952,8560320693827207323829),(954,567488190752210960),(955,118479416344720865891827728),(967,7121298997547969486944),(968,16577446042),(970,32039854976030798694727684),(971,224307687669826),(986,8560320698775345209508),(1013,10201342041),(1025,59380540940329),(1026,38387195193896963911598121),(1034,13423018073),(1039,12349513875),(1046,128106594992228),(1051,1031449123533430937),(1079,9224480051571094864050),(1080,1062977070777671843),(1088,59380540940324),(1092,8707921674611717644457),(1093,129208187396292),(1094,15704875175),(1099,8560320698775009304709),(1105,137451906982042),(1114,382836206641291283),(1120,125909249663177),(1133,129205569773722),(1135,1482916),(1141,69826907979838),(1146,16040419490),(1151,553993337607725124),(1158,109961364119641),(1161,77379960363496781145694330),(1166,50583374045252),(1168,463924643527991334),(1171,468429892825489444),(1180,15369412771),(1189,8523710556),(1191,3984965149813551734820),(1192,67077457846357),(1194,69826236915797),(1195,130300315967573),(1216,128657491853504),(1217,128657491853492),(1219,3800421139085892444185),(1226,100617462030500),(1233,31435318265738591692202009),(1234,1053968221517553861),(1235,1053962173263708200),(1237,106115020243113),(1240,864790645533081752),(1241,12953510069),(1247,486445941138989091),(1249,12215287927),(1262,12953501750),(1265,58830852235305),(1269,572010484829167641),(1279,129203757678755),(1286,1507509),(1291,71335183677961896250147016),(1303,1031445275444158665),(1310,3247018808627530489881),(1312,3800421132487614578713),(1329,12282405033),(1349,1062977070777917636),(1351,4685936917165052977193),(1353,6913040425),(1354,12349513891),(1355,959382182505209964),(1359,129205569732783),(1360,128657491853398),(1363,15905841244),(1367,3579064689608527888401),(1368,572024230804963375),(1373,1053962173263577112),(1379,2576168112700570624422408457125954),(1383,1031429879932272786),(1387,572022030372372547),(1390,138004079018197),(1400,589330793883280211041428635680),(1409,8707917172661021925538),(1413,864791196161343640),(1418,328789163828871193),(1422,1031425481885655080),(1429,130307899932826),(1432,4523291815260892398415288331763778),(1436,125906229543045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480544 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x366327846101b1 0x184100819b0439 0x90409382b90e4a 0x3640cc83270266) (w 0x118439f80270c9e 0x2404f857d1296 0x42c45a40298052 0x18632e87950cfa)) (q (w 0x3660c889950709 0x9da082c0fb1419 0x42e0c8819b01f6 0x298c2cb80010ef5) (w 0x49606180090052 0xdf4097c4a90ddd 0xa409280091366 0x14f44f181b88273))) (q (q (w 0x11ac0a184f3020a 0x26cc2cb894b08ca 0x15f409281390216 0x42e004809f0052) (w 0x17a092c3d90051 0x17e01482ad0216 0x4e604f85310ee5 0x1de421e86d10d7d)) (q (w 0xa4156805f0272 0x4e604f857d0216 0x15f409c83851101 0x64405a4139813e) (w 0x1dcc29d832109ea 0x2d604f857d0052 0x2d43bc86d1071d 0xa40ed82ad00be)))) (q (q (q (w 0x2cc4263405f8216 0x119c236805313c6 0x15f4085894b08c2 0x14f400485f30c1e) (w 0x4e43b78729013e 0x42c1ea844100be 0x151c0aa8362816b 0x88c263809b06ae)) (q (w 0x1104029806f0702 0x26e0ba81b107aa 0x1de209ec53d0e51 0x42c09c80b50136) (w 0x743bc409b8012 0x1ca404d8773129e 0x1bc402f813d070a 0x7604f857d0216))) (q (q (w 0xa202fc10b024a 0x42c00e864f02da 0x2a4c375409b80be 0x2d604f805f0136) (w 0xa2c24089e3158d 0x894230846708da 0x1bcc00485f30c1e 0x17c04d86eb0a7a)) (q (w 0x2d40d883d5013e 0x2aea092c10b003a 0x40c0368471071a 0x4940ef843b06aa) (w 0x42c00e864f0586 0xb5a036c0b50136 0xc9c08685b106ae 0x4a41df840307d2))))) (q (q (q (q (w 0x77c013806f0256 0x2403686f7129e 0x26c375819b0a7a 0x193c04f857d00be) (w 0x1d5a00ec10b003a 0x46c3ca83c901b2 0x65c0cf846708da 0x134c440894b041e)) (q (w 0x17cc307857d0052 0x17e004809f0ede 0xa7c0ec81cf0031 0x1d5c370877a8033) (w 0x1354101856080db 0x1a5c049866f052e 0x15141a582c70c5a 0x123c23682e10822))) (q (q (w 0x1b44a580d1091a 0xd4c2f9860f0eae 0x17c2aa876f0866 0x27c2be82210e52) (w 0x42c3bd83df0012 0x1ca40148019003a 0x74004809f0442 0x15c4284401980be)) (q (w 0xa42be806f03ea 0x42c00c87790876 0x6144d8405f813e 0x17840e486e30a3e) (w 0x1c40fa871d080a 0xa400e80e500de 0x42c00c87790876 0x1dca00cc05f0362)))) (q (q (q (w 0x6400e809f0072 0x2ac40c9876680bf 0x135c2258729081e 0xf741f586c5064a) (w 0x13d4277892708de 0x9d40c880e700ce 0x183c085877b04be 0x252c3b780290ef2)) (q (w 0x15f400485f30a76 0x58c02f8773013e 0x3fa00cc01d0032 0x17e013864f058a) (w 0x14f440189e30151 0x1b8447587330592 0x119c26584810192 0x10cc4a5827b08c2))) (q (q (w 0xf640a685970142 0x15f401480df004e 0x193c00e860f013e 0x17cc08583d50032) (w 0xe439640678012 0x22d409d80608073 0x13cc4f180f9158e 0x66c29e89bf0e22)) (q (w 0x4c4233846d0072 0x37c2cb85f30c1e 0xf6404f857d1296 0x2408580290032) (w 0x7600e806702c6 0x249c2c3802d08dd 0x614296811f01ce 0x13cc4408319047a)))))) (q (q (q (q (q (w 0x178413a81910056 0x100c29480bb0bd6 0x4a4095834f077e 0x252c230801d03be) (w 0xa406f802707b2 0x193c307809f0afa 0x242f9810b0032 0x10cc0e3400980ce)) (q (w 0x7608287248033 0x2c2014c0db0291 0xae0ec81d30736 0x22016c64f03bd) (w 0x25c3a6403989d6 0x8ba033c001003a 0x19c036c64f00de 0xd3a033c9dd074a))) (q (q (w 0x51c03c8253072e 0x7ac1658065059e 0x1c60048033001e 0x1b2049c64f045d) (w 0x1b639e8071088e 0x75c2b98169152d 0x26e004833503fe 0x81c55081b30ab5)) (q (w 0x11243d583830a82 0x394019800f03d6 0x1c4000809b0012 0xb142a2409b8b2e) (w 0x3c1a787ab064e 0x269204fc0090c9e 0x9d420186df0226 0x156c04085e30bc2)))) (q (q (q (w 0x27c2a082070366 0x4a449c8033001e 0xf14037834f004e 0x26c2cb80710012) (w 0x1d2033c06700da 0xcc18588970352 0x2c2a036c7290012 0x1cfc072806d03b6)) (q (w 0x19403c406780ce 0xafc150898280db 0xd3c007854680eb 0x28bc2f0833b1306) (w 0x1bc1c783810e3a 0x1cf42238009087a 0x1b61a7806c8137 0x1bb439f809b00e1))) (q (q (w 0x44418b409b80ce 0x24e4094800911be 0x4bc004806f004e 0x9dc0d686c8813f) (w 0x24155881f1272 0x19c04f89dd0002 0x10f405740018136 0x19c1f6809f0002)) (q (w 0x603880090136 0x1cc28180b304e5 0xc2c44b82ad0352 0x30c038c0090066) (w 0xe342d0801280e7 0x694043800b0ab6 0xcc00787b5035a 0x5d41e2843d00e2))))) (q (q (q (q (w 0x437880730012 0x115a000c09b00ce 0xcd41d0888b02de 0x3c01981eb03b2) (w 0x5bc4c1400b8012 0x150410381b30ab6 0x1c940ec800b0e8a 0x3c01981eb0dda)) (q (w 0xf32005c0f70012 0xcc1a7828f0b0e 0x243a684870c1e 0x4c0eb80488027) (w 0x39407b81d904f2 0x16c07a40138012 0x24019800f03d6 0x5f4014804d0db6))) (q (q (w 0x4e1528013087a 0x3c0f5807502ad 0x4c16c80090066 0x1cfc00081d90016) (w 0x4e58e80088017 0x22014c5530011 0xccc0044049866a 0x16e0d48008809b)) (q (w 0x22033c5510011 0x138c004407189c2 0x21e283800880e7 0x2204dc5050011) (w 0x13fc004409f8a02 0x2be19e80088153 0x22058c4f70011 0xce400440b38b06)))) (q (q (q (w 0x2ee2a78008816b 0x22064c1a50011 0x6ac00440d9835a 0x39e0d1800881b7) (w 0x2207ac5030011 0xe441640f98b02 0x3fe43780088073 0x22081c8c10011)) (q (w 0x2224004410b9516 0x46e56780088227 0x2208fc8710011 0x285c00441258d6a) (w 0x4e613880088263 0x2209dc5690011 0x384004413d831a 0x52656e800881c3))) (q (q (w 0x220a5c59d0011 0x1114004400f801e 0xce0198008829b 0x22031c0630011) (w 0x624004414f8a22 0x55659c800882a7 0x220afc88b0011 0x5ec00441658ee2)) (q (w 0x36006800882d3 0x220b6c7b50011 0x7c4004417188ba 0x5d613e800882e7) (w 0x220bbc2630011 0x35c004417984ae 0x5ee41b800881af 0x220bfc9390011))))))) (q (q (q (q (q (q (w 0x7ac004415d82ba 0x62611d8008830b 0x2a004c20b0011 0x3d20c6c0011366) (w 0x302057c0af01b2 0x4c13740c1853e 0x4e017825d0182 0xec4004806f0291)) (q (w 0x4c019800f015e 0x3240b7816c8013 0x2400781d90066 0x6000800b031a) (w 0x268a004c1b70955 0x1e140b1800b8a82 0x5c2009c30d061e 0x5e41dc402f80ca))) (q (q (w 0xb3c032800f02ae 0x1d2a057c1d905b2 0x40c4c140c192aa 0x9640df82848293) (w 0x19bc3a780610ebe 0x1214004846280c3 0x584578400980c2 0x16c411b808d0b0e)) (q (w 0x394114824f058a 0x17cc307859102ce 0x25440d387970d0a 0x10ac30780e50be6) (w 0x16c031408d88d2 0xfc01d806080c7 0x56c0dc807703c2 0x8542bc841f0eca)))) (q (q (q (w 0x4bc4f581af042e 0x17cc307859115ae 0x252c2b980630122 0x4245842b08d2) (w 0x9da01dc45306fa 0x18c061403f824a 0x1de430789510ae6 0xec030c73f0002)) (q (w 0x22c08781268077 0xec1d2406380d2 0x4ec129814680ef 0x6c403282cf0232) (w 0x11a447f89508117 0x27c18e85730856 0x1dc39f409181ea 0x1de40198090821f))) (q (q (w 0x1dc1a8805b0002 0x5fc0ea4077821e 0x20a027c235009e 0xb2c0198065001e) (w 0x1dc087803b009e 0x13e18e80a88077 0x12c099864f0241 0x270c01383510c1e)) (q (w 0x1cfc045873f0076 0xb1400c874c80ef 0x43a583510266 0xec013873d0dda) (w 0x6639f803b01d2 0x1b6165803300d9 0x661a880770032 0x6401d82b30095))))) (q (q (q (q (w 0x341b5898280ef 0x193c03583d50512 0x1cfc01d80770362 0x1e401b810080ef) (w 0x27a01bc00f0066 0x6643c885a9047a 0x161c11b82c5064e 0x3c327834f006e)) (q (w 0x644e1803b0066 0x1cfa00cc73f00ee 0x2b200cc019074a 0x1b41ea813b001a) (w 0xcc032800f03ba 0x19602d88de806f 0xb43bc406d8032 0x8b415c402d8002))) (q (q (w 0x48400683270332 0x36025864f07aa 0xcfc1b58111024d 0xcc05481310dbe) (w 0xd5c14540778002 0x1a40528115021a 0xc059812b0252 0x183c2f9800d00ee)) (q (w 0x237c06c80c9004e 0x237c00c4077801e 0xad440f86dc80f3 0xc027891c8117) (w 0x1b743bd802308c2 0x2960078033009f 0x32406c808b00a6 0xec016807700f2)))) (q (q (q (w 0xec01b806d0032 0x84408384c88033 0xee000874a805b 0x183c036c1a10e99) (w 0xec0d881d90066 0x107c3a240778032 0x183c4a886ed0e4a 0x1dc00c80f70076)) (q (w 0x340a6403b8e7e 0x362f9860f0362 0x3435080b31305 0x640ce82cd04ca) (w 0x89c33f400d8076 0xd142c380410c62 0x6cc01980810106 0x31c077800f026e))) (q (q (w 0x11410381b30536 0x1c943a2860f0a82 0x9942f981d90dda 0x3dc3a583e1059a) (w 0x4dc33f40778002 0x17cc58a805d0132 0x64006807680bb 0x2bc006c73f0076)) (q (w 0xbc061403b8032 0xdc01d800d0032 0x3c036400d801a 0x43a581d90066) (w 0x6413680190c1e 0x6d404e402f801a 0xb6415281d902ae 0x640068167005e)))))) (q (q (q (q (q (w 0x26cc030400d8e7e 0x60a017c019001a 0xc2d280630776 0xf9408f89ff002a) (w 0x33405280c903a2 0xcc1ea802b0206 0x43bc825d03b2 0x560bb81b11366)) (q (w 0x89c07a819100b9 0x2c11b831d058a 0x20404183450b0e 0xcc00782070366) (w 0x183c2f9825d03b2 0x1ca400a87730a82 0x1bc4219802f14c6 0x6400089b30ef2))) (q (q (w 0x640068089001a 0x298c4d980c28003 0x401b8019001a 0x3616680fc8003) (w 0x5a420180db0761 0x372007c1730092 0x252c071401588a6 0x5ac4c181130ae6)) (q (w 0x3e007846106ca 0x5200cc10b0805 0x1c4143400f801e 0x1dd200ac5e50bda) (w 0x2abc1e084890456 0x6f400d80d10472 0x1cf437687250e9a 0x3c229802b8002)))) (q (q (q (w 0x52c0a9400f8fd6 0x17ac1f483b1005f 0x252c2bf81e68067 0x42fa860f090e) (w 0x9a40178388806f 0xdc14c807501fe 0x5ac4c180710ab2 0xcc201846106ca)) (q (w 0x1241a987410e9a 0x2e40c5402f8fd6 0xce0f280011146 0xb340ce84170291) (w 0x3e007802f00e6 0x9040a98aa70189 0x14dc2cb81bd03c6 0x177c00a402f8002))) (q (q (w 0x11841b2816b005e 0x64406c83b10806 0x12412f801d04ea 0x564d9809702fe) (w 0x3a00ec3eb02e9 0x1794081400f802a 0xbe007874a802b 0x45408e85cd0579)) (q (w 0xde12f838b0c42 0x36417e80230da9 0x97c0508275141a 0x105c0c4875a8077) (w 0x2840648a9505e6 0xbf40f986d480c3 0x283423f83af01b2 0xdc12f803b04ea))))) (q (q (q (q (w 0x28401b80610142 0xb02007c00f005e 0x5141268055111a 0xa403986e704d6) (w 0xbe08a86210716 0x7e4096888d06cd 0x1641c386cd00a2 0x1c1c58029005e)) (q (w 0xe1a017c001022a 0x1c01780e701b6 0x260c0388090805f 0xde01781890052) (w 0xb0401dc8f50329 0x187c54f8b2b028a 0x18344ab814e80a3 0x1444c1811d0bca))) (q (q (w 0xa436d81c10222 0xdc06d80e7005e 0x1bb404a8724806f 0x146000873d0e82) (w 0x21a01bc00f006e 0x1a8408886db016a 0x6244c188db082e 0x1560ce82cd04ca)) (q (w 0x1a84158803b0289 0x99420b861f153e 0x61c581403b859a 0x2cc1e880150562) (w 0xe402a803b08ae 0xde01b8017033a 0x16c4d585ed0121 0x25409240298052)))) (q (q (q (w 0x25407d40558002 0x165c13a8055103e 0x4234842b07ee 0x8544a5405584be) (w 0x6440f18241018a 0x97c29b846904ea 0x1bbc37581bd0002 0x26cc000802900aa)) (q (w 0x15617c80fc8053 0x31416782d303ca 0x3c014803680b3 0x8a412780a6801f) (w 0x405d82af00ae 0x57c1c189828053 0x12421f817b030a 0x16ea01bc0bb0e96))) (q (q (w 0x6741b082ff02b2 0xa940558167059a 0x59c01487248093 0x14dc1cc894a8053) (w 0x3b402c40578002 0x15c02dc0ab059e 0x27740de801b0b0e 0xa600084690052)) (q (w 0x1403f82cf0179 0x4d400082d9054a 0x59c07280290e9a 0xa600780370856) (w 0x9ac04f86df0151 0x16a412981170bda 0x3140f2805905ea 0xdf4014403780b6)))))))) (q (q (q (q (q (q (w 0xbc4c1400f801e 0x1c9412d80f90166 0x3c39280eb001e 0x3400a89828053) (w 0x1440ce82650076 0xe40ae864f0e96 0x3c01481db004e 0xa602683b2801b)) (q (w 0x188430f8015134d 0xc4307812101fa 0x17d4013825f0096 0x405d864f07b2) (w 0x49c0a58068805f 0x94c2658151092e 0x16f42e280030b76 0x165c00d85870276))) (q (q (w 0x9c1ea864f0176 0x3406f802f0002 0xc489400d801e 0xf5432780bb011e) (w 0xbe307844100d6 0xf5405d80850e69 0xb4188844100d6 0x1104013802f0622)) (q (w 0x100a006c00f001a 0x6f4103400f803a 0x1c9439e87450dda 0xb6000800d0756) (w 0x162298005002d 0xa3a017c41f1295 0x2c1af85130946 0x118401a8001008a)))) (q (q (q (w 0xeac3078207005e 0x1d1437680d30e4a 0x1240028001001a 0x22002c74b08a6) (w 0x8542bc821b0246 0xb4033824f035e 0x11a40a1823f0ae6 0x1d1437680c10c1e)) (q (w 0xfb400687410e7a 0x42fd80050856 0x107c00b87248013 0x1d1437684691296) (w 0x260048005001a 0x15a00bc0670119 0x277400b8725037a 0x11a44a585730092))) (q (q (w 0x2400280010e82 0x1406e802a800b 0x33a004c00d121a 0x794062826500aa) (w 0x24167829905b2 0x16bc01b4009800a 0xb3c02d80c50426 0x92002c009000a)) (q (w 0x261c51e82e70c5a 0x1d14376873d068e 0x400688150bea 0x1d34392800501d6) (w 0x1e3c16280ca8013 0x1c9400f824f0c1e 0x143a680090002 0x4e00986f28013))))) (q (q (q (q (w 0x1401784610125 0x3400487450dda 0x20142eb8920802f 0x1d1439e81bd0e9a) (w 0x193c16a8001001a 0x91402181e8803f 0x9600081bd0ebe 0x5c0048005003d)) (q (w 0x5e00280d50013 0xb64019401f805a 0x2400b801f0532 0xc8c2f1803c802f) (w 0x7940cc85bb01fa 0x24169817d0622 0x25c002c005002e 0x15c23280f28013))) (q (q (w 0xeac00d85890286 0x2439681bd0f0a 0x340c08001001a 0x5e006875d000a) (w 0x7e002881f007d 0x7a015c1050009 0xd7446f401f8556 0x1194235866f0eee)) (q (w 0x4c02b858b0b12 0x14e4307800d0036 0x142cb81bd002e 0x141be80010056) (w 0x34004872c802f 0xd1c02f8a3c8013 0xf6405f806f0e66 0xae0008009000a)))) (q (q (q (w 0xac39889870e65 0x144ee83d90dd6 0x7c0008009002e 0x1b7c2014009800a) (w 0x8c0bf801d04ea 0x1bda00ec25f00de 0x4fa00fc001012a 0x941e08a8f0c6e)) (q (w 0x119c0d7866f003e 0x1432780570142 0x3400985370c1e 0x400d8589037a) (w 0x140138597003a 0x12006c009002e 0x240ed800d07de 0x3c40024009802e))) (q (q (w 0x1dd2006c009059e 0x104c02081c30282 0x4e0688a41147a 0x3400bc0310009) (w 0x9fc15e400d8012 0xb3c12f82d303ca 0x6c2c38009000a 0x2400b8001001a)) (q (w 0x1600289b313ba 0x19406140098e7e 0x22006c0050012 0xc74007401780ca) (w 0xbc230877b06b6 0x14d400b8729008a 0x340ae80090ee6 0x3e00280010de2)))))) (q (q (q (q (q (w 0x40c00a813d0581 0x824066804e802b 0x2604038861f0582 0x9740038111002a) (w 0x46c06c80050176 0x1d5c12e89b102fe 0x1ca4378800d012a 0x3c3b78779002e)) (q (w 0x1e00280010012 0x33416f879100b9 0x64412e81110046 0x1d5c12e89b10236) (w 0xbc230876f012a 0x1dcc10381bb0866 0x183c0048537000e 0x1ca400687790de2))) (q (q (w 0x4002800f002e 0x14d42fa8012800f 0x422007c001068e 0x171c1248251019a) (w 0x6418e8359078e 0x1dec1a3853503ba 0x4037815d0ee6 0x2c42014013800a)) (q (w 0xafc1f481390be2 0x4c05980f91302 0x1bc40ae816300ce 0x1403780070532) (w 0x1c15b80b68027 0x5600080050a6a 0x120404d85a30041 0xfac0b285b301c2)))) (q (q (q (w 0x10142f583dd0bce 0x2c18e80150806 0xd1c03780130e52 0x1dec00787570532) (w 0x7740ae81630ee6 0x400386f1001a 0x8440c1400b800a 0x26041b58028801f)) (q (w 0xbd412a80a3001e 0x77406b85bd05d6 0x3e00283d50176 0xdcc26582f50199) (w 0x3e44c082bf0422 0xf5400780030166 0x3e002800703ba 0x4e17582a106e5))) (q (q (w 0x56002810703d9 0x11c066801306fe 0x1d5c007877306f2 0x1dbc00b8729012a) (w 0x77400587790de2 0x40028007001a 0x2e0028728800f 0x2006c0050235)) (q (w 0x1406140018036 0x4e0298006801f 0x1a002c00505d9 0x140ee40078112) (w 0xf6c05182bd0b86 0x1a430f807d00f6 0xc00a836b0b0e 0x44401180010022))))) (w 0x554003800d0b2e 0x3c009800904be 0x170016 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h30 h56 h58 h60 h62 h64 h74 h93 h94 h107 h120 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u62 (R u30 (R u22 Z1515 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1518 22) 30) 62)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480544 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,(R (R Z2167 u74 74) u122 122),(R u57 Z3013 57)⟩,⟨(R u71 Z327 71),Z1358,Z2382,Z3471⟩,⟨(R Z596 u74 74),(R Z1654 u94 94),(R Z2589 u122 122),Z3954⟩,⟨Z806,(R u101 Z1892 101),(R u120 Z2780 120),(R Z4074 u32 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1137 7),(R u60 Z2229 60),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z362 71),Z1423,Z2435,Z3663⟩,⟨Z680,Z1726,Z2641,(R Z3975 u14 14)⟩,⟨Z892,(R u101 Z1933 101),Z2858,Z4094⟩⟩,⟨⟨Z159,Z1182,Z2267,Z3259⟩,⟨Z455,(R (R u93 Z1498 93) u94 94),Z2477,Z3854⟩,⟨(R u7 Z725 7),Z1761,(R u60 Z2667 60),(R Z4020 u26 26)⟩,⟨Z932,(R u101 (R u71 Z1997 71) 101),(R u120 Z2908 120),Z4121⟩⟩,⟨⟨Z247,(R u121 Z1270 121),Z2329,Z3328⟩,⟨(R Z541 u107 107),(R u93 Z1591 93),(R u121 Z2519 121),Z3926⟩,⟨(R (R Z779 u14 14) u32 32),Z1845,(R Z2722 u181 181),Z4040⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z2070 57),(R u121 Z2937 121),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u93 Z1064 93),Z2185,(R u121 Z3038 121)⟩,⟨(R u71 Z332 71),(R (R Z1365 u28 28) u155 155),Z2389,Z3506⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z1658 u94 94),Z2594,(R (R Z3962 u14 14) u26 26)⟩,⟨(R u65 Z847 65),(R u101 Z1899 101),Z2817,Z4082⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1148 7),(R u60 Z2233 60),Z3211⟩,⟨(R u71 Z367 71),Z1431,Z2450,Z3689⟩,⟨(R (R Z701 u74 74) u94 94),Z1732,Z2645,(R Z3984 u32 32)⟩,⟨Z905,(R u101 Z1937 101),(R u120 Z2889 120),Z4105⟩⟩,⟨⟨(R Z163 u3 3),(R u120 Z1215 120),(R (R Z2274 u107 107) u124 124),Z3263⟩,⟨Z496,Z1572,Z2484,(R Z3898 u14 14)⟩,⟨(R u71 Z739 71),(R Z1787 u3 3),(R u120 Z2679 120),(R Z4024 u26 26)⟩,⟨Z947,Z2022,(R u57 Z2919 57),Z4131⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u121 Z1277 121),(R u62 Z2341 62),Z3384⟩,⟨Z551,Z1597,(R u121 Z2532 121),(R Z3939 u14 14)⟩,⟨Z790,Z1858,(R u101 Z2736 101),Z4044⟩,⟨(R (R Z995 u28 28) u148 148),(R u121 Z2096 121),(R u121 Z2941 121),(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 (R u22 Z1087 22) 30),(R Z2194 u171 171),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u7 Z338 7),Z1388,Z2404,Z3613⟩,⟨(R u93 Z631 93),(R u37 (R u1 Z1677 1) 37),Z2610,(R Z3967 u14 14)⟩,⟨Z864,(R u37 Z1906 37),(R u120 Z2833 120),Z4086⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1163 71),Z2238,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R Z1442 u124 124),(R (R Z2461 u64 64) u176 176),Z3754⟩,⟨Z705,Z1749,Z2650,Z3990⟩,⟨(R Z913 u86 86),(R u101 Z1941 101),(R u120 Z2893 120),Z4109⟩⟩,⟨⟨Z183,(R u120 Z1227 120),(R u101 Z2310 101),(R u120 Z3310 120)⟩,⟨Z503,(R u93 Z1582 93),Z2488,(R Z3910 u32 32)⟩,⟨(R u71 Z746 71),(R Z1817 u107 107),(R u120 Z2686 120),(R Z4028 u26 26)⟩,⟨Z958,(R u120 Z2049 120),(R u57 Z2924 57),Z4135⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2356,Z3390⟩,⟨(R (R Z572 u28 28) u140 140),Z1638,(R (R Z2565 u58 58) u178 178),(R Z3945 u32 32)⟩,⟨Z797,Z1868,Z2748,(R Z4066 u32 32)⟩,⟨Z1008,(R (R Z2138 u58 58) u170 170),(R (R u121 Z2945 121) u122 122),Z1008⟩⟩⟩,⟨⟨⟨Z35,(R u22 Z1095 22),Z2225,(R u121 Z3142 121)⟩,⟨(R u7 Z342 7),Z1392,Z2418,Z3645⟩,⟨Z638,(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),(R Z3971 u14 14)⟩,⟨(R u22 Z876 22),(R u37 Z1911 37),(R u120 Z2839 120),Z4090⟩⟩,⟨⟨Z141,(R u71 Z1171 71),(R u60 Z2243 60),Z3251⟩,⟨(R u65 Z424 65),(R (R u93 Z1494 93) u94 94),Z2468,Z3821⟩,⟨(R u7 Z716 7),Z1754,Z2657,Z3994⟩,⟨Z922,(R u37 (R u7 Z1971 7) 37),(R u120 Z2898 120),(R Z4116 u107 107)⟩⟩,⟨⟨Z188,(R u57 Z1250 57),(R u101 Z2317 101),Z3322⟩,⟨(R Z519 u3 3),Z1586,(R u57 Z2499 57),Z3919⟩,⟨Z754,(R Z1839 u164 164),Z2700,Z4036⟩,⟨Z969,(R u120 Z2056 120),(R u57 Z2928 57),(R Z4142 u107 107)⟩⟩,⟨⟨(R u71 Z319 71),Z1341,Z2368,Z3427⟩,⟨Z591,Z1649,Z2580,Z3950⟩,⟨Z801,(R u37 Z1880 37),(R u62 (R u22 Z2762 22) 62),(R Z4070 u32 32)⟩,⟨Z1019,Z2145,(R u60 (R u57 Z3003 57) 60),Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u22 Z1030 22),(R (R Z2168 u74 74) u122 122),(R u57 Z3014 57)⟩,⟨(R u71 Z328 71),(R (R Z1362 u28 28) u155 155),Z2383,Z3472⟩,⟨Z597,(R Z1655 u94 94),(R Z2591 u122 122),Z3955⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),(R u120 Z2791 120),(R Z4078 u32 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1139 7),Z2230,(R u62 Z3166 62)⟩,⟨(R u71 Z363 71),Z1425,Z2437,Z3665⟩,⟨Z682,Z1727,Z2642,(R Z3979 u14 14)⟩,⟨Z894,(R u101 Z1934 101),(R u120 Z2886 120),Z4101⟩⟩,⟨⟨Z160,(R u22 Z1183 22),(R (R Z2270 u107 107) u124 124),Z3260⟩,⟨(R (R Z461 u14 14) u26 26),(R u93 Z1499 93),Z2479,Z3866⟩,⟨(R Z728 u143 143),Z1763,(R u120 Z2674 120),(R Z4021 u26 26)⟩,⟨Z935,(R u101 (R u71 Z1999 71) 101),(R u120 Z2909 120),Z4122⟩⟩,⟨⟨Z284,(R u121 Z1271 121),Z2330,Z3351⟩,⟨(R Z545 u107 107),(R u93 Z1592 93),(R u121 Z2523 121),Z3928⟩,⟨(R (R Z782 u14 14) u32 32),Z1848,(R u101 Z2729 101),Z4041⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2074 57),(R u121 Z2938 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u93 Z1067 93),Z2188,(R u121 Z3040 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R Z1366 u28 28) u155 155),Z2392,Z3608⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1659,Z2600,(R Z3963 u14 14)⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),Z2824,Z4083⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1149 7),(R u60 Z2235 60),Z3226⟩,⟨(R u71 Z368 71),Z1432,(R (R Z2456 u64 64) u176 176),Z3696⟩,⟨(R Z702 u94 94),Z1734,Z2646,Z3986⟩,⟨Z906,(R u101 Z1938 101),(R u120 Z2890 120),(R Z4106 u107 107)⟩⟩,⟨⟨(R Z164 u3 3),(R u120 Z1217 120),(R u37 Z2278 37),(R u120 Z3298 120)⟩,⟨Z497,(R (R Z1577 u29 29) u32 32),Z2485,Z3900⟩,⟨(R u71 Z740 71),(R Z1788 u3 3),(R u120 Z2680 120),(R Z4025 u26 26)⟩,⟨Z948,Z2026,(R u57 Z2920 57),(R Z4132 u107 107)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R u121 (R u93 Z1279 93) 121),(R u62 Z2343 62),Z3385⟩,⟨(R (R Z569 u28 28) u140 140),Z1598,Z2541,Z3940⟩,⟨Z791,Z1861,(R u101 Z2742 101),Z4045⟩,⟨(R (R Z996 u28 28) u148 148),(R u121 Z2100 121),(R u121 Z2942 121),(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 (R u22 Z1090 22) 30),(R Z2195 u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u7 Z339 7),Z1389,Z2408,Z3632⟩,⟨Z632,(R u37 (R u1 Z1678 1) 37),Z2613,(R Z3968 u14 14)⟩,⟨(R u22 Z865 22),(R u37 Z1907 37),(R u120 Z2834 120),(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),(R u60 Z2239 60),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z395 1),(R Z1444 u124 124),Z2462,Z3756⟩,⟨(R u7 Z710 7),Z1750,Z2651,(R Z3991 u107 107)⟩,⟨Z917,Z1957,(R u120 Z2894 120),Z4113⟩⟩,⟨⟨Z184,(R u120 Z1228 120),(R u101 Z2311 101),Z3318⟩,⟨Z509,(R u93 Z1583 93),(R u57 Z2490 57),Z3913⟩,⟨(R u71 Z748 71),Z1818,Z2689,(R Z4029 u26 26)⟩,⟨Z961,(R u120 Z2051 120),(R u57 Z2925 57),Z4139⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1338 u74 74) u122 122),Z2359,Z3413⟩,⟨Z577,Z1639,(R (R Z2566 u58 58) u178 178),Z3946⟩,⟨Z798,Z1870,Z2753,(R Z4067 u32 32)⟩,⟨Z1009,(R (R Z2140 u58 58) u170 170),(R u60 (R u57 Z3000 57) 60),Z1009⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u30 (R u22 Z1096 22) 30),(R u60 Z2226 60),(R u121 Z3143 121)⟩,⟨(R u7 Z343 7),Z1393,(R Z2429 u107 107),Z3649⟩,⟨(R u93 Z641 93),(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),(R (R Z3972 u14 14) u107 107)⟩,⟨(R u22 Z877 22),(R u37 Z1913 37),(R u120 Z2841 120),Z4091⟩⟩,⟨⟨Z155,(R u71 Z1172 71),Z2260,Z3256⟩,⟨(R u65 Z431 65),(R (R u93 Z1495 93) u94 94),Z2470,Z3823⟩,⟨(R u7 Z720 7),Z1755,(R u60 Z2661 60),Z3998⟩,⟨Z924,(R u37 (R u7 Z1973 7) 37),(R u120 Z2904 120),(R Z4117 u107 107)⟩⟩,⟨⟨Z189,(R u57 Z1251 57),(R u101 Z2320 101),Z3323⟩,⟨Z522,Z1588,(R u57 Z2503 57),Z3920⟩,⟨Z758,(R Z1842 u164 164),(R u37 Z2703 37),Z4037⟩,⟨Z970,(R u120 Z2057 120),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4146 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),Z1352,Z2370,Z3430⟩,⟨(R Z593 u74 74),Z1650,Z2583,Z3951⟩,⟨Z802,(R u37 (R Z1888 u5 5) 37),(R u62 Z2770 62),(R (R Z4071 u32 32) u107 107)⟩,⟨Z1020,Z2148,(R u57 Z3010 57),Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1060 93),(R (R Z2169 u74 74) u122 122),(R u57 Z3015 57)⟩,⟨(R u71 Z330 71),(R (R Z1363 u28 28) u155 155),Z2385,Z3475⟩,⟨(R Z598 u74 74),(R Z1656 u94 94),(R Z2592 u122 122),Z3959⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R (R Z2804 u86 86) u126 126),Z4079⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1145 7),(R u60 Z2231 60),(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u71 Z364 71),Z1426,Z2439,Z3666⟩,⟨(R (R Z699 u74 74) u94 94),Z1728,Z2643,(R Z3981 u26 26)⟩,⟨Z899,(R u101 Z1935 101),(R u120 Z2887 120),Z4102⟩⟩,⟨⟨Z161,(R u22 Z1194 22),(R (R Z2272 u107 107) u124 124),Z3261⟩,⟨(R (R Z465 u14 14) u26 26),Z1553,Z2482,Z3868⟩,⟨(R u71 Z733 71),Z1765,Z2676,(R Z4022 u26 26)⟩,⟨(R Z940 u3 3),(R u101 (R u71 Z2000 71) 101),(R u120 Z2910 120),Z4123⟩⟩,⟨⟨Z288,(R u121 (R u93 Z1274 93) 121),(R u62 Z2332 62),Z3352⟩,⟨Z546,(R u93 Z1594 93),(R u121 Z2525 121),Z3930⟩,⟨Z787,Z1852,(R u101 Z2732 101),(R Z4042 u107 107)⟩,⟨(R Z993 u148 148),(R u57 Z2076 57),(R u121 Z2939 121),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1072 u69 69) u86 86),(R Z2191 u171 171),Z3105⟩,⟨Z334,Z1373,Z2394,Z3609⟩,⟨(R u93 Z628 93),(R u37 (R u1 Z1666 1) 37),Z2604,(R (R Z3965 u14 14) u32 32)⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56),Z4084⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1158 71),Z2236,Z3231⟩,⟨Z386,Z1434,(R (R Z2458 u64 64) u176 176),Z3746⟩,⟨(R (R Z703 u74 74) u94 94),Z1735,Z2647,Z3987⟩,⟨Z910,(R u101 Z1939 101),(R u120 Z2891 120),Z4107⟩⟩,⟨⟨Z178,Z1225,(R Z2299 u173 173),(R u120 Z3299 120)⟩,⟨Z499,(R u93 Z1580 93),Z2486,(R Z3904 u26 26)⟩,⟨(R u71 Z742 71),(R Z1791 u3 3),Z2683,(R (R Z4026 u26 26) u107 107)⟩,⟨Z950,Z2029,(R u57 Z2922 57),Z4133⟩⟩,⟨⟨(R u7 Z304 7),(R u121 (R u93 Z1280 93) 121),(R u62 Z2346 62),Z3386⟩,⟨(R (R Z570 u28 28) u140 140),Z1604,(R (R Z2562 u58 58) u178 178),(R Z3942 u26 26)⟩,⟨Z794,Z1865,(R u101 Z2745 101),Z4049⟩,⟨Z997,Z2117,(R u121 Z2943 121),Z997⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 (R u22 Z1091 22) 30),Z2223,(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),Z1390,Z2411,Z3635⟩,⟨(R u93 Z635 93),(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),(R Z3969 u14 14)⟩,⟨Z868,(R u37 Z1908 37),(R u120 Z2836 120),(R Z4088 u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),(R u60 Z2240 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R Z1445 u124 124),Z2463,Z3767⟩,⟨(R u7 Z713 7),Z1752,(R u60 Z2655 60),Z3992⟩,⟨Z919,Z1958,(R u120 Z2895 120),Z4114⟩⟩,⟨⟨Z186,(R Z1229 u86 86),(R u101 Z2313 101),Z3319⟩,⟨Z512,Z1584,(R u57 Z2493 57),Z3914⟩,⟨(R u71 Z749 71),Z1819,(R u120 Z2692 120),(R Z4033 u26 26)⟩,⟨Z964,(R u120 Z2054 120),(R u57 Z2926 57),(R Z4140 u107 107)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2362,Z3417⟩,⟨Z579,Z1641,(R (R Z2567 u58 58) u178 178),Z3947⟩,⟨Z799,(R u37 Z1873 37),(R u62 Z2758 62),(R Z4068 u32 32)⟩,⟨Z1017,(R (R Z2141 u58 58) u170 170),(R u60 (R u57 Z3001 57) 60),Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u22 Z1099 22) u150 150),Z2227,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z344 7),Z1421,(R Z2430 u107 107),Z3651⟩,⟨(R u93 Z644 93),Z1712,Z2629,(R Z3973 u14 14)⟩,⟨Z880,(R Z1931 u166 166),Z2843,Z4092⟩⟩,⟨⟨Z157,(R u71 Z1174 71),Z2262,Z3257⟩,⟨(R Z436 u74 74),(R (R u93 Z1496 93) u94 94),Z2472,Z3824⟩,⟨(R u7 Z722 7),Z1758,(R u60 Z2662 60),(R Z4017 u26 26)⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),(R u120 Z2906 120),Z4118⟩⟩,⟨⟨Z190,(R u121 Z1265 121),(R u101 Z2322 101),Z3324⟩,⟨Z525,Z1589,Z2511,Z3922⟩,⟨Z765,(R Z1843 u164 164),(R u37 Z2712 37),Z4038⟩,⟨Z976,Z2064,(R u121 Z2935 121),Z4147⟩⟩,⟨⟨(R u71 Z321 71),Z1353,Z2373,Z3446⟩,⟨(R Z594 u74 74),Z1651,Z2586,(R Z3952 u107 107)⟩,⟨Z803,(R u101 Z1889 101),(R u62 (R u22 Z2771 22) 62),(R Z4072 u32 32)⟩,⟨Z1021,(R Z2164 u122 122),(R u57 Z3011 57),Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1062,Z2181,(R u121 Z3036 121)⟩,⟨(R u71 Z331 71),(R (R Z1364 u28 28) u155 155),Z2388,Z3505⟩,⟨Z599,Z1657,(R Z2593 u122 122),(R Z3960 u14 14)⟩,⟨(R u65 Z843 65),(R u101 Z1898 101),Z2806,Z4080⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1146 7),Z2232,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u71 Z366 71),Z1428,Z2444,Z3670⟩,⟨(R Z700 u74 74),Z1729,Z2644,Z3982⟩,⟨Z904,(R u101 Z1936 101),(R u120 Z2888 120),Z4104⟩⟩,⟨⟨(R Z162 u3 3),Z1213,(R (R Z2273 u107 107) u124 124),Z3262⟩,⟨Z493,Z1571,Z2483,Z3896⟩,⟨(R u71 Z736 71),Z1773,Z2677,(R Z4023 u26 26)⟩,⟨Z944,Z2011,(R u120 Z2911 120),Z4130⟩⟩,⟨⟨Z291,(R u121 Z1276 121),(R u62 Z2335 62),Z3382⟩,⟨Z547,(R u93 Z1595 93),(R u121 Z2529 121),Z3938⟩,⟨Z788,Z1856,(R u101 Z2734 101),Z4043⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2080 57),(R u121 Z2940 121),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u30 (R u22 Z1081 22) 30),(R Z2193 u171 171),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u7 Z336 7),Z1384,Z2401,Z3610⟩,⟨Z629,(R u37 (R u1 Z1672 1) 37),Z2606,(R Z3966 u14 14)⟩,⟨Z859,Z1905,(R Z2830 u56 56),Z4085⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1161 71),(R u60 Z2237 60),(R (R Z3232 u64 64) u191 191)⟩,⟨Z387,Z1437,(R (R Z2460 u64 64) u176 176),Z3752⟩,⟨(R (R Z704 u74 74) u94 94),Z1737,(R u60 Z2649 60),Z3989⟩,⟨(R Z911 u86 86),(R u101 Z1940 101),(R u120 Z2892 120),Z4108⟩⟩,⟨⟨Z181,(R u120 Z1226 120),(R u101 Z2304 101),Z3300⟩,⟨Z500,(R u93 Z1581 93),Z2487,Z3906⟩,⟨(R u71 Z745 71),(R Z1813 u107 107),(R u120 Z2685 120),(R Z4027 u26 26)⟩,⟨Z952,(R Z2034 u56 56),(R u57 Z2923 57),Z4134⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1336 u94 94) u122 122),(R Z2351 u14 14),Z3388⟩,⟨(R (R Z571 u28 28) u140 140),Z1637,(R (R Z2563 u58 58) u178 178),Z3943⟩,⟨Z796,Z1867,(R u101 Z2746 101),(R Z4065 u32 32)⟩,⟨Z999,Z2135,(R u121 Z2944 121),Z999⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u30 (R u22 Z1094 22) 30),Z2224,(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),Z1391,Z2412,Z3644⟩,⟨(R u93 Z637 93),(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),(R Z3970 u14 14)⟩,⟨(R u22 Z871 22),(R u37 Z1910 37),(R u120 Z2837 120),Z4089⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),(R u60 Z2242 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z410 u137 137),(R Z1446 u124 124),Z2465,Z3820⟩,⟨(R u7 Z714 7),Z1753,(R u60 Z2656 60),Z3993⟩,⟨Z921,(R u37 (R u7 Z1962 7) 37),(R u120 Z2896 120),Z4115⟩⟩,⟨⟨Z187,Z1235,(R u101 Z2316 101),Z3321⟩,⟨(R Z515 u3 3),Z1585,(R u57 Z2497 57),Z3916⟩,⟨(R u71 Z751 71),Z1822,(R Z2697 u124 124),(R Z4035 u32 32)⟩,⟨Z966,Z2055,(R u57 Z2927 57),(R Z4141 u107 107)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2366,Z3424⟩,⟨Z582,Z1642,Z2573,Z3948⟩,⟨Z800,(R u37 Z1879 37),(R u22 Z2760 22),(R Z4069 u32 32)⟩,⟨Z1018,(R (R Z2143 u58 58) u170 170),(R u60 (R u57 Z3002 57) 60),Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1129,Z2228,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R Z360 u136 136),Z1422,(R Z2434 u107 107),Z3661⟩,⟨(R Z647 u69 69),Z1723,Z2638,(R Z3974 u14 14)⟩,⟨(R u22 Z883 22),(R u101 Z1932 101),Z2850,Z4093⟩⟩,⟨⟨Z158,Z1177,Z2264,Z3258⟩,⟨Z444,(R (R u93 Z1497 93) u94 94),Z2475,Z3825⟩,⟨(R u7 Z723 7),Z1760,Z2663,(R (R Z4019 u26 26) u32 32)⟩,⟨Z928,(R u101 (R u71 Z1988 71) 101),(R u120 Z2907 120),Z4119⟩⟩,⟨⟨Z191,(R u121 (R u93 Z1268 93) 121),Z2325,Z3327⟩,⟨Z531,(R u93 Z1590 93),(R u121 Z2516 121),(R Z3924 u107 107)⟩,⟨Z776,(R Z1844 u164 164),(R u37 Z2716 37),Z4039⟩,⟨Z980,(R u57 Z2067 57),(R u121 Z2936 121),Z4148⟩⟩,⟨⟨(R u71 Z322 71),Z1355,(R Z2376 u126 126),Z3469⟩,⟨(R Z595 u74 74),(R Z1653 u94 94),(R Z2588 u122 122),Z3953⟩,⟨Z804,(R u101 Z1891 101),(R u62 (R u22 Z2773 22) 62),(R Z4073 u32 32)⟩,⟨Z1022,(R (R Z2166 u74 74) u122 122),(R u57 Z3012 57),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
