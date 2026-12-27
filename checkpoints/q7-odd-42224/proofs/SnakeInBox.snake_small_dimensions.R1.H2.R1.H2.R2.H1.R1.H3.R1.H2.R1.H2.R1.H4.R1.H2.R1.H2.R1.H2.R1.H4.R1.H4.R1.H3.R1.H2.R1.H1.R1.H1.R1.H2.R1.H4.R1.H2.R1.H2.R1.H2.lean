import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2476286 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11274838056) (lf 155653) (lf 155653)) (lf 125905424130211) (lf 647239) (lf 62129722712165)) (node (node (lf 95118293082253) (lf 16107724912) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 47834259308566) (lf 2056403)) (node (lf 117108525703317) (lf 7010591510958326464662) (lf 53332690034719) (lf 3277089)) (node (lf 990879889489084564) (lf 1630279) (lf 61029808365607) (lf 11275395112))) (node (node (node (lf 2483101701) (lf 13423181896) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 101553901283135817486237712) (lf 139104396091597)) (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 123709622493385) (lf 16980599021)) (node (lf 100615582834835) (lf 516151) (lf 53332689952801) (lf 3227973)) (node (lf 10671579287) (lf 468418346611146760) (lf 1908841) (lf 14228185172))) (node (node (node (lf 73735) (lf 117659958689846) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 6107586579) (lf 7449927727)) (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 14967070931) (lf 16913268928)) (node (lf 13745371906056) (lf 1597507) (lf 7181492323) (lf 3178845)) (node (lf 88521223381137) (lf 876635) (lf 57731139051561) (lf 100065759117336))) (node (node (node (lf 40134926082057) (lf 16107700336) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 50583239688212) (lf 16175177961)) (node (lf 12013756563) (lf 100067571941522) (lf 139103053766813) (lf 3211535)) (node (lf 7969822186296669536392) (lf 46734412128261) (lf 468429893160960036) (lf 3195245)) (node (lf 11208532131) (lf 6241755205) (lf 1080992019110461608) (lf 12215091254)))) (node (node (node (node (lf 1106053) (lf 13892911144) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 1695943) (lf 1639371844329750604)) (node (node (lf 112711552966797) (lf 116561655005256) (lf 112711552966797) (lf 112711552966797)) (lf 8707655931444491223180) (lf 9076798002144061571270) (lf 1728691)) (node (lf 954848892909928580) (lf 9076653869361651826838) (lf 6376087639) (lf 3227943)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 495453140528414758) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 14362706006) (lf 4630814725) (lf 4630814725)) (lf 88859811120685952352403462) (lf 132505178546321) (lf 130307497500845)) (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 1008925627905638600) (lf 16980484317)) (node (lf 118209782161559) (lf 4228309023) (lf 53332622835744) (lf 3293511)) (node (lf 14966579351) (lf 128107132035269) (lf 57731273498665) (lf 15033491552))) (node (node (node (lf 1122439) (lf 131953610063926) (lf 1122439) (lf 1122439)) (lf 26940786663433) (lf 14295916691) (lf 1080995317913600174)) (node (node (lf 7674638256168252833928) (lf 131956428636256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766697) (lf 16846119067) (lf 3195139)) (node (lf 84122774184073) (lf 811075) (lf 15772459235) (lf 3342685)) (node (lf 123708011454621) (lf 1794253) (lf 7047028777) (lf 109961363914776))) (node (node (node (lf 92918464454789) (lf 1695939) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123428) (lf 119311307415701) (lf 811091)) (node (lf 1677893651) (lf 34638307581975) (lf 139103322218701) (lf 3326223)) (node (lf 6107127827) (lf 97926681115943859833552900) (lf 130307497681093) (lf 3244399)) (node (lf 15235113123) (lf 14027432133) (lf 7449976939) (lf 13423050824)))) (node (node (node (node (lf 1204359) (lf 125355600674856) (lf 1204359) (lf 1204359)) (lf 1026913085091496068) (lf 53331750395977) (lf 139104396091627)) (node (node (lf 253969) (lf 126457259802696) (lf 253969) (lf 253969)) (lf 1433647) (lf 9076798002144061472918) (lf 16443547861)) (node (lf 47830433718291) (lf 101717107875993) (lf 123710025162911) (lf 3244331)) (node (lf 2080595991) (lf 8486466157489704943750) (lf 131407277777063) (lf 1105987))) (node (node (node (lf 13221568645) (lf 16107536496) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 3288473609) (lf 123159530176596) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 1794139) (lf 901182)) (node (lf 6715326495144419672198) (lf 105015575691422) (lf 15101305041) (lf 3244363)) (node (lf 53328528793625) (lf 128107668971721) (lf 7047274569) (lf 15436144742))) (node (node (node (lf 1122313) (lf 13423345736) (lf 1122313) (lf 1122313)) (lf 468400752277356552) (lf 51132995625029) (lf 62129856946257)) (node (node (lf 1812127763) (lf 16913301604) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 53332555767885) (lf 3285391)) (node (lf 119307817394327) (lf 1859779) (lf 15772442787) (lf 3318163)) (node (lf 8264866511433774596240) (lf 1794243) (lf 132506789404873) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 14362894422) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034107016) (lf 9003002018649834406036) (lf 2007267)) (node (lf 46730922074117) (lf 3691298838) (lf 121510330736797) (lf 3227927)) (node (lf 120407060603027) (lf 117111478853765) (lf 9003074085041039229092) (lf 3252619)) (node (lf 55528088969251) (lf 15906480325) (lf 16040960235) (lf 15033663584)))) (node (node (node (node (lf 1597603) (lf 12215222326) (lf 1597603) (lf 1597603)) (lf 56627600613411) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 119311441764505) (lf 16577650871)) (node (lf 84022336846697872777953286) (lf 4161093658) (lf 1004422578034032798) (lf 3326257)) (node (lf 10805829787) (lf 468418346611163204) (lf 8781695141208057757862) (lf 1695751))) (node (node (node (lf 11074183301) (lf 13087719478) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 6107603027) (lf 62129856897071)) (node (node (lf 5436219409) (lf 16913170516) (lf 5436219409) (lf 5436219409)) (lf 62125695639569) (lf 423388948615282714) (lf 16980517057)) (node (lf 18143619768341) (lf 12953526449) (lf 1859683) (lf 3178833)) (node (lf 88521357631641) (lf 8560262138234951729288) (lf 62129454227529) (lf 2064519))) (node (node (node (lf 40134925950981) (lf 14362869846) (lf 40134925950981) (lf 40134925950981)) (lf 97318121824393) (lf 50583239802948) (lf 508967238012370992)) (node (lf 14161191059) (lf 132503030800529) (lf 139103322218715) (lf 3178761)) (node (lf 119309428072601) (lf 55531042054213) (lf 55531981545509) (lf 3228003)) (node (lf 2617548835) (lf 1679437) (lf 132506789388457) (lf 131951596797976))) (node (node (node (lf 7379382255801213173892) (lf 15302418532) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129204361732267) (lf 1761367) (lf 2023651)) (node (lf 86321931657363) (lf 100617327796375) (lf 8265136760400524181660) (lf 3244315)) (node (lf 121506572230797) (lf 125908377182341) (lf 9003074085041038983332) (lf 10201653272)) (node (lf 55528088969221) (lf 15906480269) (lf 16040943787) (lf 2064540))))) (node (node (node (node (node (lf 286725) (lf 13087604776) (lf 286725) (lf 286725)) (lf 125905692565667) (lf 778319) (lf 62129722662989)) (node (node (lf 112710479126669) (lf 2064451) (lf 112710479126669) (lf 112710479126669)) (lf 130304007577741) (lf 51682885550102) (lf 2056371)) (node (lf 117108257235077) (lf 9076653869361651925158) (lf 6510338135) (lf 3326241)) (node (lf 990879889489084556) (lf 56630687899719) (lf 56631493189671) (lf 1409031))) (node (node (node (lf 4630585349) (lf 1409103) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 1433735) (lf 15302516836) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 123709622493337) (lf 16980599005)) (node (lf 118207768879251) (lf 516143) (lf 53332555735073) (lf 3342661)) (node (lf 12819095707) (lf 128106595147973) (lf 62129454243941) (lf 14362001415))) (node (node (node (lf 188423) (lf 123157516910646) (lf 188423) (lf 188423)) (lf 1384489) (lf 102157552558725185994768402) (lf 110620845065368920025317422)) (node (node (lf 11879456905) (lf 16913186902) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 16846151899) (lf 16107962560)) (node (lf 17593863946248) (lf 565315) (lf 6913024035) (lf 3195229)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 7584161865) (lf 12886147096))) (node (node (node (lf 79790579942186610048679940) (lf 2064576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447385737) (lf 121510330785989) (lf 16175177905)) (node (lf 14161240211) (lf 303125) (lf 123709890928845) (lf 3244303)) (node (lf 7969822190145161576584) (lf 55531042021381) (lf 486445941139210276) (lf 3309933)) (node (lf 11476967587) (lf 7315497029) (lf 1080992019110232232) (lf 1573020)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 1827023) (lf 1639370194860933196)) (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 1062946280693907596) (lf 8191327264458147414166) (lf 9224480056518695862450)) (node (lf 1237015) (lf 9076653868811560468630) (lf 6376054815) (lf 3309863)) (node (lf 2214846487) (lf 127008023060679) (lf 468430992672604198) (lf 1572871))) (node (node (node (lf 9463472261) (lf 15033794656) (lf 9463472261) (lf 9463472261)) (lf 100616656707747) (lf 132506252353681) (lf 139104127393965)) (node (node (lf 927837191354318982) (lf 2064463) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 977398781112287384) (lf 1139548161054703836)) (node (lf 100615985488019) (lf 106115691372719) (lf 53332488618016) (lf 3342663)) (node (lf 14966841503) (lf 114912455598217) (lf 7584161895) (lf 15301640199))) (node (node (node (lf 1237127) (lf 16912924726) (lf 1237127) (lf 1237127)) (lf 468400752277372964) (lf 14698602707) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 16913268832) (lf 1204243) (lf 1204243)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3227907)) (node (lf 101715094462613) (lf 1614019) (lf 15369789603) (lf 3211615)) (node (lf 106113677861009) (lf 1925325) (lf 132506789404901) (lf 10201194520))) (node (node (node (lf 92919001325701) (lf 14227767363) (lf 92919001325701) (lf 92919001325701)) (lf 8560081976655523119240) (lf 121510330671253) (lf 802898)) (node (lf 46730922074131) (lf 34088551759894) (lf 123709890863261) (lf 3178773)) (node (lf 1270064574955216914) (lf 117111747322053) (lf 134705812644005) (lf 3285391)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 7449960547) (lf 1695900)))) (node (node (node (node (lf 1335431) (lf 126455112319016) (lf 1335431) (lf 1335431)) (lf 1026915284316102788) (lf 62127843418185) (lf 132507057873069)) (node (node (lf 385041) (lf 131954818023496) (lf 385041) (lf 385041)) (lf 3288719399) (lf 9076798001593970114710) (lf 138554908639444)) (node (lf 30238650343447) (lf 106115288604825) (lf 122610245099679) (lf 3309867)) (node (lf 4228112407) (lf 1646665) (lf 128108608413863) (lf 1597575))) (node (node (node (lf 10000375941) (lf 2064556) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 8855446076609906933904) (lf 7584211051)) (node (node (lf 5435957257) (lf 125358553464916) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 6376104027) (lf 770110)) (node (lf 7895918115861830975622) (lf 12953575609) (lf 15101272273) (lf 3260747)) (node (lf 53328528744465) (lf 128107668906121) (lf 7047274537) (lf 16107044871))) (node (node (node (lf 22541129293829) (lf 1572943) (lf 22541129293829) (lf 22541129293829)) (lf 97318121824421) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 5570224147) (lf 131956831289446) (lf 5570224147) (lf 5570224147)) (lf 132503030833297) (lf 1567305453124927564) (lf 3293443)) (node (lf 119307280507017) (lf 1613893) (lf 8634112179769926238370) (lf 3342687)) (node (lf 8265006124671624773776) (lf 1925315) (lf 132506789404841) (lf 123155503644696))) (node (node (node (lf 110511187435657) (lf 15033172035) (lf 110511187435657) (lf 110511187435657)) (lf 1400875) (lf 9002984002601856041108) (lf 2007251)) (node (lf 5704458261) (lf 105015777091763) (lf 139103053717661) (lf 3277079)) (node (lf 119857371906203) (lf 125907571875973) (lf 8707908163813707907236) (lf 3187075)) (node (lf 6778298403) (lf 13758931085) (lf 15906726115) (lf 15302099044)))) (node (node (node (node (lf 873787397950718084) (lf 1573036) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239724216359) (lf 53331750363153) (lf 139104396091621)) (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 123709622509769) (lf 16980599019)) (node (lf 84023517438318590189256710) (lf 1564735) (lf 1843297) (lf 3350935)) (node (lf 10805829783) (lf 360328107062231048) (lf 9076843046387410583718) (lf 1105999))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 5704933395) (lf 7584210991)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1369121227842846736) (lf 14967087323) (lf 16980385985)) (node (lf 13745439023113) (lf 12953526433) (lf 6913040483) (lf 3227987)) (node (lf 106113677910173) (lf 8560262142083443769480) (lf 62129454227497) (lf 10470227992))) (node (node (node (lf 22541666230281) (lf 15033958496) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 50583239802900) (lf 508966138500743216)) (node (lf 10403111059) (lf 8855301943827497287824) (lf 123709890977949) (lf 3227913)) (node (lf 6789122479188201341064) (lf 46734143692805) (lf 59930162274341) (lf 3260771)) (node (lf 2886000675) (lf 5436448837) (lf 128108474212521) (lf 16912678936))) (node (node (node (lf 7379454313395251101828) (lf 15435874371) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204227498147) (lf 52232641372183) (lf 2023635)) (node (lf 117108257235091) (lf 105015642742935) (lf 1826911) (lf 3277083)) (node (lf 121506840682637) (lf 7822338331541218279556) (lf 1892455) (lf 1277959)) (node (lf 6778298373) (lf 8707854109071898083468) (lf 15772442795) (lf 11544100904))))) (node (node (node (node (node (lf 286739) (lf 109962437656616) (lf 286739) (lf 286739)) (lf 95119098552453) (lf 909391) (lf 1639371844329750628)) (node (node (lf 112711552868493) (lf 2064579) (lf 112711552868493) (lf 112711552868493)) (lf 792728653582860428) (lf 122610110881991) (lf 1859795)) (node (lf 117108525670533) (lf 9076653869361651925142) (lf 53332690001951) (lf 3178789)) (node (lf 990878240020267148) (lf 98530627489893313900199942) (lf 61029808136231) (lf 1409159))) (node (node (node (lf 2483200005) (lf 1695916) (lf 2483200005) (lf 2483200005)) (lf 88858040197222780681601030) (lf 123709085556881) (lf 139104127590605)) (node (node (lf 1433759) (lf 15435874383) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 119311307448473) (lf 139105067180253)) (node (lf 100615985504407) (lf 516127) (lf 53332622934096) (lf 3211591)) (node (lf 14966579355) (lf 110514274869385) (lf 7047274597) (lf 14362402902))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 14430150867) (lf 132507192090855)) (node (node (lf 14026940553) (lf 125359358771296) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 14967070875) (lf 3162371)) (node (lf 17593863929864) (lf 581699) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 123705863938201) (lf 1695949) (lf 7584161833) (lf 10201096216))) (node (node (node (lf 79791760533807327459983364) (lf 13423370312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521225897) (lf 121510599237829) (lf 16175145169)) (node (lf 7748434236364146507923) (lf 294932) (lf 139103322218709) (lf 3260687)) (node (lf 7969822190145161560200) (lf 97926090784102505085681668) (lf 130307766132963) (lf 3342701)) (node (lf 12013838499) (lf 5167947789) (lf 1080992018976014504) (lf 1278019)))) (node (node (node (node (lf 1335429) (lf 117659019165736) (lf 1335429) (lf 1335429)) (lf 774711505958748292) (lf 1958095) (lf 1639371844329701452)) (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 1062944631225090188) (lf 9076798002144061571222) (lf 16980549861)) (node (lf 17044108140563) (lf 106115288719529) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 4228128799) (lf 7896134315035445444742) (lf 495453140528185382) (lf 1572999))) (node (node (node (lf 10000343173) (lf 15302230116) (lf 10000343173) (lf 10000343173)) (lf 127004935774371) (lf 8855446076609906966728) (lf 8855504637150434525356)) (node (node (lf 1187857) (lf 2064591) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 1008925627905540248) (lf 7449862207)) (node (lf 118209782145171) (lf 106115691372703) (lf 15101321433) (lf 3162443)) (node (lf 8191210140627843104918) (lf 128107668906181) (lf 62129454243913) (lf 15301927012))) (node (node (node (lf 1368199) (lf 1572931) (lf 1368199) (lf 1368199)) (lf 468396903785332744) (lf 14430134419) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 132503030833321) (lf 1810525) (lf 3252619)) (node (lf 119307280507029) (lf 1630403) (lf 15772475619) (lf 3277151)) (node (lf 123705863905425) (lf 1794255) (lf 128108608659657) (lf 13892780056))) (node (node (node (lf 110511187370117) (lf 14228676692) (lf 110511187370117) (lf 110511187370117)) (lf 8560118005452542083208) (lf 9003002018649834406084) (lf 2023669)) (node (lf 5704425491) (lf 4161200166) (lf 139103322218653) (lf 3162391)) (node (lf 87421711769747) (lf 125907840344261) (lf 128108474179749) (lf 3309935)) (node (lf 1351717) (lf 15906513101) (lf 7449960491) (lf 14228357204)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 62128917192781) (lf 139104127639781)) (node (node (lf 253959) (lf 16913072200) (lf 253959) (lf 253959)) (lf 4228259887) (lf 123709622509781) (lf 16577781975)) (node (lf 47830836387863) (lf 105565532782744) (lf 1008928926708908190) (lf 3178801)) (node (lf 6375596055) (lf 44535120453701) (lf 9076870068535266394310) (lf 13422362631))) (node (node (node (lf 11074117765) (lf 12886392886) (lf 11074117765) (lf 11074117765)) (lf 100617059360931) (lf 1728595) (lf 62129856929839)) (node (node (lf 3288604689) (lf 126458065109076) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 6241869907) (lf 7382745150)) (node (lf 7896026205551422750854) (lf 12953575601) (lf 15101272225) (lf 3293515)) (node (lf 1297054836638023696) (lf 7969930299079227113608) (lf 57731273269289) (lf 16107233392))) (node (node (node (lf 22541666164741) (lf 1695936) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 46734814781461) (lf 508967238281003088)) (node (node (lf 10134659219) (lf 16913317990) (lf 10134659219) (lf 10134659219)) (lf 106114751733905) (lf 1567303803656110156) (lf 3326211)) (node (lf 119307280490633) (lf 46734412161093) (lf 1876069) (lf 3162467)) (node (lf 8265006124671624741008) (lf 1925339) (lf 128108608430249) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 1342130966160039970) (lf 9003002017000365523092) (lf 2007219)) (node (lf 5704425477) (lf 105015642841255) (lf 139103053652125) (lf 3326231)) (node (lf 119857371898002) (lf 125908377247941) (lf 9003056068993060733092) (lf 3219847)) (node (lf 2751766533) (lf 15906611405) (lf 15906726059) (lf 15436316774)))) (node (node (node (node (lf 1089541) (lf 1409091) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 62127843385361) (lf 132507057823949)) (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 123709622509721) (lf 16980599003)) (node (lf 84023517546408279781031942) (lf 4228309039) (lf 53332690051153) (lf 3178821)) (node (lf 12819112095) (lf 468414498119122952) (lf 9076870068535266164902) (lf 1695879))) (node (node (node (lf 13221798021) (lf 13893025846) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 6107619411) (lf 7449960551)) (node (node (lf 9731940489) (lf 125358687682646) (lf 9731940489) (lf 9731940489)) (lf 1369155862660497424) (lf 14832853203) (lf 16175079617)) (node (lf 18143619768329) (lf 12953460897) (lf 7181475939) (lf 3277139)) (node (lf 106113677910169) (lf 745549) (lf 7047258185) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 15302393956) (lf 40133852274697) (lf 40133852274697)) (lf 97318121808009) (lf 46734747664404) (lf 16175194349)) (node (lf 12013723795) (lf 12282388643) (lf 139103053766869) (lf 3326217)) (node (lf 7969714099905612644488) (lf 55530236715013) (lf 486445941139456068) (lf 3342691)) (node (lf 6644097059) (lf 6241787981) (lf 132506789159081) (lf 11275567144))) (node (node (node (lf 1155085) (lf 15436636262) (lf 1155085) (lf 1155085)) (lf 128654538793122) (lf 51682885648454) (lf 2023603)) (node (lf 117108525670547) (lf 135802505322663) (lf 53332690034775) (lf 3178785)) (node (lf 121506572181645) (lf 8412634141899923931268) (lf 61029942616103) (lf 1278087)) (node (lf 10773348921001831055364) (lf 1695823) (lf 9224444023324234498218) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274936360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 1712335) (lf 13429734148749317144652)) (node (node (lf 95118293049477) (lf 13893173320) (lf 95118293049477) (lf 95118293049477)) (lf 1062946280693907620) (lf 135804653084887) (lf 1859763)) (node (lf 954846693886673028) (lf 9076626847213796245654) (lf 6510338079) (lf 3211559)) (node (lf 990879889489035404) (lf 98531217785703672605851654) (lf 495453140528414790) (lf 12214255623))) (node (node (node (lf 4630683653) (lf 14228488276) (lf 4630683653) (lf 4630683653)) (lf 88859811084653856798556166) (lf 123709085524113) (lf 139104127590573)) (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 123709622395033) (lf 16980549869)) (node (lf 118208171548823) (lf 4228309039) (lf 53332622934048) (lf 3227975)) (node (lf 12819095703) (lf 128107668906183) (lf 57731273498697) (lf 15033171975))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 22542605918217) (lf 14698586323) (lf 1080995317913796814)) (node (node (lf 11879587985) (lf 126458870415456) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 14698569883) (lf 3187075)) (node (lf 88520954929301) (lf 680003) (lf 15504023779) (lf 3277149)) (node (lf 106113677893777) (lf 1679555) (lf 62129453998121) (lf 13087473688))) (node (node (node (lf 79791760605864921497911300) (lf 1695811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6789194545579406164104) (lf 121510599237781) (lf 8892402629997261095088)) (node (lf 1220629) (lf 1499191) (lf 123709890928797) (lf 3293455)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 128108474425541) (lf 3211631)) (node (lf 11476983971) (lf 7315628109) (lf 1925227) (lf 1597596)))) (node (node (node (node (lf 1597573) (lf 123156577386536) (lf 1597573) (lf 1597573)) (lf 1026915284316102818) (lf 1712209) (lf 132507057873125)) (node (node (lf 918828892453707908) (lf 125357748158536) (lf 918828892453707908) (lf 918828892453707908)) (lf 1062946280693858444) (lf 9076770979996205891734) (lf 16980549845)) (node (lf 30238247673875) (lf 106115288719513) (lf 123710025195735) (lf 3195179)) (node (lf 6375612447) (lf 8486430125394151096454) (lf 131407277777095) (lf 1597447))) (node (node (node (lf 11074084997) (lf 15436447846) (lf 11074084997) (lf 11074084997)) (lf 100617059377319) (lf 8855378520966094717072) (lf 1957999)) (node (node (lf 2214731785) (lf 117661971955796) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 1008925627771322520) (lf 901214)) (node (lf 118209782210711) (lf 105565935485086) (lf 15101305049) (lf 3195211)) (node (lf 1318945) (lf 119310502109321) (lf 62129454243881) (lf 15435874311))) (node (node (node (lf 1630343) (lf 1597632) (lf 1630343) (lf 1630343)) (lf 468400752277372936) (lf 1744981) (lf 1974385)) (node (node (lf 1812111379) (lf 131956697071716) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 53332555817045) (lf 3260675)) (node (lf 88520954929289) (lf 1728707) (lf 15504007331) (lf 3293535)) (node (lf 123708011454617) (lf 1925327) (lf 128108608659625) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 14362001475) (lf 110512261111941) (lf 110512261111941)) (lf 8560118009301034123400) (lf 8117540287063797563540) (lf 2056437)) (node (lf 1677893637) (lf 4161200150) (lf 139103053717709) (lf 3211543)) (node (lf 120407194837147) (lf 125908377215173) (lf 9003074085041039229124) (lf 3342703)) (node (lf 2751766563) (lf 14832738501) (lf 495455339820105770) (lf 14362574934)))) (node (node (node (node (lf 1597587) (lf 16912810024) (lf 1597587) (lf 1597587)) (lf 30239321546787) (lf 53331750395921) (lf 130307900350637)) (node (node (lf 385055) (lf 14227767375) (lf 385055) (lf 385055)) (lf 7449485359) (lf 119311441764553) (lf 16577781943)) (node (lf 47832447000599) (lf 516139) (lf 1008928926440472734) (lf 3309873)) (node (lf 3468267126628559306774) (lf 40136939708425) (lf 9076870068535266394278) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 5839167571) (lf 7584211047)) (node (node (lf 5436088337) (lf 131955623329876) (lf 5436088337) (lf 5436088337)) (lf 62125695688745) (lf 6376087579) (lf 16980517089)) (node (lf 1253401) (lf 12953575585) (lf 8302034753247350751392) (lf 3342667)) (node (lf 1297089471455674384) (lf 8560226109437932765320) (lf 7584161893) (lf 2064391))) (node (node (node (lf 40133852209157) (lf 14228652116) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402149) (lf 51132995510293) (lf 508967238281003056)) (node (node (lf 10403094675) (lf 16913399920) (lf 10403094675) (lf 10403094675)) (lf 132504104607913) (lf 123709890978005) (lf 3350935)) (node (lf 119309428007061) (lf 55530505183301) (lf 59930162520101) (lf 3195235)) (node (lf 1335331) (lf 1053962173398220994) (lf 132506789388489) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 15301640259) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 9003002018649834291348) (lf 2056439)) (node (lf 10182981044251920580612) (lf 105015642841239) (lf 9298167940976811344076) (lf 3195163)) (node (lf 88521223397517) (lf 125907840311429) (lf 9003074083391570215076) (lf 10200743943)) (node (lf 6778331173) (lf 14832738445) (lf 16846282987) (lf 16107405424)))) (node (node (node (node (lf 1409359877) (lf 1597612) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 62128917192721) (lf 132507057823917)) (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 119311441666201) (lf 138555311341786)) (node (lf 87421443301523) (lf 4228309023) (lf 53332690051105) (lf 3195205)) (node (lf 14966595743) (lf 468418346611163144) (lf 9076870067985174806694) (lf 14227767303))) (node (node (node (lf 1105927) (lf 116560447045686) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 5839151123) (lf 7449960495)) (node (node (lf 10805715085) (lf 126458199326806) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 14832853147) (lf 16913400032)) (node (lf 17593863946260) (lf 869299194036617376) (lf 6778806307) (lf 3342675)) (node (lf 123705863954585) (lf 876621) (lf 7047258153) (lf 11543969816))) (node (node (node (lf 40134926016521) (lf 15436611686) (lf 40134926016521) (lf 40134926016521)) (lf 128104984289445) (lf 414377900465750036) (lf 16175194345)) (node (lf 14161207443) (lf 12282388627) (lf 121510733455517) (lf 3162383)) (node (lf 7969822190145161576596) (lf 55531042086981) (lf 486445941139456036) (lf 3178861)) (node (lf 441375855776923683) (lf 7315529805) (lf 1080992019110461640) (lf 1409180))) (node (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (lf 97318390292645) (lf 51682885648406) (lf 2056419)) (node (lf 86321931657349) (lf 135802505322647) (lf 6510338139) (lf 3244321)) (node (lf 720662262378037388) (lf 8412670172895966150788) (lf 61029808365639) (lf 11274616839)) (node (lf 95119098552483) (lf 663631) (lf 1941613) (lf 12886278184))))))
set_option maxRecDepth 524288 in
private def p2476286 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9637280989527046c4b9c00712e61bba548c43b0cd52a3e08b82f0951b19e433685768d931b240034a8b80d2099a544c6370d612a1e1a4866a950b16fc2e288ce9507195432d863305722412540c27b050d29fe1ac85628547031c15147058306035c0c346c58a9607aa169c12d060907f600381fd0d8a1dcc38242c385a60b0c0554a7d84f607aa365c16b000e1b2c37c472f8786190c39787750ecd29ee27d848894f31a64097830494ef0fd41fb828a94eb08141334a738252122a538c07702c929be3de81f70fa929b6079813e94d707dc4674a698c3e15e252dca5b05dd142e28585091209299e52584588dfb1bf404c43958a4a0e5423e4a658f4a13ec2454a638a8e1a542cf4a61813206d437ec6df0ee61bf252fc61f040e15e2248c09d01360cc2245c48b0cf6124252ec6950716124252dc10b02bd2966079845a94af085410f899b105d1b963b586e494ab107c15c865894a707dc416437f86960dfa528c0f313bd293e21b8458949b03cc2304a4b8cd211542b04573840e151c2b94a49821625a24a4c305060604944a44a47845e0c0a522c31b148718bc3584a41897a12ec2444a3f8d12123251ec32d065602aa479c8f30b9216c440948f391e62012493c2d5124d28ee0948162947310dc1c18480946f01c406445798af219c42b94a35886e1202519c5d70add264e0378992946325a44604a2f821613ec2464a2d86b2170c4e74a2b85b228a603a826e89fb10f427e847c944f02040e08186944b1dcc36280068e431dc43904a238526195a510c0f30369287e03b826e8db71dc436d4933861a24ca50ec48f0922112c28a4a1b87ee022a50cc68f09e611d4237844509591cde39b83c2942f07dc2dd8250942b19ec23649518d1e125c4a84a1389e611c2508c445092e11c2507c4dd0995283620d839e925b0c1c18282ad1259282e342859e88ef03cc0a2446f88de19cc23b4a09821604fa503c6770605281621b8a0386b21172500c077077127d602889f493ff044c08788e893fb07dc17249fb80c227e620c83a093ef13ec24949f5842a093a4f9c11705dd27c616782c10155239615d88e501311b86370809893df0e0c4f6c53b0b0d27ae1a9839c93d306940ba49e781120a324f2c12902c1278e31589b093c308cc18149df886e116a4eec3f30aed276e2e5857093b3106429549d7825a0c1a398c73107852756340867713a704a424749d18a3e04fa2dcc3590b72158a4d5c0db1355273e2b0866908b927361ac8460939704a418249c980c205124e3c0890386061a4e2c67f0cde176c2b849c381ce27060f682e4937f173c2b849bd8112061a4ddc0f308b926e60f689b781e60b924dac31b056a0cfa4d9c14f04cd1cce11583028da30f0c368873293630224147431d84360c7417649af8d0219bc1b5849708d926b615381e704f926ae0d08174935301840a049a786e615d24d2c659073218bc1c0859e93472624104826d0ae215d41f8803106f526862e3899f88320e7a4cec129060d266e2a38695071617342cd49998b9e09a24cbc043008a0bc24cac5a9043e092a4c6c21f0b6a0932109c4dd1319083e107800d0425264e104826c9323067c375c0c7015503de00380f70d8a1dcc375498f86ea11b24c6c44708e9262e2a3836f0b9a15d24c4c69104120de42ba4987824e12324c2c6450a9a16524c1c50f089612224c0c125015525fe223846c858f0b1c055497d8cfa03924bdc5490add25e608184728e5b01b41b883b88d8f1b1c39683c292ef18dc28186b492eb14ec2af49738eea1b224b8c3910baa0e324b7c38b12761a142cd496d8bd217ac2ae496b834a131428a4969886e11fa4b3c39d01660e620e2c1c3038a216a4abc2c912ad259619082ee92a313cc4a8496386de15ba4b0c6370ca9257e33f86aa92bb0e2c249495b8e5e0f0a4acc5d510bd255e0ff826692ab04044a9c4f30d1e25462228470929f008400f82e4929b140c359494b84de07841384949845e02aa4a3c2cd040e09c24a2c5470add250e31385709283186c2b8493f8d021aaa49ec23304d924ee1c58695091d24e6348836f0ae924de11582dd060d24d600d834b069a0ee2499c22f125724ac19589318cfa0c22497c22b05ba0c02151c2a3125b0674055492b86560c02494c2c5045e09ba493c2c5015524962238470921b1a44342854b121a11ca491c38b0b35248637786f78eea1bda48fc5b70ac1247648e82c9059a218248ec81b05ae20c248dc2750e1e1c1a48cc2c9122f081c2ed826a922b129407d81608e1f1dd4387491386260b24133486d90da006a488c53b0b4a1582487c7a1113202aa486c0fb0035242e21b845c9213112407246ed8e3a1dcc376490786421aca482c09907861b843ba872e9207111424749018a8e173c2cb48ff8342036c09848fd8a06149a47dc445091923e627986aa91ef111424448f581f6112423848f38b662242033c09900ce1b7c3b986d891e3020414746e98e561b5e04c86d70dd109060f3824091df0d4c22e48ed8c3e15c2475c28f0516078c13e48e9800e026436487750dc11b3600386cb8d9a1b2a473c00707861b2c3b887308dab001c36b86d491cb1b7c3b9871491c7174c119826e87a70f4c00d48e1843e0bb246fc1170901237611186390b11236e1b7846c91b3236446685ab119d23662db85a511a5) (q (ReplayFast.packedGroup 6 0x2c4e2838af0961b07c429f8a4b0cd52b4e32d8657082a2b4a584c3230b2718ec358452d83e207e4364843b0cd6156422e44ab95f2158c1af8756862b03cc17281ed03de07d40fb8b0d16221aec35b852d062a206c3f1885d0c4e1c143558b090bc61a0c340867710a212ac4d4810b060e164c2494b11905623142578b0f8c4e2c22586c51b03622b042578b0b06461ac458286410d72217c40d885d0ba21c143f14b0b8726228458488238c4e20744118783160d2c26355895f0cfe0eb42b848a18f56228443b8b078dc21c7c364843b08b611742688366960b1acc35884030a3e118422d8353068610ec583895f0c4e20c43c18b0492bf257c2bb4b07919e1eac582c63b11d12bfe4048afe960718bc2cb4b018c061cc257fc00f0032005c3ae4afd8c6e1aba57dc1a103052be6300853d0abd2bde21c84cf08b52bd6183833306152bce31986010cad2bc619286b294670db45194aef86da17342b742db814a026c16d4aed8d3618543554803801e200a575c1b1027d2ba618d8a88955f21545574a9f801e2a7a573c04300820502570cae1091d1ce61c0862f0b291c1642a86270d5619fc34d869d0ade15c401e82030eea005c04487048b5314ec2d4855e88431084363873895cb042c0a04ae3907a006400780170f1d2b86097851509112b7e1c58547133616541578649047617c40f0857095bb03b407a88e695b70d642b04ad98daa2b5e26784d10e6d2b5620d841115852b4e319875695a3151c32d86590bfe18bc2b7859506a60e041cc4acf8da61c9c1c34acd843e16a429d858a95971704564c359139d2b1e56082e503ea2a92562c51f08c12b0e27f850712092b0602d8abf8366051255ec0610b8e0942505ca0b09252aee0a2813f00b627fa02ac05504992ae641288310c422aa60078aa8956f016c55ac2b904a12ace00b8760956310ec22d4aaf8032005c00787748edb1ac418c82990bda02643b68642955b10544824aab8bda001e003871304e92aa600b80190eb52486068816b1242046a553c5ff0cb52a961908aa392ca283c1764aa18032005c3bc4a9f8032005c3b54a9d80c22682401c0191005283e10d8a0e94ef12dc3654a0f842e27fa1adc35b08c125c620086e907110fc62ba857107e20dea4adc66f0d0211c246dc2c906260cfa442c48b091a1a541c748818d22152434540c980e610a4064487d8d22236a43cc87514ee0a2c1f9847490eb0fd41f8847480d301a406448718a7a19aa436c4ff0a061cdc36886e30daa21a629f866a90cb1a442bb484f8cde1a0423948398cea1a2423a481f8fba07dc3f945998b3219e42ce4803802e1df23f3c34b08e9022e01b808a80371ed400d47a98f52200a3e3c7b90fcd1de63bc87c68f1f1e243c747758f1a1dd23bec7a110d91dce3d287728ee31ec43b8476b8efa1daa3b0c7ad0ec11d763c0875c8eb71e143ad47598f2e1d623cec69d141d1e4e204897087af1e741eb471b807e1c6a1a6c04f06990d063c883408cbb0ac432e4241809a09021c8c40907210e36204838c871f10241c747518f3a1d421c4c40107110e1e2008386870b10041c24389868a0e221c3c345070d0e161a2838487af1e4c1eb401980320f5a007c00f07ad005e00b83d68037220400d480390ea006a3f3c88500351f1e3e3801a8f1f20e400d4775909e006a3b9c87100351dc643e801a8ed71f9c00d476190f2006a3aec80300351d6e40f801a8eb3219400d475190d2006a38dc78f00350f461e8801a869b0d3400d43418682006a1a7c34f00350f1e1e3801a86970d2c00d435186a2006a38cc71b0e311c3638d870c8e071c6c38146f58e361bd236ec71b0db90f0e3a883c281331d4404c40078ea2001a3a7c7510e9d1ca63a887288e771dac39d46cf8ed61b3a2a2c7710a89110e3b884428e131dc438446f18ee21bc2393c7710e4d1cd63ba87348eaf1dd44ad46c98eea1b223aac7750ec11d0e3ba87428e3f1dd438f473d8ee61cf236fc7730dbd15163ac85448e7f1d742a2473d8eaa151239dc75b0a891cd63ab854488871cec22146e78e7e110a371c73d08850f0e39a83c281331b9c04c46df8dbe0262369c6e30131001e36980068d9f1b3c003465d8be219743244949862225224ffc04313fd268e00789a2945b03cc516472f880a1cba486c3511219019e020806692df1a544b74a2b8bba28aa2b9c5cf0ae5283e2238a0e8e5b129439649758b4a25d24b8c34d12e1251e2ec894692530c344944229808a08a2112c045044904660218118844f01141134443868e110a2a2c3490a8910861ff842086cf0d0c1b34643880a190a286c4030a190da61a1836886cb0d0c1b2406580820192031c04100c50e260238388870f011c1c34385808e0e1208ec0430239046e021811a93171a444c5499188162642109c68f04250dee1a5837a80f7012403d4079809201e2217c407085d10ce20384328863101c218442d880e10b2099c04b026504d602581348263012c0984241854e090211ec04d047908ee026823a8a2b102c28a437d86960df2323c40d0c8d192620686488c971034325455386a2154a28cc40b0a31145e205851687230d341c8438d869a0e32326c40d0c9908fe026823e871f0d341c7496b881625aa47fc04b11fd2a6e31b8a998a76162254bc6950716165254ac437022e11fa500c38b1401) (ReplayFast.packedGroup 6 0x2cf619f8a7913e12cee05b865a967304ec1264b37868e0d0c22c4b358326064418c4b33932e1e1a598c3ff080a19520f8c53f03e1253e2a385cd0ae1201e07388ee80470c54011880b0f7a168440b87ff0d7220542db85ab1022204c346854701e60b940f689430ff5008e405881700461d2e35c87fe80471ef440b88150ffe1aec40780f316262c24400877f100e2bdc1728023083e06cc0a2852b129e02c42688ad30cb218cc1e187630c1607cc44b402395ee2c4c58486e10dbe1c5415d874b0eae18cc32c86af08321484011495d8d2a2572011cb090da61c240a2813f00ce008c001832105da2a24113411d8c62161a011c6d300ce1bc4000802312160472597c8f114792b862a585769157175c1bd452d84a207641274315862a22e429687db115603cc41148ab91ae1f6c3dc88ad1156220c3db80f305ca20cc43181ed03ea07bc0fb87f905a21af446888cb0c3e2b045638287051e2b84425827301020a441918a3d01561acc4a6831909f6230c0b3812f035918fe114824e8a5b0c543ed88b901e60b940fa81ef03ee2cb4296863e965b193c35fc51b0d7d27ee0f68250921f0c7c17744ab95f212ac3018756912f180c300855b0e6e1b5421d80eb08b91e864568019001e005c3e34315862a1f3c3d085bf0b9216cc2e288b3111222d445b868d0c36151c577868d15da1aac34e88028f431e8445b86b910ad1e8641388970f422264435879f16122cb442b86bb11622c4c4fd868d116607dc17280e701d203bc59787ed030e060403e8087010202ec36986cd03ae08443be817102da200c4f8890f04f20a1a4fdc6ab0cfe1a6c34e8803165e0b940f681f7116627ec2bb4b2f81ce26f43f64b2d9612209c44b886b0f3e17fc313862b0c3222cc40181f709620b942af885701d203bc29f86bb0d9a22c45898ad305721b4a4fdc35306da27ec44448039132200a550c69d0d361f340078aa096570d4c2bb4b298d361a745574ab396462aca593caaf0c422182592c6230c562c82591c61b0c4a2c864548019001e005c00d4ab3919e228c3108019001e2aca58bc623162d2c7e418861b1059295619483270dc107c60f8855e8f97064c09f4315862a1f0c35d87d30d721f642e28b1316121f2c3bb87c514aa039c07680f50f7e1eec0c38181010e02240b3858115422c7c355868d0faa29bc5868af90d921b3437087310572180c5694b1f8f961ddc3e285ff0c4e2b4c3ea8a6f057212ac3704aa18f9a1a6c34e8aa094ab1f0c35d87d30d721f642e28b1316121f2c3bb87c515ee0b943df81ed14de07bc0fa868d0c4e257c1a9845d08c210ec26886c90daa1cdc370863314a92c7620f865895a7196c569841f0dc10e8e1d1845b0da2134a58dc06104992c6626785268a0314042934b178c4e233a58ac34f06a21a2a588c7370d8e1b5438e8b0790d20d9a3a5c41509a2196c1f184608e8f105426885248da3116c1f0845c89a71b443a384d28a1b0e8c36f86e50e821d3428684371216116c1f084d28a5b016c0a280b7016a0504560809310462b9c2e2865b049e196412885e90c6e14b239ac6c90e0d14b60ec8adf0e6a1d2c3aa852d0d9200a423083e70c151d2e383874b160e08a239ac1d90876043c22e866b0452156c39a8706961f1aec35c88c8960f0c844f986b3160b0e8c2864adf868e0d0c22e48a18d2a173456f47438c4e1a343554315862a03cc57388230e86016c560814111420c8408786b307460b9454381ef03ea27cc364874b0a19228641a86bb10851d0e3a188238e0a2bc409f474395ce2c2c1728a8703de07d40fb8aa50c7e20d435c88491612208c4e4873a874710e4259845a862b0c5434683a28b07140c08e43a3961603cc1728ae7150e07bc0fa81f710ba1aec35c88c5119e2c4c5608b09104627244504315862a0e8a05dc1b30175160621c84cf097313fc25c43a385ce03cc17281ef03ea07dc5438ae7074618fc049809100b605040a280b5016e1db4335845b08ba16041f085c9073e093c2c182290e0e1d0c39a83c109a51db621b843b0e7b25cc08e45818cd6116c22e83e106ce1c74390874509a60f04259873d0d5e16cc2c0824e8c7f2b9c5438b0b0c7e272409f8af10e760c8c58486b30d6219043b680d1896e0342578c19515e11cee36f86e10e3a1b2421d845b08ba0f841b3463f950e2c2c38281b70dfa1bfc38083230d9a1ac421d86410c7e1cec3354705831a063c35946fd8dfa06da1d1c0f315ce2a1c17281f703ea07bc5858b1315ee2b041d189c9027e2c1c1918b090d6219043b680d181a21b2a1d1c0f315822c4c57382e503ee07d40f781ed05ce2c2c1d18ae106461ac458286410d72217c40d87e310ba172c3824ae195ee2a1c36f80990dc22c1c38a870b0d92172403082bd0876093c335845b045213442a08756874703cc5608b13150e0b940fb81f503de07b45858b0907462b844114b0b880a100c3574a87868e2a1a570c04313521e52411caf70dc21b2421d845b09a2147c3ab86330d5d0e8e1c988a11046146c355895f0cfe1a0433b869d06a615c448584610b9a0e8c28f8ae10d5e18dc45f4315862a2c2a05dc05b0572107c05d4b0b81e60b9423b89c903da07bc0fa81f700b62c2c58886bb1036217458788509617146c2578b1316162c2458a86b910361f8c42e85d70e092c564188b0f119d))) (q (q (ReplayFast.packedGroup 6 0x100c56a4bbd880a2ef2556c3ff1559086e022821a96db010c5b6450b8806142a561c4031585310e19a8c6892470c344914b7988062de260ac68d18b12ede0088c1486cb0d0c1b249a3801a2eda21fc347087d1db6021876c862b090c18a492d986224b24c9c993134527762e789dc975b0c3462749ef856e2eb22d1c5a313dd2dee3468b7a92bf1a344af4a818c2e2a0260ec2cb183925ee348897a85f319f417c4c2b8bb630aa612c5db1849274e34c89d293b7151c4ed49418d1a2502577c54715dd28ce30e8a3292e3011c4b84ab9964a2ae24ebc69913ad191634c8c428ba317443224beb8c362faa576c68d15d92c9630c8b24964718545914b1f962e2c7a554c8251551022e1f9808a8f27013c3c94391809e0e421c7c04f071d2a061018a8098d7059c0bc831904e60a2a08ec43908761b5408e4c6986720a841808adb83ce08f208ec72b0e6e0e1408e45a78a76169c56d4c678cda19e41f84c65818201ea631c36f08e531861ae81fb0ac12e5e1f4842e8b5b06ac2608514890316b41c18b970901317e33c866d0ae1317611986971709316e16a8c1098a3189c1474a8b85aa2a2a60ec2051515248e2ea869704660e2c491859b05aa0b1462843a789260e9c246406f80de29d2491c2330baa30744914b798a0613fc5bc49938bb6264a60ec6870cf208cc2ea8c1c92f70dbc2ed897a9433041450c4c5986f215dc4af854909ba13bc0074b858b9e2e1262bc3530731315618d894c98a714e433488ef0ae9225e0f9889685f31a2417c849298a31a1c6264c4f925208bc1628c4f005e09a21c6c04f0719313e04e80791251313651e8a790155312e061807904d931262818ba2988f153c1168596988b0df423a4c43889a04b42494c4188360e820d3c307034e0c0a61fc1ab092530f601d837a987725ac2494c39821628d261bc03104cd30d616f8132986711cc23883ef06f930c6025804d060d30be134802f04dd30b610282708e670b743994b4f969e1202615c06f06e60eda614c0810305303e06d8c0e983b3074181826f00ea28f2613c63716d11bb622d84590ece03d407683670dda0462612c06f041209c2611c62f0b31308616e82df0ee9307e1908a88983b0124026826e9837295437085070d65306629d85a30abd305616f8a3d182a02aa60bc53b0b46162260ac12b0609304e03b8270982301d41384c0f834204ca606c2dd046e0c1a605c07b02c500b60af802d02c53026006823c980f0b741a64a9f8016005410840c384d2030c13649d785be275a4eec547041208041a6859a92631fac54f430192620c02375c1990dd5167634a85d5071616721fcc3f913b92f365e682f0980b07dc601c0e905c9117622e8c018cd2157244bc55b112e10e422e4bff883214925a6c53d16992ff6340847497f718dc2c4430986260b541628a3d015604941844bf9824224525fbc1290d32126448149818d2e26025fac47117e7039c1724365944a1c741b2493d862224f25f8c311024a058a5f7c7090da52fb60f986cc97d7172c5f4c54717cf1a342b7462189ea18843554613851e0a14309827c97c7071c5f146458c8a153454b4be58c8a15342cb4be3837602aa5f0c18102fe0fdc0464bdf816202cc32d4bdd899a008a5b8c38b16e1258e348896297b702cc057852897b32d3c23e4bd781de03a43644bd5813a01e25e9c1b102852f461c18482979f06cc0a1421b8436085c4744bcd848e05025e5c59b042a0bb25e4c67b08e52f1e18d8bc5835e0cfa5e1c10b060d2f060fb85628b7716ec0fb824a977f0d4c23a4bad8b5e2eb25dec63b0c6624125ddc02d007209b25dcc4190b5a25825dbc205010e0a3c5dac2850beb17d413e4bb3842a16325d8c41112092ebe02f841d17512eb631c86589757033408c4ba98b5a0e0c1cf4ba78b4618dc4f64a9b8b462a6a4f7c63713dd2e9616e8697046e0c2a330c6610d552dee355867f0ae128b62e18359145a07cc4dd866908722dea5d1c4190a5104c62478489035203540984ba1804205125cfc48b091e287434481ab14f12e365c6856e973b10dc23e4b018c022c025cdc44508d92e661ab8398972f19a42c34b958a9a1a2a5c9c10308e62e460188160971f1374238497986e225e2556c41f155916a60fb85a895bb133c2688adc971b00f41bd4b8b8706161a2e3c4190b8e19625c4c3ef0af12e1e101820b07a52e162a3859a9707042c27d8884928317644a04b818de6046a5bfc4370876162c364872507090b660fd82e4858f0b641634b7d8ca20e625bdc8970ab92de61c287270e611ba62c48587043a1ba25bbc60111cd1ba6374838496eb066c0984b7388e200ec1be4981861e28f418183050472260221fc43d087e239a5b8c6990252240a5b7c2dd05be0d2a5b6c115022223a25b5c5030a492da628186ae8e7311f439c86ae96cf0abc11d4b658aba19a422c4b63825a113449d4b61864225325afc32111c12d7631786ae91e30b3c4784b5b887611723b3c18b032a149a387c70f0ece190a5acc29d052e092a5abc5590cd52d5629e855c96a7224c460899b11a5243e089890e96a326a40c589c8969f19a42c54b4d8e6214fc36645938eae29542c9890496971a5c2a782370b2d2cbe597833e96930d8c0fc89ce968f0c843584b4586420c625a1c7170579181e3038b4187861d8a59fc6330d61) (ReplayFast.packedGroup 6 0xc84647896515120854359810b114e0f941e244078daa1caa141c407050620f44548321104a1f344f982ef1136042c1f28a89114d209604f87eb104a28660e188da880f0a0c41e83cf842a323a141c8ad013e22a4204840708160c343998ad7114e18dc14186830d020c0c57e8215182e228c1e78bd70c8a12243a887eb18561aec257837914310a0e45488ad013e0c3456b88a70c6e16ac3998409080e102c1418215182e16242c688a30a7219a43468afd079e1f345eb864505f21d44182868b1856042c2228887113203cc4dd8c03872e05025ebc3c511590f3e45683c50812102c09482f918d90a0e454809f061a2b5c45386370b561ccc20480a9079e101c181827d05be1d445eb88a31856082444388a9115a300c15a865908320a0a601c09f061a0c040858267067e014403581af02861f325ebc09f0a7620941648205193200ac1334ad7813e1024206823306061a1c2cf4a0b81d203bc36a4809813e102420685470b9e165204fc09f101121b604f8809046621b236ec0af07411a961c1847c87cb1024205840d1415027e04f883d10aa22b41908cb70d660f1644d85030505027e42a88ad079a0f3c1e2809f0d061a0433b83e5061e1b7444d8cc9113e253418d83050606048410a8395114e209411b86a512611b76204840b19790f96456809f115219bc33f88550486193c1e680a7079e0f143e68b0907ca24c441286bb113e2c4c36e817515ae075c5eb82e503da07dc45186270aee15c41a98c0319060dbc2f182371971300e26684f308c222625ebc8a910ce1e641fe80e701e603bc07488990d9a13cc369818500fa02ea56bc8a9162620941e283cd079e24c458486770d0619fc433879908120ff420687510d4a007410a859f114e2a2410c831b0616042c5e78bd70da6091c376cc030d991b7644f88a90f9a19dc340866f0cfe1024205840d0196191444d8b690c6e229c2ca86dd01ce03cc44c84f308e211d41d684ac8dbb219c3cc83fd18320b921f2c3e5114e027c65c8237042a22a445687cd161219dc340866f0d0621543cc840907fa0f341e7840b078a24c441286bb113e2c4c35286451136140c4a6831b060a042c06a8bcf090625a436988990e4e13cc2388387072612b2352c3cf015209f445485c5079a029c0ba8751010e1b740f680390496061415a86a511d51b76454828d050a189c15a85bb11450f9645488ad013e1f342e286770d021a0c121864f08120f3405480a7079e102c1e2857b0c6e2a2418d83050606085411e8589182e00540f08669114604cc2448931104a32b43138b7b12be0eb42f1409f813e1a5c4538699113621544568395915218dc5b482838d76227a04fc2e710aa22b412183cd079e0f141f287cd061e24c435d81c3113e2c4c66580e7104a027c44d894d06360cfc1ca88990d1e13cc3558283030d0e5645485c516d218cc31b850310ce0ff407a84370e8e25a43358bab072a1bd456b43958a0625a421b8a4f178e0e5415a86dd0dda1564128409f88120f34053809f081619140948cc502ea056c24f817f005601ea665c4090816209417281f711461d0c26684f31132277c22d889b086a32f2664c85519871aec45643e591522c241738855115a219c3cc83fd079a0f3c1e28931104a1aec44f8b1307ca13cc6568899087626dc0798c1998e22b0436943e591521714433879907fa1d0c45181f7180a0b9407980ef11321a3c6618bc103e230641b286cd07ca02ec3694cc7861e070c19f4bef97de08a2662c409081629ca661c5ff0d5622b211dcc710e61079e0f3823a9983042c2414cbf83ee09424e5c121060d1b6e34c89ca80cb019436d86d2997b04a42494c7b840a31ea65dc20500660a3a65cc409081a19fc33b859e996f1024205840d11c20bb417788a7042a042c50548a990aa22a435c88ac978f140c4a68bc70a4d32d60fb824c99671a6447b4cb1821e0bc2505c695141532be27a84e1003132b626684f314b22262655c2b10c9532a65428814994f22cc07987d4994b07dc4664ca38d2e08dc5d2814b0605328640585bf1165327e1ac883a91bf10dc46f4a7b974e2bf41c08a7a945f28bc35942a5854a192264ecb3701da1b2264dc3c30ec6182a4b9c0f501da25cc5d54c9985160a142ff81ed0abd29ae5358814992f080c1468c938c2e324a64ac62b0c320062649c6290031283602f8a0c97af2f3c0a08bd70dc132460c08185017e0232647c32105d93236313869d0d55322e3428673088e15dc2b885db06f5225e07982d9112e0b92075c0eb1561322615c82b71585321e328863b0a5614940d98ac2990b13fc35786510a49320e19d802299032ff43554c198b8a018455e824d1832158c0f882b706ba31fe3648707045131f62de835908b931ee043828e98f31acc14f86ae98ef07b45ac4c758d72212a455c5770ae20fbc455460f8c1e15c203fc1c700fe061a639cb1507a60f4434f4c7183ea07bc3664c6f8c3a183c3d046dd8a0611f45ed838700ca1b743954c6d861e0c12634c08903052c0e10a8b0298b316dc32c4403950e100a5e7c05b179d0e8e56f83a296ff0d1c5bf4c4f80ba28325bcc34516f11db61a3876c96630134027859890db102420685988807100c4364b1186862c4239dcadf0e75164e585859295072cc4541450d880614321d1c40307452dfe3348b7e95ab)) (q (ReplayFast.packedGroup 6 0x15fc335415990b61ffc3c5884d10a61a640948499093e215c1c788511596217440d81a30d061a0434d869d02b2124c557896b09ea31a20d1c49f071e126442b81290d321d0c27084f5155e068c34482df05ba124c3ba896b0a2a03fc04381b902fd068e2a48743099a189c34681290d3205643458435089a116422d835301ce15dc22982030502068a593c68d0d56186c36148ef857a20a23b2c043008e120a38bc04919a51bfe30d85d70ae117be3138ae08347068c25f830b014a08f20d1c4bf034605fa229c6150ade17f432f86c2857b140c4b440018fc6216c0008311057a02a60548858857b0c44119812913ae33b456e8775001203fc035815b0546099c102881a836b033407b40a98a0608cc34b894d0d5e0c6c31783030d0e1e4a000c85b0ffe1e2c429857b0002215c24c84a5071a216442885030b9202a45d18527077e14a420d8b6918f206d458986d6836b1d243b784d50782190a054c85b10b2140c3c588530d2e04dc5b48c790c5e02a45898a60815302d402f8251049e07dc10a885d0a8e167a049c64f164d000642d87ff109a214c2bd82e7026e00040498393093e21642818acf12d20e1c392872b173a1bd45b4894d0bd6064c548811881271ffc42d878b109a214c42885c915962174054809300be106c1d083531a0e218a054cb1310b5024e42d87ff10a21724426878b10a62b2c42e8547089e12a423c80010af6218c346881b0c4e024c36b86d30dc202644b887650dee1c5c05481ed05c631c42bb843b11dd02a62e482e501da03d436680a904960af420c89d908ae0e62054c1db03ba19ac21c845302d6149c29589d906322b5405486ad0bdd024e584832310c21ac463b89da8003216c2bd82e7026e024c1c9849f10b2140c21b8acf12d20e1c0c587250e561c7c37a8bab02321b44485800113fa0d9a049c44f10b615ec17384a910a211e42e481b5012602d402f8a0d0a5a343c12741b590b621442e4884d0f16214c565885d089e12a423c857b10c62c4c0da86ff0e021c9c3728389161231e4430852118ae2faa687c22907121ca6394870a973b149c1df84cf0ead2b3e2818b9c880310045674d0d8086011c51a87a29a0b1d0c68383ef1a09342e3558d098c461b0a606c51509252b7634b8c0c959707dc1ac856114ce2b2c29e853f15b9299e1ac8a671399341e5f586c29a0b2fac30d837b007a276a681cc790e5e1aba67fc15119fd340607c80ff0ee505660ac8cff83821faa67ec44d025a03944b586448ea30b7c226812d0ea203925cac69b172933562a78cd499f700bc01e83b699f304a43ed4cb7825212645fb8b930699264e33a86870466264c65b4cf789de336a67ac12909322fdc0168c0699b7003c00c8cda92ab25543f14cf38c4e206a678c0c50ccd2fbe0228bee99df06bc4ec492b861e337c11c892a992f0b7c64b4cd1862208cc6688b85180e0c1a676c31104660c02675c233061133a604084be99cf08cc184826e99cb0dec04483ef030d338e1bc820b10c93386249869d0a29337e0e581bd0155250e34682071285337624c895499b7005c3bc4cd9801e005c00c876099af189c2bb4cd5846e166a0e9c09d03a5334e03980aa99a301ac188823306020c1c6628bbb0546056a4c9c5cf1325333e035802d02c20a8c01c8266999b1a7460a4c23842a0e0461147938b3e1e4c2cb4ccb802200240098774999318542bb4cc58d0e08cc2cd8c2f180d330e27987e2997b13bc6304cb99972233c2de88929973170c2db888e996f08cc6038b84995f113c1418394995b0d4c1094c99845e02aa64bc44d0d15301e16f8c06992b0e241cc40838106061a649c00f002e00643b94c61802e003c00c87a8989b133418a4c4b8b9216fc4474c2b801e083260ccc75109130561bc837517c70f5c5ebc01700320d2a5dbc0170032003c3b84b9f8a961a2a59ec37108dd2c9e4308611164d2cbe2e485c511252b5e025804d0601294e45884ed0fd928f60c98142945b151c1038574943b08544f8c31b060126062778aae9293294c3fd44638d0a118c2bb48ed840e151c4764409888a102204fc09f195d248e04f8922924f027c493492d813e3252456c09f192522a604f8c96914f027c59746eb813e1baa451c09f18290c2604f8308913f027c5db489b813e313244cc09f173d221e04f8be290db027c4c042c7813e0b1a433c09f1679003e04f800e802f027c00b4855813e27c200cc09f003120f604f8a3c8547027c1514809813e2522161c09f05851fae04f892c8f9b027c50e40ab813e02aa3ccc5470c3e258a25fc17f030e12fc0ba475192d61232306c03106f9130e2e784c28c0b11b401d847089bf027c4938335025e0c02261c54713ba264c625440d89861a2a205c33b066e0c12204c49710f90ff626686aa87cb0d4c4dd43dd87aa13741ca43cd963e20cc30f88d6878b0dbc23743bf8a4e0f74294439591721fe427884df0f410a0e27984dd09de24c2054c605077e1832053c3591375027e42a8283063622b404f88a910ce1e6420483fd079a02a4053840b081a0e5444d833115121a6432288a7101205d4436823307ca228c2d085d50b3e04a444385390a9e1f346308751145a1fac44c84f3020a0cdc0c0439599860a0c18d894d113d0a0e14188ad078a1a6434b889b072a229a412c10b06010f1641e88ad1152) (ReplayFast.packedGroup 6 0x138427a8aaf0a922504361495996f6176436146b58a060bb435a8b830b0a25625c1c50305da1ad45ce858510bd1e3e104878e945f081c62f4a13800220d23c7c2010f1d024e049885a837303ec0dc49918a062ffa44cca2f05dd1b065c186b281271f8c4c88a130d821a3c44c8681088e13cc34786ab01261b0a612caa915da20b220bcaad0c861cbc3b784170dad2d061ef8b4098470dcc2bc4c09977a1ac25d8c4370876046a558c0ed156106d610b81b4973b0bb45678c230d692646000883514261ffc19086b3000220d4281885909f6238442f8b9d132117ae0fc85ea973b2974450c10b05dd1bfe346838b0d2a17342a388a10ea21bfa5a0cb410c112d9e26e8cbc85d7010c02282ea9427216c0008a1309322b6642c8b61106929263478b2715da28fe340869d182a11d2519c03706f9284e509885a943b14fc29e8ad894271ffc5098001064220d2509c001106a284c24f894d10b1284e470885f0952264634a884d10a61e2c42b88510b922b2c42e88e110be151c17682150d6218bc2cb85cb0d852606203838692d70d245858b4c927b0d7c527891587ce158a3a8c59b0b2a07845b34661816a19822f7cad5073117ae1b18560865f20b41ac88208383161435a419d889a30ec07240c1986600f423940a98d1a17ba000c85b0002218a03dc91502060d32000c07b062200043c680c10ea202a2060c07b0002217c0608859033a1f8a0dcc1030ee90676188850308a621440ce866d0cf6226442b8a490622140c229885100ee058c0e081b918aa30fa0cec077033a042c4b4847f10ae10d40cfc68f1131067618885eb126e058407f87748183217c18880010d32067c060838f06221a64094800100ee058c0ce8215033e0e041978a3f10b922ae11986970b9e277449e475184661a5c1888129033e275c6768937199e0d32060c311018203e43a848998202284a0cec19d06010cbe18880770252058c197819d062201dc0948163060a0c043448bd9045e12344c88c248ea30c4409480c1033e24dc07f834c865f0284051832f15ad17ae09080f902c1114e2d8838308a515fe2a485fc88a7330450e42cb88520eea0cfc129113101ee03d885a823313744c0407b800201ec431881b0fc60404684890280f71ffc03d87e310ae206c589886310be1a5c3c5884d10a604dc08c88590a0610dc23e8b69176231e433583810c5e134426785390bd6167c2ca8d03120a08542d082b917b6093a08cc697000204a408c84fb0d66067c18d80ff01f22e943ba411990ae1e2c4268853091a2974339868110a204642e48acb10b9067e34b80010ea204a43c58853026e2ec435984cd06362e943ba8087030e06140dc896b02ea131c24641199a0a1b0a03dc85b0af6046403d88590fc60404229885680f704643ff807b0af6000434c812911320e3c0948001026e1f8c08080f910c60b2c42b4119909a214c03d857b00020b9c0608859033e140c09b8b13159e25a45b4857f021618f4548815f023206bc5ce86ee81831a640948899018205841c7806d180d030634c812902c2057c06087ea80f701ec42b88ab00f6067e42b819f10c52756281847e833f206c2bd80010d1e067c42c850315fa218431187e312071a3c279895b0d55067e094819e915704043f1419f8d32240c222838f091a11c423984bb074a14540cf815c8cc302e429446218d22318a0a5c2830fd901ee2bd8001026e113c03d80e702961ffc431881b05ca1f8c0f681f701fe03e4229885d0eea216434686270a960b2c2b8838f0bc62754455866080f701ec0858129057a216203dc8630fc61ffc2bd8001026e114c42c86990ea201ec165c699103616cc3c68a3309f6123424586850ce610d4340844b070219ac165853b10c2217431086ff170e2aba519c81b0f1621344298afd0d5e2ec4430863d099a134426786c70ebe18242d4885d0d1a32345938aed0cfe28cc5574b1989fe2c625ecc689180e274a51fc53b0b4a162a3e6c68d0ae916b64b5851509760602165c6370d32163410a8a890d5e0c6c27d8a3f061501ee0948699071e274c3e6848b0d12029404d81b90b5a05741858c0900f5074e0ff8267057e0b2c055419d833a074c1974bd1801201ac66982bf040a24be11782668003000442d415981fe03e43d4400182b20c44000878d125e13ec28188590d3204a424f8937071e124c3228689069e30c43f1492f8002217c497810b025221645ec8857094a2f444284bd992d22162497c92f0fc5287623e86690d6628742c5492f8002217c0ac8311125e215c24c84a510b221442d88383129a0c6c180821517b124be0ac8311089e33f442c84a900ee253418d892f060208bc3c68cd30eea03e464c4cfd82b20c4434c89370d660c6c56b8301060a08bc16f87750fc6334e03580ff193331a40ad81b9015531de1c1839c8fcf0d3c3f34c6980e207040ad4c3181fe30c261fcad719320c02618c1290d320c446188305060e33fc67e822b055a056c0358071069e30fc0554c578c3e0b0c1474adb854e2b6a5d8cc790a4e149438280b714c12eae5ed825090df0d141a3886f0a0611f20acc8630fc6216c3ff800110be16cc3c5884d10a6056442c850308a6215c25281010d1e13cc428838316d2120c27e847d141a18f4320843508ea25341a9819317620e62229c85b10be068e21b8acf16d2)))) (q (q (ReplayFast.packedGroup 6 0x1a3433f86810d362ca408c862508ea270c2bb4d5b8456074a6acc69d02e9299e1ac85bd139e03b407a845714cd04ce0cd8132993707840f28302863f196432d85e91935065618f819505dd0b2e2eb82ca9aaf073466f8000947b063451e4d5587c2157261dc61718750b4e16f82d29a83039c5df461d982a18724fbc9f717452fb60fd8bec941303cc504445789a2133c22b8d4083bb07740ec855e9aa719cc336804f1573124c3d240bf830a02fc0c04611964a2ae430888309aa303cc44b845c9a9f0d8c4734d4d886a124a591c493074e0e3a559cb23156618444674d4b80ea0eda6a4cc3119a30f5c6684d478872116a668c01719a113ae3fc84eb119533062688cc08f9706343e54d459a8a19aa0f4c1e90d1535160ee82f086c303c41b04d43816211da6a0cb4d0ac134fe28686b29a7b1ac4359829d0a19340e1f98d02971b2e342b84d3b800a089a53fc3590b7a29fc69cc2e308b934de00880090ef1088e17682ef044608844ff4be38c0a11b41b58be29a6b00bc1064d3388d22b66340869b0d3a2b62698c8ff099534be15384748c3b18742b74d2d8a82161a695c4ff02d534a610a8a9a9a3f347c2384d27820a061a692c04700820e7a691c0fd020a1ea2360c6c112c93486153846e9a3f11b430280fd0695347615381868c1f15243074b3d82062cf2637c5470b96276c2b78c6f1a3700f41a54ad9982a11b202cc05915b1346607e81050ef124b649686aa986701dc0358c329a2300c40b24cfd808e01142c54cf9815e0942673ccf91185247e34b823306150d261a18349123e21da668c00f00322c520c5c18b05dd0d861b08460993b06441774c8d8c66344222fc35f0c06117a643c5cf1a31047621b811c990703d464e4b418d2e2d0253fc5bd14fd2f4e34b8cd09403175450040a9840602a25cec68d19192b2e3198c868b8301045ce44178b822b2a202c405082d2d061868ce695af090c6414115822a2f4a433cad710cd0ffe1ff8b40969b0d245a64cb7888a32da668c5cf19a1137e19c84de98af002462b4cd38012334a0e9c01303a533ae34b8cea998b19f46624a01893e2802645c3c9191504ae16f812a8f9b151c3e64401808e10024bcc4a512f12dc624b8b70932719f44c944638ce6118a476c5cb11d928b62e78a2c99470b7465147998b961e62646c4e11919335634c8cfc96cf13945b3496d8d1a25b2637c69719a90f362aa83cc87bb113c1ee4a338c3631ba153c3f31465079e15381e69a33151c4a14d178b8a1ef268acc25105a256634689589a27012c09780aa933b1a644ce4d118eae1c1c113474f8e9e089a687c0170ee134263128aa89a0f1a6c34e89308c7f18ac571452d8a5a18fa608c1db044d0b1e2ee82c7180208bc134412b825605b40724c018bba0b1c60880aa82e705cc072445f9802117a209c4130a1534160388164960708f41804345868a0d242c349e18d2e27820becc8f16061ac204fc17d09c2027c496827b0519340e01b837a98af082c62b4cfd889a04b42464cf380c21724128474f8e9e1c2a5c1c2ab11d52d6e030888c92b313d45c1439b87360e842d8838890a71a8c18a472f8bd21cba375c05f04a1160e2c18862847703cc57b80eb0475160e67e8b5b0002216c42b87c301e61e2c42688530fc60c84191832510361bac3ff895910ba07cc0fd8cff0d921bbc37081b3028a160c09f46eb8f86215c42d80f315ee1e2c426885303de07d456086eb0dc203ac3644cc98c562aba5c1c6250d552d6e42d8857000233f46798cc90f8603cc57b886103da1e2c42686eb0ffe2c4c359881b123a147c3118b83050e051442e8273004207cc67f86cb06311bae42d88570fc6134426681ed03ee2d6c42e881b0d1a1baa664c0010f86216c079886103da1e2c426845b08c203ac1a980290d621acc2838d030ffe206c48e862317060a1c42e827303e60c6436686f91991340e3c5884d10a607dc5608c7110ba1b4c5f5864110bd33fe5488559012d1bae3c686ab0d3a1a6c557808913ce26c4150827d002a003408381870dd606125bdc62716f533ce32786c296b717fc3c5884d10a62d6c679885c99fb215c00089b70f852f6e5ed8142999f110c3354cc9887210ec0b54cc186be118265ec4d1082a14aa64ccaf711cd318e27a84e119b530ee2a48570986313d460dc62b0d552e7601080f303ee016c03081ef0e75160e2c18bda971f13fc3594b73868e0d0c43589bb0f8924561f0891496b716fc0fb82e50ac6157c0138b4d180a03b43e74ad980be086a50ec1ff045a09aa000c00110b525b62a48cc88003000443146dd8dba14a24aac68f088e2e3a048c5bd12d90006000809115b11f362e787cc8123024424c895494271b5437349ed9092309c42046b596e62e6a048c86310ae284c35a8321012125be2d289ec812716f45334091929a0bbc08582ed012604dc42c881b12de206c3c5884d10a61f8c4ac885d159e0244076843b012e2d5c172496f842a07641108a1d10be21442ea896e959f03d416c46b590ae206c509809316b612a442c8acf06421ad25adc78b109a214c049813708f2127c4288a1d170621741ac81f303f6025c0488964812f03b45ad40918d9e1b24379811b012e024460d4b8392b21f8a50ec78b109a214c17280f501da1f8c4ac885d0b7a0d645338a1d0ac12566313820712b2) (q (ReplayFast.packedGroup 6 0x33ec6b7815c8bf735ec46985c50c3206742668ab1114a21ec146828f04f617ec15a8771003a2c0c12582510436107c057852a96070b8c65284610d1a2caa04fc0e701fe0b943b881ed013d047e0b6811e847f18640ce84cd1562229443d87b110aa0a3c14581ed04f20b9405580f5015a2c4c10d8c8e82f3117c3eb87f51432204c0e1819d099a35ec46988a50f621ebc0bc8087010232643b88b03108e08fc18e811f10aa02ac13c8b7b0565047e0c4811f035a13ec2938525083e2982581ca19061e331c09082c11605326630c855104f617f45bd8847198e0b043254b7b8c5e2d1a46ccb551ae5117e0ce84cd1af6234c452887b0f5e235446c845f116a26dc23081ed06a61fd427084f5176e179c4b68c991199117e0ce845f11a92dde105857696ab13d43fa4953883e0ae432d48d981e622d422fc4f30fe90c7e4878ac1063a25c454e419d91aa117c45a868f12a635ec5bd88d90fea233418f819d16aa0d4c109883908ea19ec340882f12071a3c6a4861911f1067634787f5063e35ec28d85ff105e240c47c86c30d061a0433b8d730d3a11d4044836b030e06141c781c3037605d44d5819d09592d566bd88d3114a21ec3d78bc10ac62d542ae881303f607cc334882f16ee10641d0865b0caa02c414b8ac317461c144724b778a3621ec3d7889112a222fc281894d13020c6c3eb8a190001254e22f88b51af6234c5bd88d90fea233418f88a50f5e0f6420a86030cb6195414b8953122a0f8446a8ca51ae620bc47c8619176e255458988e5016219841d085031122125c45f495396f623346bd88d30c06236420a865b0caa0a5c22f88b50fea0c7c292852b031e02d428188bf12e2111446a868f12a611d424b83530732224222fcd7b11a62dec46c88cd1ae22ddc268845e96ef2dec4668d7b11b2234c6b882e503e607ec57b88a510f61ebc6a1845d012e2dda6a1c7f5089e146c2c18b7b119a32944098d7b11b20c7c46988a510f61ebc1ac855b0ab222443358d43086e1f5c6be88be9a872c245898a911a9e2b4c0d98d429afb070c1898077093e05926b8cd7b16f6233446c87f5089e146c2c1831f114a1ebc07980ed01ea1f5c0e1818102ce16041718a4b08ae11641af8b4d0cd5353e3698d4f12092dee5bd88d499af081c66b4c8d99be05444994b7b8fea2dec45a831f105e2ff65768691173a1d0c60a8bfc96f7217c3fa831f105e23545768627173a2edc044818703860cf43eb89b913611b9e0c0833f0342249a28fc077062609c218fcd7b11a60c7c2e28813105e236410385a116f6235218fc6e7116a039c6bd88d315ee20bc28d88a510f61ebc2c18b131afa140c45f851f197a35fc3fa831f119a0b9465281f3102635c44238d830fae286418d8b09191e32343584d83828a225c32d865501622ef26b8c81301ce2bdc6bd88d3114a21ec3d7830d161235c43eb8145112e2b4c6c0c0b111c935c609480f901fe1a646b8431f91aa229443d85550e86189c18f8d73056a27044d84d7f8dce35ec46988b51626147c65e8d7d01ce2bdc452887b0f5e106420f851d08c22ac45848aad0da61c846a7836700520b926a7cbed15f1147e6a781b3026e1b9c45a8d7b11a6039c6be851f08c214840d78b1315ee229443d87af062a2c244728ad30cb20f8c5654d4f8dce22d46bd88d301ce35f428f846106a62ac42908b1315ee20bc452887b0f5e1f5c3fa80ff01f21dc458481d714c2235405a80a915a6196446685e907c6353a6becb130dce146c2c188b501ce35ec4698af7105e229443d87af0e8e35fc0d78d7d0366107c33087d7063e27f440986b30636236a6bfcd7b11a61b9c45a87471626039c57b887b0f5e14a420f8d7d977a1aba687cbed0e6128ee11382ec8e7f127c51d42b7856e171a373c6e70fae04043fa46e7889e039c3fa88d5105e0b9408280fd0ee21b9c4098ca515da2e7460a80a88dcf35ec4698b0903ae0b940f6882f11aa1fd442f887b0f5e090c68788470642323c4b2890716c21ac4113810f09fe18cc383870d0dce1b2433581fb0e7d343e16487b11a1e08ac186895704d201442ef814500ea06bc41e833e9af7217c35c88d49af3111424c847091f31a3c47c4d7786a625b26bac5d712c535ce34e869b176d35c649b8770976b21540558081176a23c2387c2170e1e09d2693c0871a4d35be24f83909adb2bb41bc8213001d343e10382c9061a1ec43138b9d18f626c44538287110e09e413b8d0e915b22b4570498188fe11f408889809aa306cc02d852b01720942136c0770baa09b264cc5b701e626dc0fd81f31aa20d7c5588c98937f151c4df407b80ee1264188869902522fdc49b807b02c1260e4c180009847176c61149e9898a27a26b5c0f901fe039c4fe875c9ad3174c66289e09acf0adc15c86e49acb1134091848e981700b46054a158cda28525bac14701aa2dd26b1c68919a12f5e1b8836b17ad083e10781e10f25358616e81ea890b121440d4d5f87ae0064007801706960d3c23648e98cf6334231cc639043a1632379c21f05e223840c986e50de616d407980f501da23a408d85431715357615c824e91d3087c47082f1019a064c4744d2d86421b02664c5ff18f5121630c8cc886b712141c640f181e20d6a66dc91d18f5120e2818482995b17fc30c8bc1195a336a67bc4dd19ed18c63188d2c8233) (ReplayFast.packedGroup 6 0x24ec04f42398472027a118c231013d08b6116809e846f08dc04f438b8716027a2a3c591013d14862a7809e846708cc04f451d8b1e027a243c695013d11962e9809e88bf173c04f445b8baa027a22ac697013d103e2e6809e848315ec120423d8af608f21cdc59f013d0e462cc809e871f165c04f42238b36027a0e0c595013d055e2bd8646827b15ec32541098af6154a059c54d013d028e2a3809e814315ec1c8404f8af61932026c57b0bbd012e2bd838e8093238c04f403f8b96027a009c57b0bc50026004878d0d761ee2008c355073500263dc8ccb00120044009876b03821df405981090f521e443cd803f027a1e9424f879700920c4c3c084170f5a012c0f682e50d7211543c8879b007e1ed418e804d013e18dc4c6805f0de5013622a804f009a2dec531404b8166042424f87970026004400481c10efa1e443cd803f0f5201241898781082e1eb40ab81c30d721e143468ce50c4e15e42bb85470bc5012605981c30092012c0ad80e705ca07b405082230f09028605980e705ca07b4084849f0026004400481c10efa0284027804b1ad6028c3d684cd09c213d43ad862708b614541bd8a8d1a990ede12580b10499088e02680491225070608480b309321e9409ec013001200443d48b6108a902ce3d787a5002634dc084800900221ea409e81c10efa12bc0798477027e0b9401085fb08be13ec0798455009e01243c8879b009614ac52c8461081e02cc21a866906a625741db809f0b42088c35682e90b11117e3dc845501e604fc2fd811315ee1e3402680490f221e6c01f801300120044268851d0eb61ae43da8ac708ca360c3c089190f5907063d787a50212125c3cb8445027a004c00480110f521ee422f85ff03821ed4311878488bf1a3c3d787a5088a004c004801108be13cc3b5445f8142013c02586ab0cee33820e0c04f00962e8c27d84930d2a2ee404f413d802634dc3b88139001200443d4876b0f1a06c40d981af08aa0424026804905ca07b409e877d095e041c0e082ed10261e0442384550f221e6c2ea85db013e1eb45678222838311540098d3705ca043c3d787a50f3600fc17481c108be0c9c3694465809a16dc2d587ad13361ec222fc5a103da01340248791007e31c45f687810f5a09ac4cd82d708c9070622a82e50f5e1e9402687910f3600fc0e083270f621b4c4cd845e83830e4c0f6845501421e443cd803f009616b41938d530dae1b4c3958c7117da0e143c087ad0b16176c629413d88aa004c69b877102720b9409e800900221ea43d787a50212013c0258445092e1e5c24384930d2a027c2d88321036611543c8879b05da088c01483a1073a14840e044878f5e1e9408484970f2e11540098d370ee204e417281ed027a043c00480110f521e340d9804d0092121c3fa82ed10261e04417884784d60b243c2482f88aa0bb40ec87910f3600fc2d0882f0f5a0b6411186d50f621cac2e98389133e1ed2417c5a108aa013c02687910f362e1404f822300520e842ec84190f69204e22a87910f3607d450747f586421152394c3870e52089a3d7c0131a6e042423c84ad0026002400887af0f511f5e0d98bda8f5f0e4c22a811713e6120c193832905e22da42c2862f0f6210045988bcf0baa1e023c4c0ef05b11bee55681b30a5504260098455021234dc37d87a5022e1dc64b284548df7013c025848b09f617ee48384548bc32a5408b89d087af044c5754109802600240088049009617ec2f0815d02c6039c08482e50df613343dc80a306261dd2051c1ed0146004c00480111ad61eb43ad8aed173a189c13e89e707ad1bee00485fb0022012402585e102ba039c009877d026e1ea4027879b007e1bec4ef87a5091613ec29280b70e0a31e453045e18026004400485e10ed51bee027804b13be299429345fb80260024008876b0092004c004804b002204040ae85e183861dd2232c09f0b561ed222ac013002200243ba87b90f12119434c87a50026002400886bb0d721ea43da850308a9119666587b90f12013c026804b08ca0c1c180868706361ae43da8a890f62290c2cf44658d721ed422a84fb009e013400980090096004435d83330f520c2c28186891571117e5f687ac88ab013c026804b15fa1acc35787b1063618bc34b859f0d0e0c2a228c01904f9027e46a885f013e1aec463423f8ab21144335419d80ee04a439f893319bd05e6187833f056a2154092815b13ea0c0208fc46508d6059204fc8d5033a2d5442f845f0fae067446c87f509c22edc4178619013e0c6c08f8179059231ec3b880f9129a1acc63588bf09f635f42268123071e25f424941798fea067427988b51af6234c18d8619099a2ac42f388a510f61ebc40985c502f208fc2fe827316262c24359831909fe05ac55686f90df614ac63886e51ace33e211fc5390a922334652856105ca115433541799af632aa08fc6191af6154413d8cab0bf9027e0ce87f509c22edc417861908be1f5c42f88d91af61ec450c809f108e0c3c6638855058204943258301188617f42a8823c813f067446c8d7b11a6117c3eb885f0fea13845db84f3116a20bc0bc8a191026171430c81c3099a146c452887b0f621ebc18e823f01360624218811f013e05fc4d585fb03da2e1c17288cd0bc2105c4488b030ee2075c2a8827b190617f414586e10c5e0ad458e4b03805e))) (q (q (ReplayFast.packedGroup 6 0x22c634d88f90fe12276121868f16ce1aac34e8c61113a0b9407387f111b202240c38185067a06ec4f18a9f1ab122763478b670d561a740f681f7118a30544af488d8b8a17fc31386190c562314630874f83ee2f04286c35317e6084a285c23308aa1eb4024830700a22b921f2c8bf00e220f20acc8b11196216c35c8b0f0a161714415893d1086056417280e701e61f4c3f881c502f20c6c19a883d144e02043548c6b02fd056617188cb105607dc46286270d1a07b449e884310b6171412187f111e220f44ee888d07ca1f4c0e2830f198e05e415a885502b2093c092854b015208dc02881630ae20eb400943e590b62774465882b03ee2314313868d03ea07bc0f6893d026e143431b80a30e9e15dc578876d07c922364ee893d108620ac46581f7118a189c0f687f111e220f434685c513d61f4c2868637111a167c5ad450d8fa62c242e287a7113a1abc35883250b82357428649dd927a210c41588cb03ee231431381ed0fe223c441e868d161217143d38215048a091c4ee8325111a1abc32c89eb0fa611dc05b850c93d70c3c6638301024a2152446c62f0c6e1154051859f1119277654486b108aa028c2cf862f111b0e6c2bb888d070227aa49ec82b1612171446587a710e62d7c6478b470642241c10b8633032a22ec17289fd03da091c462868d0146189c2bb859f06a622341d0841d1a7d22ee07a80ed000e29dc18c474f905603cc4d4888d136e07b40fb88c50d1a189c2cf450b9196216c58788b1101e142c3a7884310b61f4c07988bb027e050405787050f4e227458486fc91770c3407987a7021624cc5848af10fe220ac44382c9067e0c6c41e80ad1a7d1d3e407850b0fa622c407988cb10b62c3c17288bb00a20504089811706422a2435886b305da18ec58281d90e9d22ee407850b11960f3c45887d301e60b940f6880f10b62c3c3d38873113a22ec1358c1f08be116c462888d112e31f245dc2c91055142e465885b161e142c31b88bb168e210a45dc85b11962c3c2858313116224f445d843713b6223403b89dd13e209bc2ed88c513eb14ec33549f18626279e19a892313c3049418049dd862624f445d89db111a18dc2d588cb042a2a6c2c488c50a72176c4a1882a93b718dc2d583831766083a49ec313001204a40258a8915fa0c6c27d86db05f20c02285c85b1162142c33e893d1086276c4ee8b7b0f61277610a89e093b7216c4ed821504620bb4493831b11b620aa4edc9dd00ee276c41549dd918a16dc33e868710b60c4c446882b06b2276c028839d0702088c13189f093b7216c164831304ce255c0f6820505ca1ea407380dd0fe207140ad493d86260b7416f82330f6a1ea40358267040a20aa285c9e713ba276c462885b062622c42858843127a09b4446835913e32c24483896510560654164826700a20e741d0847b083a25c249ec85b062607b417280e70fe207144b2810b02b6014403b888d06b229fc1d08651168d142e18988b10f4e21cc2e684550f6a02b4038830704ce042c09481ed11762c2457c893d0a1625a24f3c21504662786647884293bb16dc46289db90be20aa4e9c31110f52746188823304d926fe09280aa934b026c674499b822e25924caca450605064e04b80f51699019610f82f111c2064c4ca8cb5052a02c4032499985aa28da4c9c3930801262e22a830a833b1114243868a801300240ce4179801205e24c2c00919191b9e00486e692fb00245da495d8012355a4a7c00917ad25160048d2c9277002468d49358012347a360c0090d8124ae0048c00914b002445242c780120b1a3f3c0090fcd1ed600487b4924f002466f479980121e623c6c0090f191e16004878489bf002426f469580121a52491c009124d247e0048c72914f0024453430980120c2244dc0091135221e0048886923300245b7491380122e1a2e6c0090b9924360048b1490ab002442a434b80120d2a1a8c00906a10f4600483d09203002449a43d380120f4a1a7c009069d0f1e00483c6910b0024442483d801220f2151c0090545202600488088587002416148f380122432055c009015523b65ec8129061e00b2471c22d072123663478a3e8e7b010c39e48d5983220d2469c5070e0a149a466c4970911120634c89d30252127460644298bba10a46a5420f8c6e120408589f11511027e107809e918f26fc04f426d84da027a45fcd69013d15ee2bd8b2282fb05f404f48b5930a027a455c91f013d2296637809e9123311c04f487b93c2027a436cc5d013d217e643809e8f9b1f3404f4847943a027a417c8ab013d1d463a8809e8dff1bfc04f481396e2027a3facadd013d1ee65ca809e8f6b33ac04f47b19202027a3d7c993013d1eb6662809e8f4b23b404f479b99da027a3ccc92b013d1e5e4a2809e8f2728b404f47919402027a3c6cb41013d1e165e9809e8f031e4c04f47719946027a39cc57b15b51bce52e809e8d2f1e6404f44c38986027a34ac923013d19364ae809e8b3b167404f464b93ba027a323cbcb013d188e54b809e8bf72fa404f45e3974a027a2e8c5d1013d177e5f2809e8bab276c04f45d397d6027a2e7c739013d1736436809e8b972d8c04f45ad95de027a2cfc94f013d166e5a5809e8b332b4404f45978af623ca2caca63013d15ce2b9809e8b23262c04f458f9332027a2a9c9a5013d153e4cd809e8a9b) (ReplayFast.packedGroup 6 0x2c2458981a788320e641d0805f12e1029658580a505061a6c33f868d0d720a8431283f90aee15c41a9836d07de16842c181a70f0620c4410841916262c241cc83a1054a004c31b82431b021962152cb0b0f06117c3fd806100be25c45308c48834f168433b86830cfe0a3c14682b505922154167833d06720cd41528273135a004c01181a707360e340938c0b06b606b40b38b450cee19fc41d884905b710642a942a18d3a1a6c33f868d002e0064007834b136615da0b9c82b02e509960c281871356102a0b9c6770d0605ca052c69d0d3619fc3468265155e18941fc857707de206c34d87e3051e0a3400082db054209f400a80a484cb099433f89410d3a1a6c33b868d155e21843128577138a231c1bb885113d62a2418d89db0e66216416983c684cb19fc34e869b0d1a2abc312857104ca1f8c4d8881a940320fc60f88b693d7218460f88348f4f13bc23a42838d361a7460a867f0d1a0a0c4f585770f4e34224f5c68d0d361a7460a86810506270c23a49dd8d3a1a6c31289b38c4e2aa20a5c14b0d72004a0a5c9b30d361a7440186250cfe1a341b6857703da052a4d9c683136627742eb898d0b052776000801293671a6c34e8c1513661a7434d867f0d1a2f9c2ba86250c4e272e00c8c2a93671a6c14186830d1a160c35c8013131a2b6420484a513331f4461387d8931b1f3c40588b70c6e2d7c41f830f15122da418d86db115d052e34e869b0d021a340a58999131a269e4058b5f107d052e0a582831005052e27a814a933304dc34e869b0cee1a04341868d131a008c20582e50fda209c4d580e7030a0224401498d97e611d24bdc42707691036260840c898f131c264868a92c713d4431495d893a29ca35ac4450d69233620780a312c50eee1c588cc87730eec1dc83e9001d142e232850a831b0634530493d9616299a0c5c18d0315105e58584168c3b0f2430e43e586260f92024c313009124e62798bfc8c7316bc31c40c78bba031a42dc31310b51fc624f87f09057072c4cc4009861e00220eac4a103a91ea604e895c8d87176452f46bd894a2cf228dc4e514a5000635c80008953146c25444af8a3612ba0e8c51b03a113e628d84f889ef146c27b44ad8a3612b229bc51b0d8510ce28d84328863146c218442d8a3610b228ac51b0a29145e28d851682a314dc0a841cd839a05420dfc1bf02a1143e287815089b7136c0a844d989b2054226bc4d702a1073e0e78150892b12540a845358a6a054224ec49d02a1126e24d8150894f129c0a845318a620542212c42502a110ae21581508a6714cc0a84427884e0542288c51102a1138e271815089d313a40a8442388460542273c4e702a113b627681508d771af40a8452f8a5e0542251c4a302a1139627281508d6f1adc0a841c983920542250c4a102a10fd61fa8b8880031adc00045838d760542161c68d0c4a16b20eac6810d361a743d44199890e0e2c11141198d22081c46340c785ae20aa052cd590156031c0c1400190c6160c661858310c61a3c000811903aa1a0434d8b2908ea1f8c43a83f3030e061440d86c303320b0c05241d590c6160c34789388233218c2c1811910ba1a3c0ea89399a16206a0eac0e70002160c431869b0d3a2ca43f1881b090a0b9405281f70d860b343ff41198d1e2c9c5248d330231029604484f313c60a2c47581e3013a02940ea8d27030e03f43ba46079a1e181a0bec32102f90e5e1cb891091e70dbc25288f2872f26341cb8acc91b319b45e448cb83ee301455e86c90572295455143e5924e08bc4d9893280930f9402448c9890e0e2c09848c58bba304a44ec2df139522362eb893890f318bc1cd48738bb6269a42dc1cb1a091e3622d80770f19210e119830d05ae28ac41e88be90570c4c50f480f81461a2a3f8c38b1ac91f4e24b854c8f531a3c5b38be282a30544415450d8d1e1aaa154c61512f505ce41e880882b3249c0b1415190b6232c0ac868f0d72223440782c9113a2d9c28683130f5219fc34186810d3a3184315815108ea11b465d80fb02aa12941e38957129607fc11685770099054618982c907e60a2c14788eb03fe24ec05282a911ea03ec19f8a1902a205ca3d4c85b0d7222344078313113a2d9c164868f0d561d0c3158c61088e1ea43e987f10202067c0e284a51a391ea610281ff0f5223d407d84a518891f4e223868f042611b407d81550206129413882670f520134116450d8fa614343f847a78c4e257c66687428c1b0c9c31d8a2305d91436465815910b61ae44648879113a2d9c446880f05921a3c3d3887313c6318434e8447173a23e446285ff0b6e14340fd81f30c1a15741a9821308da348c58488d91086307c39a48d9861a08ac133826907660134458c521116118364658159113a216c35c888d101e0b2443c89e318c22e74462869d11f217fc46485b70a1a07cc0fd844716ce1a3c3d388730a7214ec584873510860c3411984551162099c134868b1a4624d41d9860d10711cd66478965044e043c39a48b188aa0b74345450d8a1a158a43cc159119622745b3885b0d72223440782c911921a3c3d3887303da081c10281ff118a1ea42db80cb08921fc4691847506a624442b085630a7e17fc3c486ab16121b2434e870718c2089c43c8089191e09f40c28843135624ca44ec619116101ee03d804b17ed2236464888d113a)) (q (ReplayFast.packedGroup 6 0x20f433a868905be0b743cd876107a61d641e883c702160494094814902a6324c2178c330efa14641ac843708b20af4522409f8f6a0c4404f807104c61eb42e6409f8f0a08cc22a831105ee274c4ce831b02ba07fc2908a43013d0576119831105ee26744e98455060e048418d815d039602743da80491276294c01c803500d2290c0e5831102ca1ed4024823308aa1e343c08425085a14ca212c6850ce20fac21284750951294e1e983510c921e0217bc15d0396026c188868905be0b7417b812902b600e460383d109010bde16e82df0d0e05740e5809d0f6a0124119845506221e0452982f70c92056c01c83d294a705740e587b506fb0c4419f415d8f6a0c442e6883d0cea1a2416f82dd0f3624ec19f81290216073c0e18147130a11cc3f68135857a1fba062c46f07d22e5c1be809b018a1a440b2815d11ea35e4187813494930f8c1ef8398837f07340df80aa948f11241a74a45899a054251fc44906e20d3a518c21505e11fae290822d033115f610a85a10c5e15f424387ea945b042c1784a2b8946139447a4a27894e29c2511cb610fc6160c3fc4a1f816e1ec4293447d862611f236ec5030b86106436e8a0e943b1c9c219447d85ae0cfa200c50308fa02dc5ff840090e7082443940b7816e149a507c5030eca1ec45d14a018a0627ac5d549ff80ee12940b2461b8c361aaa05bc0b70a490e46317839093db249c19f49eb8a0619824eec94d0fde1acc27f86b10c5e2c4c3bd87e5151208cc5848633181225c4202859d17321fa2052c13f014a05024e5c1f501de0b924e3c2ef05da043c10b86c8905f091432d41f9852a0bb202ac1f900a91fae051838e8f53016c6ae46f98d3220f4523889a8bbf1cfc09487a90fd512de23282330bbd04ae09080f918d204ac05542518a0e13fc56186030e6d014e15c805304a105ae00386cd168a1be425b816a8f0b1e14090882e89b31a6426c84bb089629042498129095d114e2818452937b0e340e049b397060a2a3a0c4d50d8e1d021adc45506b51da63b486429363000445c49a582520c3c0e7816311da01cc41e86da931b131428a487d888e135c43e4963817a099a1ddc487088a0eea4a0c721086518fe13d8619050d0a0e30c863e814b02bc37e4083814a020c4a082830406206a4a0c083014a082c40d42838106029414187ff040e206a141c0830506215c34d869d155e02940f68243041a26dc3e182e50fc6039c4b18089030e000429b81c48c0f2c2c30348cb9616232a0c9cb0b032501965858064920b2c2c6a748e796162fba472cb0b1acd225e5858b00831b2c2c0c6442196161082269cb0b09a5115e585845690a72c2c47340599616016211dcb0b0475170658585c08f632c2c530411d961604723c7cb0b112d1d5e58588e484372c2c10d443f961610fa39dcb0b16d91ba658586e88e6f2c2c56946fd96161bf2398cb0b15451b96585873a8dc32c2c52a46df9616241236bcb0b162112ae58584aa87872c2c1e146c796161b1a369cb0b0ead1a8e58587368c4b2c2c36b45d396161b922d6cb0b0dc1026658580988af72c2c36f443396161cc20b9cb0b0da5052e5858aba817f2c2c5524085961627fa033cb0b00cd020e05281ed05061a7434d86770d0605cc12180830296200c4e585b3136e2a8417280e71a0e070c5af8ae3010a05e44d5883d0d4602fa0a5c08302e60a0c05281ed029610cc17287bb01e61fb2219c1ed0d3a19dc341885305ca0cdc19d800109ea090c07384330816326c2b689ab041a00d40c24433940203cc1a0cb5f0f81052e2c1808302e6090c14180a50d0604dc0a580010af626320a5c08302e6090c05286770d060c3c042810b025204842c1808302e6090c05281ed0d3a19dc34183410a06052a1a0c2e510521fbc073856c8297277405282830cee19fc34686b315fa0c6c64d893b0ade052c0008a30810b0c3c1838c6d065608f2041c9dd08660d0414180a503da1a7434d86770d06020c41387ed17e615b2041c2e501ce03cc04287df0f7e13d42e681c3010502162b687bb0b9a027404282cf11d515b627a808904c910ce1a0817304860a0c05281ed0d3a1a6c3418803002e006400789cb1a0e0b9407380f30ef217340e189a4868305cc14180a503da1a7434d84331006005c00c800f15c624ec38d83410642174c590831d05ca323c4b28b47120e085c5788633117510ce4ee868d0b5a160c0b98283014a07b433b867f0af620fc17280e7104e1fb40be808909ea15b401f818707f6071c219457b8b0607b45438b3305ca039c07980ed01ea2c4c2b887e110321f0427a89c68ae3323c4b28b61042e2a4a152c6db065a120211ec1e1047905ce0b982a48aa7117c0be43f390da08cc4eb838c86b708cc3d842a593ba029434e869b0cee1a0c33f868d002e006457f893b0ade117c2ec825704c22c845448c1f06360c0c3c74173854a02941038283104e27742c180a5041208041e382070cee1a04341867f0aa6039c079835b17ce0fcc1f7836d07d200042b8881902e62eb43dd8887030d15c6190817d151220c21adc20708be1764130835b10622bf460f84fb13da1f04091857a8aa72704052435b88be095c183830302420c6c54487d8854b02940f6828310160a94351835a87f3170c4024377907a31b21adc2e501ce1f740e189bd0ff50a964db87bc8543) (ReplayFast.packedGroup 6 0x12c12a811f126e1a242498039093a0f4428a403580f600ec01a811f02160484047809f014200e415e8772814300d41888165038601ec047811f021604d204fc08f006a0124050806906220304491826f00f6113c01d800d03c6080404f85dd018e096c42d832b0566055c1e5837f08620ed2063c06906220304491826f013e177403d808f006a047c0858049028e0cfc18d8a89057a230204fc03b0402078c03d808f006a047c085806906220304491826f0b4201240f6804d0cbe027c0b280e7057a22f4564888a813f249c19b82b2811f00ec04781ff105201ec21b803b040201242c189f511a1023e01d80350622073c0b28039023e048402480a100d20304491807b03da24ec3b9808f0ec2169c3ac83b5084e0422047c07b007600e4090810b00d20c44060892304de01242ed8a390eb100d61888049018e040c06380690622023c01a812106020c6c12a80f900921fdc4bb809e818f01a403d844f018d023e034807b089e023c063c0c709521aea047c03b0402261403483110182248c1378049009a129c19f831b129a027a01ac98500d20c44060892304de01ec22780490076023c0848209006a0ec4254842b0099023e3b9898500d20c4403d8049011e042c0a68a3507061d6415e8a26811f1dcc024831106020c6c4a68a890d76006a034c3110076094c04782fb045e27b201ac03500d1023e1178927045601ec227803b00920c4412a81630072023c18d883d05ea056407c893b069a0f4c1e883c7069e2a241528b210d7610a425441598636012454487f902a71ae43fb408f862200ec117892704a60cfa03dc08f02a601ec0ac877d0242095407c87ec82b3023c03d8929124e00ec0248311007a00e401a825504b604940948923015602840348533095210a40f2407b82a624a4493803b062201ec01c8255024a248c0de826e82a700ec18881e113ce252a060c32d13c101ee01d807b04a627c203dc0c102b2128c188826f042a09c4024807b0ee61d6418882590216054c12a4159818209c4024807b1252249c188811f17e2042c491894b04de1d643b9821504b10306024807b014209c44948927062212943968bf11202248c4a5408f809200ec188825f04ae030400485dd0142079410784a517f2023c1da8159058a216c080804903960c6c54487f68397072c1be42c5907a10c41e383eb142a1cca0acc0490012028425283b506222fe42138423107a14c450a873306060f4c1e886751abd047e1888158811f0c445fc84a50bb61774004803b04ae097c1a9893b07520dac0f181ff023e0024024803b03da023c0e58927107a0acc317891116d222f2047c31113fe0404047882b0211047e0248311039e0b145f8811f02020544047851910560f5441e80ab02ae0aca107c311009200ec06080090bba079412b88af041e00ec188882703fe1df40908c550601083e18880490076030400485dd03ca073c13181210efa07fc41341e5814200f401c8205104e129435e82c510b60ed41f58430818300ec12b80490622030410782f703ca082401c804d04aa04a417e41e58076095c02483110efa0794100899d009a0bf645784530d750bde02483110242275c18088af0636114c35d8a89116d083e17b82710092012c5fb80c10076083c3b981ff1051083e13880490076095c18882fd05fe1aec107801a85ff00ec02482010d76013217ec0490622114a17bc0c100760c4401c82c5009200ec102804b17ee0c4416ac45310510b160e784a302c9030601d888904e20b143ac820901810b1601d8201018109c609080fb04a9030601d825f062209c4336867b058a095406082ff130a0cfa162c1010fd109c601d825706222274138875903fe2082138c03b040a20820acc93302b109561888933124e056a038c03b06220954038883d0601098e03b84a702c509661c185b1169d06f617d833e807700ec0de822f124e0c44131816300e209640844263837a08bc4938311024a0bec491833e84b7249c188885b137e057a0dec31113e20f94133815d80e2042641e833e8207129c2c1815c813f2a24460403b8076160c25386bb093a0124188815c8077261404f8049062206f401d892305aa27c409286f9045609640ad84a90206054a01dc109009206f40258985013e0c4419f883d065a01c435f826704e208ac17d82fd009a056c041868d0076243406c868b0aca159c4af80fb09521364240403b807600cc034842d07da0fac4af4109837a01244c2809f06220b5c23e86b9107a0cb4038826704e208ac17d82fd0bb219940ad8a37006604240a9c04b17ee054a084c04b09521a4c48f80d90c8a12041ea8109081906f618881bd05ae23120dec00900ee2614188825b12460b144f881250456056c0de8d010fdd06f60928049062206f42818cd301f22bf400d425b801201dc024898506220cfc28f82670636176c10a894d11822a6c45e41bd8a062bf43fb415381f61dcc2298758813f0c4404f815304ce0f9417a833e82bb235c44a89db1185054e49181bd013e0c44092815b0cfa0c2412d86750d0e054c01d85750cfa0c2410a82c9123a20b454d804882a719f4184825b042a0b5c16e82df0cea1a1c0248919003615d431b8c170ec1027e33e809f04b20c2204fc071107a0c441f2833e80930c443c682330f6a012404f82670b1e0f9403580710b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x132c249816707022d144b3839d03b6015c042419f805e27cc40c41079066041c0abc829005e20645b0814b8b06206a083c833093211140cf87de804b007c012824c8207195c0ab865481ef08fc22e407f8b8a272c4db81ef179a052c04280b5167500e63708730805f206c01780f7089e078c18687fb061e2b5a017c81b005e041a019c5c9163500be019802f03da09c415987be805f00bc410803303da03dc3c1807f0d060b7c16e875b127a0afc4168209007101fe40d82a5005e00cc07b844f060a0c1c18d832d03c225344148039001208cc257804b020500e640d883d006603dc227881b03c6083401c807f0fbd0a96017882108aa1a6416a402f81ee206c12582a5005e20a416287bf0a0625a415f810b0d0619dc636402f854a00cc34c82d319361d6c01c802f05f20b143df42fd810606aa17cc49f13c90b1601981ed056726dc07b42a584960c6c162881b066e0cb4195831b05ee0acc40d80f7089e0a9217bc7170e7d0a9604787fb03c60c52034c437094e02740398069100e0592019c24b103600cc41e80ad06360a9407b881d0f0620c454486b30d622c2458984ff0c5e2ef40b985d309a232f43808ab114420b946608c71105a0d6c3fd424b9036041e2c18832806700cc15f86771066206c16f80f705a60c14414810b057a160a019c7df057e1a0c33b830310360c1417b833f01ee113c0f182150066092c3fd4033867e00243738923020e00cc57d424b856a19bc12585c90b8a16fc2d98821106220b4331859e8497090c1258949010620ca17bc0f71036042c0d787df038629b43df42f5833602aa15fc7df103620cc07b844f03c60afc3df80f305ea0c04085813f035e008c19f858309be23ba17ac21501ee206c3df80f305ca00042c1883116262c2417a87fb045e08cc44385ab0c6e2bf4613833f0b1a13ec414892307020be453c42f5889e0c542e081af08ed0afe40d881d0f06002466387fb056a00042c1883116262c242e28271060208542dd882d1a2a1a3425886ab0bfe1cda138c0f7021604a447740f7904e03dc138882110660afc179c00110610afe40d831b10662a242c1831b10361ac431984550d662c242e1883d015a20743c1894d16262b0c56a84ff105225c42bd8399088a292438a83e106ae1cdc4ec882d057606bc04181ab153a0bcc67a87be84e3206c18d82bf04e22a2441982f512920b943ef80e712a20b142c142f58d6218bc20780a30b06188c162c94d10510afe40d831b011e0ace54482ad90620a9635c8832811f08cc22d808e81ef03dc138c831000220ca0aec445092e057212fc3e307be0e8212ac4a1092a06762f289bc81ef03dc419415781721d5a07bc8270d1e095407b819d03da097c223815708c61aaa12fc81b04aa160c12f819d03da1a3c13282710eb60de4152868710ca055c10981050fbd0a9640d868b035614e42d586370b120854181830b061a0c3c08587fb0f7e091c171814084e30b7c34581ab0a7216ac31b8589042a0c2c0968c271051099616e8b9e84bf099440d419d9036099412a87df0aaa1a3c27988f912b2345422382e501ce11d46b685691232131c64840f7904e1a3c12a881b103a1e0c41685b704be1fec4a487df09e623e42c185ff12ea157c0f885630a7219a41a982e501ce009c41c819d1052140c500847f18f2033439d80f684bf206c12f826588aa1a644148afd0a06160a12fc81b061a20b434782550c9e1ccc12e868905be1d6c3ef84f3020a23e441c8875006e18b40c3818507aa06ec0ba425590361a0c33b8833010620b412a8949061a097643d8d290605095634d869d155213bc33b86810d06020c337881b05ca1f7c073825508ea0a9c132425b842a2a641194259892a2e6a12bc5870b160a7411242558d021a6c34e894f0f4e2aa2129ca3f08dd083e22d87ea83c7209c41984cd0f061f7c27084f509da2aa455881cb0f7e00243fd81bd01ea07940f1882d129216fc525845906be25ac33541e3899a20cc3ef84e109ea2aa427681cb0f7e00240de80e7061e070c34d868d0a92078c1a98a4f08b220a421a869902521a2c0ad80311231078e41987df09c213d4554869b02ae1a3400088310a921e0c26684ed03961efc0f28009037a03d407387fb061e070c2f3896d17ce078c5278459105210d434c81290d16056c16e8d3483c717142aa81e306aa10541f1882112c2103a0f2c4ff163231e405b88d30f61078e2e2881d0f0610cc1e187210ec60d9c305841916122c4c54141cb9562179c40e878301e626dc57b846103da0d4c4b6882d19822fb421941bd85ca11840f68d77129106ae346880e82bb0e2c2a688f702b306a428a41578c2a34220a7c2450cad053626e897e828f10dc09ac5030b9d04ce094849917ee1a64222804b1726123460386db133a177c15681ab0e2d04ae3308756823f1a2433d8449088a04cc1824103891e122c2608514818f081c4b18c50814313cc0e38c28813f0684265403d807a30da047c30d065a20f44918a2880d302ac38b81cd12f6058c1c08c3880930124034407b812e115a038c68d0106186a024c3110d3204a449b80090fc6206c0248bd10ee901a6004885880930b7c188899d089a08bc095403b857e24ba01ac06b1859002601d800904ba0c44038814f02b9002601d8049062201a40608035001204a434c899d13ae) (q (ReplayFast.packedGroup 6 0x233c3d587f30c6e2a245848b69063622f434c873305a61d84037c2430056040c1648cc8809b1ae402683930b42160c543830d048614ec335802b086a0b241d487f7076618f403788c10a06253421e831b067e06bc0dd81c7077e14a461f842102161f5a037c2c9061a1a64037831b06560cb441e86b3134601d427d8d5b074e04b400d406f8d320b24186833f0e660b4c443801b045e01ba1d9c53b0b42096c2c38b690d5e1ac41c088c109f60c6c34c848913ae1ccc1d98a7500350ea629d8cfd162618dc5848ba7065e2da408183850e4e225a1cec02b06ff020c18682c9040e189c3a18c5102f6229a1bec35319010d0e35c88d0866b0d0c4a083688667125447b431f863e14aa197c4ff0d5d0c7e259852885f3133c22c42f388b210ec21c885285370a6c11242ad892a2512132c08309da1d0a031cbdf00c505860af8c6502c1092e14e8084837b309c45e41578d1e1a0434d869d129e11d20a5cb610fa104ee4578b61107d04ae4ed89d504662f0a083c47506fa11ba038c69904c900be20e865a805720cc0a58157104200ac41987df103600bc40c8783020e209c279813b07960f5434d81e3184a0bcc47c837f0b7a10642ff8071064e195432d86ad0255041e419881b05f2055c410802b10661f7c40e8783020e06f40e5882d010634520e5c78f063d06f6015802f103203cc0de85e11052112c0ab802b005e206407981bd0bc220a409b844f095e25120dec10702ae2084015802f083204dc22784af01e620cc3ef89cd13be2964292882d105210d427d8083110a34c468a4107805620cc3ef84cd09c213d40e58aa8805700ac41987df02ae208440d802f10321e0c3df81c30d72160c4188107056a0cfc18987fb063a01c415c84cd13b2062c3d841079066206c3df8583005e20645b0882902ae20843ef8107104e1ae441884190b861e0c32d86590bfe18ec31b84870496020c34689590b321aac22f84cd09c21fec4ec8aa9031606f43d882e30dd5092e40d88330d7220c40ab88210b86041c413858308321964319865b103a1e0c416832f127a2b3c301809705c607cc57b885280571f7c40d824b0f7e0cd4015424b855a092a18fc0f318f90ab60ab8821063620cc40d802f10320dfc41382ad105a1ae4199833510622d8454480f305da26dc18f821503da163c3fd42ad805e20641bf8827103a1e0c156437f90661f7c0ab8821005e20643c184f30d1e04ec1e583d50d362bb45b08c2505e61aac41485bd0c9e10642ff85f10be6078c32a865b17720bb414e8487042a0e3c1cd85e50702090c627875686fb1114256423f80ba1d5a0abc83302ae08fc24b8827106600bc40c849f0f7e206c40e87830d7220c41be882d0642307c243838b0146103c323437d86420ab607986b302d61ac211fc81b055a0dfc11f802f1032121c0be89650d0a0df211fc24b072600bc40c87830b4208fc12185db08b620b431b853b11ba2a245d38329020618043018b7915f90dfe0178c1f103108fe01788190ff608fc470890712ca13ec08586f286fb042c2a64309945a15320f1c1b10652078a183c4a7039e059217fc35301210be635c883085ab1114464895502b90b161b7840f0f2d0576243815c80731b2401c42bf888a0ace2438898854b111424a847084e3128443e41e382263274283819680ff1a040ea80831a5d01c601788190b92078c3df89cb00c220743c1800110620c74038882d196a085c4654071805e206440e8aed01061a3403886ab104e17fc079807e83c700bc40c85c9103a1e0c08388271066160c0008417106220b420c8b6101061a3468a86ab096217fc5dc865b0caa0ae4319896505422bc41aa8592805700ac083831b026e078a12cc8a102b5078e41380ed01ea00bc40c881d0f06078c41986ef0b061bdc17786c905da076c4838af11a560c620f1c02f103220cc2c182ef16c22bc408d402b8056041c413408d888a1264442402b805e206412c831b038620cc2c18001066620c417782e50216078c0f6815b104201442e1841907420d4c197896d0106256455484e1030e1244015808c84b30c6c12c8313005e2064080882701ce20cc2c1800110620bbc17682e503c608540f6882104ce170c20c805107420d4c1978c1f0f990966017881901fe03e43ad810101ce1fec4fe882d10661a3404189590b06000447088310b8a2d84172882905da270437f824510420dec20c8aa715c1093e0d2898c847f00bc190881883c700bc40c810b03c61fec0e18b611052127c0af816301ce01444fe882d0dfe295c47085b3136a093a0f1c1c3005e2064189807702c6127c5b0882883c3195414b8756833f06c4280413b80e204ea048c29d0b7a024456a83a1073201742c28970827720b408387bf005e206434785bd072620743c18321191e25945a3890713e60a744148445128a12540b580e7027611d41a983a101222b520b5cc8f053a25940878789121e27f417281d902d618f439a4071805e206408387bf0d220784190819f1052111412c847501ce20cc5a3807105ca20c40f686370f9a0c7c3fd41e1982a20cc0f181e0841b23fc44241e3820e1efc33b8691005e2064190819f1052121c544861b1061078622383530d22041c3df81e11066020c34585690d550786341802f10320c840cf8829103a0bbc64786b10d66042c2be829d09f6) (ReplayFast.packedGroup 6 0xf0a035c8610386216c0af816500d6218400488490216070c177831b14320cfc5f081a112450a7e14e829f05d900964cb821f004a27f2274c2850055137e24387f1071601dc22d820f0e5a240226ec6990039136e41a80490ffd033e21c84ff077a1abc31d858111a60ea457b82f917fe02dc0b9871f004e033c58386cc80eb10e427f86af0c7616044698af705f202dc0b98027019e01d226cc6c70ebe182a261cb9102c1130624c88c282c710e45d886f50d4503560b180d502c90aee15d88c280cb1a44342897911e500960fb802500c91246456802a8813230c44a84091171118e45988bd11a233743f9435d83861fe21adc62700550ca63d88cbc813302645a142bb8b06216212ec58310c1094622a801c840f14ec31b8ba711ba0cbc1c2872b0e4e1c6444b86550cae107c15d40a98832094420c8a0d05720ca432d4093886200743e0814b16c21ddc3e283210126113c22286b90fb216dc05487c908322a244838b090d622e3c27d8633040e0bbc176810b09260e041cc835706ba1b4c20187071a75081e5898b0908320a841ab8ac315060ca450640a9886200743e0814b088a0c8424b88988127007421886b90fb21f0419086b10c6618bc5898b09120e2a243e7814b0eee1f1417782ed021608540498685086a0e6c434838b1176280c3e44093920e13ec1908a8911321934257407b86422d7c1c5806f991e1ac410a8878803b10c43bb87c50f8602a43e782070fb2118c186849100de13045848b1306b61f5400e831b107a2e3c05684ab0b590076186835b0faa1ddc399887b04ba0b7c3e4877906b2024c00e807b139d01be10387d9086216ac3e18463061a2c245898637184e2a243e8831b05a61ccc3bc877700dd12463e18463061a10c410387d901521f3c3bb84910b562c245898637184e2a243e8831b05a61ccc3bc806f80de1eea248c4310922130618685c30b6e1f241e387d4892308cc0f6830d06b61f5401582c904d2099c22d80510f920d644fc44638862081c3ec80a90f9e1ddc3e287bd1a2e118c0f68a6f0d1a020c0fa81ef0056189c3a184cd156231c436487250902028c2cf85770f920d4c4c884191929120631b841513de1964292852b0572063c0b94463840e1f6405487cf08c600ac04184311a2e1ef43bb87c50e8613340f284810c6e18cc31d8b13080a122e29587b1015e2ad2240c431065e020c3a184cd0eee1f143dd8c630bce2c245898aad0cb214ac23fc2b90f6111f607a8b4888c71f5405487cf040e1f642188d1715f21ef43bb87c5082e0b9456780ed1496115c22c835f08b2079436b42078d721f0a054c02b08c61f0c05487d5040e1ae43ec40a98d1e020c1b786270e8602a467b854912da338c4898a4705be1a2a103c20708c6155468b87bd14de0b943dd80e709e6055c23e446380561f2423187d50f86081c3de85c914de0b943dd80e708fa1a0c34e856d154111f63478c31195a23e2231c0830056189c47c87ba84bb0c34119869510f61f44343850316ba1e02128c9710c4a2e6435142078f8609443ea825d0056020c103862705921d0c451828719ee09ec3bc425d84a21f5404182df0892220467b842c84a3094400087d884a31f0c21882430eee1f142db8b13161200ac3dd84f304ba0c6c41e86b30d6202b4319875704a10976164830d0e66097419f8d1905be20e44438779127600c401d44318b061f0a1e3c08f078d0536347814c885b1d0c015442b8c3e00aa214c4e50d550a5e32d82970ca9109e2ec8a2e884b176c103851e882b2bf42d786370832107c20a85030a0e1ba42a08ac316f218e201bc20b0aee00dc6284343820a03f43b04329871225c4392805f04be1b4a02cc343042e0114066813900b2046c1d086ef004e1b220cbc50706521d9c64e818b032d0fb62838a0d0c490d0e1a185c507da235c430842396c2160a1f0c4db07c10fb61a1800116c21aec4314343842a087c1a185bf07da2172210c49705a90fb62e485c516a621642a7800111290d0e10a821f0b7e17142e48343090e0fb445e4343842a087c2e485c507da10841a143ed96a61ae41f644218b7e312c1c588bc868716fc2d0822301460d0c5424203840600aa1a6c019001e005c1a643ed912a153c46143eb8a420d421f4c20700550f9611c80aa87c30f8427484ea87c31e842768930878f1ebc43d435b86b6115411987af13290ed630186010b8a106403083a10ab633cc3298c890d5d0ece2aa8495088a29ec57e866d0d32285427d82a50d6a22141f48b7502a10ea663c80b70b590e9e2a1821917f50dfe534802a85a32ddc01542ad87e608cc26141d185a200aa0cdc8c113b2222a026c7f90fe601342c14091888a0ab203ac8690d99013602687e10642288c1218075183e2594176890716262c245a384ff0c66248418c81db1236304203aca230fde0c843f2877b1512078c4b282ed120e2d1c08782150c5e18cc2ce87e901220d641ae83570805013600487bb061a00ac164858306fe0cfc0cd804d00e9066e18680090466115443d83010e660b7c0cd876b03a20814545437f8b6e0c6c41e80ad13b901d654d8637174e2bf410a8b69070213ec1348c2f0fde19140ff876a809b1ae40268075073a1fda03ac04d0bb6020c2c1830d15120c6c01582c90e860dfc19f84cd19de1fa2026c5a10b062c4c35c830d009a))) (q (q (ReplayFast.packedGroup 6 0x1fe403a87ed06b6020c2168caf0a921614275876b148e04643ee86b90fee13342c18b1305ca016431b8b5f16d21f843f7869905be220202cc08300ea1fb434887e502a606ac16282df0fd21f844c889d90832259402c8c8e81171f8c3fc80750fda0d6c041842d195e04643ee86b90fee13342c186910ef625b40d0855b06de022c00987e916262c2405689910226276208cc0750fda1fe404187e3085a32bc2a486b90fee160c1ad86910ef6090c1f482870ad2046415481a10c6e16ac3f4808b16262c2420c80ad0eae19620a9c45502a50fb621585d482a7054c3f043618a360a92125c4450fa509261438424841f116c03b820f0fe2240203ac0750ff1054e2438a230fdd044e4b88a9d0f6101ee177811305da076459f8d3d171e164c35884d106c2092a03ac7e300f61a343f980750fba01340a9407583ee0b941f6824912ca00042c180750fed0fb62df8b0c849307dc17289b70fca1dec1248af112e5092618e81f70b7e0b9452580ed136e2b3c3f2877b0cd6288c4b28b0d0a7a001c3678b35170101ee3f181530fc6160c124807b0fc211541f687dd061a002402683c705590fb6124807b0fc211542e28b09162601d43f98083014610b41ad84cd07da22c40d582df0ed605542bb859f06a61fa452782a087db133412480a3086a12f420084590fde0d4c22684910aee05543b540758b8a2c4c58487e50ef607dc03a84ab07d901d6267807487db09243bd87070b5a0edc1148b0d05c901ee12487e50ef60b9c1908a230fde121c27c85c5063a0bb4177890715e22e3c5a38b3f042a042c27d862f07da1fcc05487e90c9a1a1403d43ed8b8a090c3f782490fca1dec37f85950fd20e041f682a106aa1a8a27cca230fde121c3ee804d0146154a124c2490fc5120607383a287ef2fc4034c069015509263fc84810fba0924041844f050e0fa41ad842d0d7206840f485830fee0fdc60f8a8909f21f8418d83d5061a002419f89ad0f7606bc50483008903092404187e50ef616cc21680010b0613343fb8481074e2ac463886cd01ea0b92124c24902a517ae30483c30ec509263f9853b0b4a1f943bd85830c6e0cbc02687dd152210541d385eb0d9a225c4b0421b8b4a18dc54d8415065e087462c8961057209243008603151228f436f41159396301410b86d50e56018450b89a105720e2408a821a8837309c3f74099883600cc67982930131124610184908c1f0b5c186850a88531a3c21445b58b6a2e2a11ec739047a0972305c7770f0e1e2c004877e8bc3004440a45518aa209ec2fe45df8bb2183a2e7c35b0aed16be57c8563139e158430184570a7e0bca213c28b19a1094e12984708057109c0154425884a00aa01bc03700550286050802a806b00d4015403b807600aa2d3cc5100550996132802a85070a0c0154599983600aa2c3c9b300551616671802a8233046401545818f2600aa2b9c573005515f6423802a8af7240c01545758d2e00aa0bcc179005515b64f1802a8ad3335c01545679ab600aa2b2c92d00550086010802a8ab730ec01545438d8600aa29ccc7b005514ce42f802a8a63315c01541d383a600aa28cc943005514063d2802a89d72a0401544bf983a00aa211c8a900550e76453802a85ff184c01542cf922600aa166c86700550b26478802a8583236c01542b390aa00aa14ec94700550a3e48b802a81030204015427984f200aa140c281005509de13b802a84ff09fc015428d858200aa13dc27b00550a2e30c802a8513185c0154087810e00aa143c2c900550a16475802a84c30a34015425d851200aa105c28b00550226044802a840b18a401541ff8c5600aa0f4c28700550686147802a82df0814015416b83fe00aa0aac20b0055031e166802a80d70b3c0154029888a1264159401180221fda010c55114f9004643088d70b0600443ec88d7004221fc3d98b13005221246478b47120e085403581ed05c600ac48e816b04ce09a44678b170bb6031c66d807880d72d844608c8f10fe1ecc17280e701e600ac45b893909e61a3c2228951119e11d417f8892805300443ec88d700420e74467802b123a01ac17280e701e622dc279868f005206bc4438337126608bc08f810b08ea050c1a980511222099c4ab887b05be24ea035c0110fb2235c48e802b004207b4171806b067e229c18d883d065a0cac35386a1164a2534040897d11820a1416e8699089607a2035c1af110e04fc0858932805300ac48e833f030e020441e402191ae218400887d900d622dc079830d1092090c43f87b300560b944b28c8f168e241c08781d902d607f4467802100520994562814480d72184186884900221f6443f87b311ae00ac164832108460cec460844512ca323c3598b470216085427d862f00d623e433f86770d361a7444c84931642125c02589e304c20e3a035c4fb088a1a3c2798b1f079a2c940b5879d02de05c407384bf142234ba008c01106262182008c01110c20024424806b11ae03fc07c801b01ce2d8446082e503da068418d82ed042a2474133815500ee1b0401586890ce619ec340844b0c7e35220d0c861143200aa035c25d11ad004643088d70b062184004884900d62d844608d7d1126126445b81c3026e21fc3d9802b14320c6c12c82ef05da2e3c0288b471626241c14e89210632076c2f68ad504ea1c4438987270022) (ReplayFast.packedGroup 6 0xa1216ac69b051610a208cc49702320b521d9c2a708d10d462358c3c869b225446888b90b7a0d645b2430b801e0d3400c801706a20e6a0d4c81716be212a04fc1a9013d0b8600682e0845724642e641eb8ce219b411141d3861a0b5c45f41498372218442881490f8608ac4e182dd0042075c073884d0f162c244118863195e099429b885d014a0b6408581d303d609cc068831b1156168c1d9885881a30c6406886b283a70b7433c852115d20c2a0dcc00110c505264e1824305ce136c18881b903a6052442887f513b6114c151c8610d6e218a0a4c1250292159a0e9c22b094a01dc0e98267024a2fc415183008327064c2ae41838102060a29cc4fb0216193228dc08108d1009e2518101022a11c200fc027003e0d1a288c1011af113e60828a4689eb03f4082877489e70f744924335820204542374057866a1b7c02b8027157d13c62ff848517820d4c0a6448f8aca291a0acc159091d05fe271817e847703cc11d82e489df05ac0b7877482ff0f84557402982fe00a20c1c183005106060c0802889db13b401441bb837600a2040c081005105ee0bd8028810f021c01440ff81fe00a2082c1050051071e0e380288387070c01444e989e600a207cc0f9005103f607e80288113022401444e789e200a2271c4f5005105b60b6802882ef05dc014417182e200a2270c49711f5044e08986fc80d306fc03443a991a60ea221cc76513010476334811c85e72cdc17940a595ce0292175c2eb138d108e16f842286970d441a541618016058201bc35b006d0ab61ef82ac85eb115417a43478b8627e20b1c34702c50be621c82f880ff1a3c03f43618d220d82045c20301150f1e18683c689bf129c4d244cf80122eb2232c69b08c910962a4842488431554210402b885600aa060c30f0181130e3478a2a896f115425b42098412308a169c69905a512ee0088ca88957004453544658c2a15fa1efc04910da11e41c6416181f6058214cc29915550e7634784ef0b310d0e34883cb0c390b260008860849f090412e424d93b22222063c0c708ca00d20c8c191124106161ed83df0ac504ae02080450499046625284de8143223c20c864f0faa090c3d5830d030a2c24589802905ca0a1c0f6856d049e17fc35486a10d4e2ee408c812b116222cc1a180a0849f0a1c186839d0a720b2444380790075061e3418a06823309fc08c412b8d1210d433d868102561aac45e828b08963362050c30d014106164478cb9119e00a418680e7194e028634784f30142093c0c286890cf61a04223857a830b0c3420c847508e20d4c15384ad13f20e640c3869900a20e0419b88870e66191449d803a814313cc34780a1030a060441e82a7023e11d2067c4cf019d084610884e90bea06820e6c4a7039911a60c38028839b01cc0e68164887b08544c5442d8756199a212c2890b09108e0968445098e1034072846919a910865598a3311ad106e461840196c2212a1f0c4e100510dce1f0802880df19ec342806e841b143c10684ca860b1a44271898e847308e41c742d186e60b4217ac303060a08e417a43f79122238c243838c87af1274339866d0a22261a1dcc35906be0d8c36b434b869607b40fb85cf0ec1058609081608723111424b862086c30dbc1388490858b2d8440641c9893e01dc2ee85d1090e0e2c0e489830771065663c8768831706540c58ba2838b071401442a985660682080c10100510a860148a4712690a4e1f4859080cf0f5c172878903961e3c0f9860d04fe0214033814084ff06cc5ef8476828b06cc5ef814484cb020c216423583de085c1728b3905e1083e1b9879083f3127c0e4c487041d06ae253807707ed04562738028811708d413b86c480eb09940144059839200a2026c7db13e6230a014c7f90052160c3f1402980521eec03a87ed0ff21a3c02c804d103e1f743f9808b0fee16dc3f2877b043604543f781ab0fd217940198a9d08320ed410a8381072219520d5c445092e0eec0ae84bb17e904ce5de8b68822b01643f9808b0fee16dc02687dd103e280401487bb15f21f943bd850318f23014589878902e61b340f888690c0610f436f40298fc61fe403a87ed0d1e00a43f0808b0fee0c3c2c181150266106a08ac059009a207c3f987e30ff200a43f082e501ce022c3fb8b090b062c4c09b80750fda1a3c3ee85b7022a0d4c5e085ff035613346bc86ab0fde055c36e87e883570164026881f0fe6022c3fb85b706a6158433487e3061e01d43f681ab08021fbc4098129098504563f1830f00ea1fb408a84cd035611cc34484450b9a1fbc0358bc6835704dc03a87ed0ef6126450f85030fdd045609b808b0fee1f8c03a87ed107235e423785cd0fde12940568a0f0fd100a63fc802900ea1fb434787bb009a1f7402c87f313fa039c04587f7103e2d7c17387e50ef6288c3f7836108421fa408a8032805301343ee8b5f00ea1fb4511832100521fba026c08b0fee016402687e283130a4c0fc41538c1a04663ab865a81171f8c35c87f880b31fe404187e300ea1fb41ad842d0b061ae42668caf07ba1fdc2a4858502321f7404582b300d60a340c48a1b02a61dac52381ab03da09fc17285fd027a01620d5c7f901061f8c03a87ed085a32bc35c87f702321f742e284cd0b061a444b6855b06a60dbc3f4801313220a820a9c27b0845022e04581ed0fc6)) (q (ReplayFast.packedGroup 6 0x1ff4425883f0232210208dc623023606641c2c2af0c9103be24b85cb01dd0c060e1830086e7043c509406f87160c84483896500de14e21b1c10b057a339a178ca910d92214c392863d05e100e611a89cb007105760ae836307750dc610a80c0832b01ec29e853f12d6100c3668195065d0da6192817286c70f74262818083c306c40d9852303c10d3e2e986e2804b07dc2df8024869b116c28f4139821604e44fb4145827e043c04286cd028a107c18f8896836b0bb40da82ee804b0e5c012433b97e605e2033cb3300cd0ca61f08802843f06ec10f43179016002441f4301820227fa0e4c1c910a10bd63478213107223a423a40db86b20be45b284d101b500f601e883880bb16dc1ac841905f20d1c1cc805d071225c43938897052d019e07985b700cd0bce1b181fb12210b363b3850512d109d61888233113a13bc4e8426f940a03d403141df8a7607cc11081df062e0bb2031c5b706b224f404b82f9068e07cc5f68a25112e1b6403141e183c2196a0e4c1c910b1050e0ff814284bb1a3c27486ab0bfe1214122c5bf0e9d07f60fb89b6837f2efc2b041bd810203220d5c303186a0c020c9c07b0b6e12ea0bdc1bf00920c440d5407d838a01f20b2c9ad04b9050e1458afe823f10c43ed4111912a01ec1ac87b7089e13341b9834d0bce180c17940db86b216f40c98c7c80f701ec46840cb850e0c3419f40a1822a128c080833500fa05940af81810756036c4f4815080fb04542518101076501ee42e807b108a1ae446781bd026e05ec459868f09d201f44088287061a0284047833f035e071c0dd811f015630fc117810b027e050c073805108ea11c41d6826e80fb05ec2c181bd0d72233c5848b1310ee1eac542807d05ca2b040fa81ef0c4a1cac05d80cb184e18dc20a83850cb209142c640cb8f5621dc2c186b9119e06f45898b0902f601f417281f503de02ec4478ac102e61b3406586250e5622cc03d8845070e03bc45e8111090503be274868f088a28440ae81050d3a22c41e840bb9582189439189a9056e272439d836902260f8c5dc407d82f622cc274868f0b0606f409b807b108a1ae446780e700fa0cec19b81c7023e11d42388353056e223c24b8371117a246461382f480fb06f407780e901ce1ae4542817b116613a43478583119e2c24589807b108a21dc3d582eb08d2060403e8087017605cc36681d7074e291c3b0845505be05c43dc8cd882f7160c0de86b9119e2c24589813700f6211443b87ab01e60b940ed8811050e0c34050808f067e06bc0e381bb027e042c61f408f86362a2404740a180f6211435c88cf0b0632e405041098d5206840bd80810211076e079844f026e2b040fa81ef0b8205cc23b86cd035e313455841bd80f6211435c88cf0b061f5400481c310222a140de88b308c604044a6831b02f106f63ea800910222c24589830f038621dc3d580cf02a605e407f80f90ec20b743b882cd0379054e18d883d015a0ca4604411b8be617c4311407b8b062d8445e86b9119e21dc3d5811b03c601ec45984450642307c4b28b47120e2c245c78b3f090e0afc085840509f6125c249888f19720e0454e8c4f0bde30241f1815280f7160c08d86b9119e21dc3d580f305ca0c84647896500f607640878ac103662e840fe411b8b062d8435c88cf0faa118c2c18b610642323c60f896516262c245c78b3f03220c640ed82750e221bc42a28a9102350c26372808513510c1e0e1846902b600a41f089aa85d7139c0448468814b0294382813e85330a64068424b904a050a10fc1c70155045e08b810b11060ba410f82eb0e4a230c1258389141a2252178c38512dd0ade0308346824b070c41e830f067e0adc159812504d90ade0e1883d061e0cfc0e886be85270f2c27b426d8f320c3c3fa802d0a5e02f43e3822d810e03fc23440bd8f320c3c07c82df02b611a405e85cc805b057c016849c811b1f6c4618ce70119083e31a82b681ab205c44a88d10bb60f3c10780d50bb61302107c0a3102e22542ed819911861f6c14988b910c610dc1e3884b022e0bc451a83870e561c344f983271a8a089a001c5b70b5617142e188d10146205c44a847b041e1f6c0018215045a08cc4258a8f1186126c1848673089a21cc1a7420f8b8622542db88d10b8a205c2d5847b0b42035606a88628403083c0fc40d580ee1e1442584a70626073c183826301aa042c518826d177608043e340038b5616dc46880a30b42170c44a81991186171440b87db10c60f1c4258003052622e2001c117086e03cc368890b11be0e1c392871f13e60d9c19382f100061ca223dc5c3112a171440b85b711a216ac05185a108f606644618863078e1002260c0a30332230c03b87850801127607c87c688f716ac2e283cf902e08cc1e7884a86bb070c160835d112a002442582e501ce0c4c3db831b05de042c0af8907168e11ec49e8b61098222e223dc4a3093a1aec45c88c311ae0d642dc847b16f90d76004884b05ca039c1898077060e2d84461849f06ba05922b3c28703da225435f85dd04d208542b381bb067e0c6c19682ed1095159e10a889512560b1c118884b0a76162c5b083848acb045424a80591a4211a21d9c3b30669009e25184e50d1e154c34080268aa71a3c08089550ac9148623a8471054e148229ac4e90852256c03f85218a6a11a2235c6ab0d36) (ReplayFast.packedGroup 6 0xad403582b3051a1cdc06085ff042a2a6c22a85cd046e227c33a86830eba1aac04380ff099a0c1c4e6806d1009018e03d85b703ee0d2409580ec80a701ec01385b701a22ccc029884d106a2d84567885900c62144103806e80a701ec01385b701a22ccc5848b13150e033c075811103da07cc02987c10ffa070c160831b15122cfc35980a1193e0c02088cb33150e03b617280eb804e01ec2db80cf01da03d41718af914960ee42d7405380f607ec01385b715ee330456f8cff00a5034603d80270b6e07dc23e8b3306922be406780cd0b5e0d7c1728b0d10a5033607682e4817302b4604403b80f60ad415983710b75009e013803b1172009c01d858310ad01fe6478b470e1e2d1201dc0b9038a01fc01d82a310c613b403d81f70f1621342df8b09019a07c40a68af9159e0b9407380ed0302001c0b3808f01a1033603d8b09026e1e2c42685bf0c0207dc06682e501ce03b45868a4b030219ac0b3853b01a301ec0fb85bf08fa1b3436480070e0e0c641148325076e05ca05cc07f007601243e1407f8b0601fc2c1803b00f607dc1a48049023e16fc57c80590f6e2c2456782e501ce03b45868a4b000e19ac29d808f10960c3c0928081039a0444234408f92ca0c8457880d0809307f403d403b811e218c276807b05461ffc3c5884d017220d4075811f038a012401d843701ce03b407a866b16120604234853b0a7a14fc0038167010e020422a831918420c6c40440eb811e02e407582a281ef1e3c03d40eb811e03cc03d85b7109a1e2c5848823159e26dc3c780a503e611743b68b568173023c151878b109a02e44b280cd011e0a8c1908b3f15e2241c584807b0b6e1e2c42680eb16ca0d7c0b1886911760e8a075c08f05460c8459f890700f616dc42684b309a60d7c69c8914819b01ec300860312ca0c84584890715e2058c434866b1176155c17240b980f616dc0478acf0f162134079878f08ba03dc1af8d470199023e0ac838700f6016405c80090b06032c08f87b71106023c0e58894817301ec2db805901d604dc18982c10172160c18d82ef06ba2cfc08582e304c622541ac8a7f14062bc423083e702c503ae075811e81ef01ec07980f7136d03ae2c1807b16122a1c3db884b01e6307c17282d903e61cd2066c07b01d616dc02989b68173160c42540a1850e0d32029c07b03e62fb43648853112e18cc59f8af30caa02e4370403b80f6009c3ff8857106a136c1888a0510a201dc0bd89c10075013603d853b0c6e237408140458082011465a4027804e01ec2df804d04860a8c431864f05aa028424a84a110b221442f285a304ba19fc33b8052814301ec01381f709ca1a3c0268bf509e21a042144053894212541c68027048609541c28222809b009c03d85bf009a128c0e780a1061e0cd41a986bb0b0604dc227814f0f6e220c42581f7183e0c84172831d057e25940da86b311862f0457880cd00a614243018904829f160c46b414d80f616fc31b8975029e2a6a0a4c98b02da0f92017c2b9005d036e040883c809b013406bc58300ff1aec46b404d823e01ec01381f70b7e30141a48af900fe128402682e70b06045402c87b716120b943c480e708de06041a981670ac2244429f8c7f000e1b343d4836906310136026807f80f6009c0fb811f01ae045402c82e501ce11a40c0856500fe0a9c0408c0f1186225441c883d0b4610f401940d7804e016403e807f030501f603d81f717e5009e01387ff070e009e03e80d70562218c27284c30d7a009c3ba40d780fa035c43181d509ca1a3c3c5884d01b601ec2db87c309422c243c486ab0bfe12142238955029a2fd427a835303e6157429d8735116220d206bc0db050e01f4026830d011e016419f404d8942160c4258321183e0afc026407d80fa035c43184e50d1e047c0cc81490a6a148422384848293052427a407f85aa139423482eb00fe0a9c17a41b981fa04143e340d781b6045406b8583030501fe08a807f08d1060e048884a81af0164186858301960c6c41e8a890102060c119846902ce035c25f83190f8e0fac139816b1ac106660cc883482b31aec2f040db8bc21aec15140978bc2025c4d840c79482029e0ac8488812f178404b874b102d025e2f0807b123a031c0e483930b7a0d6417c809703f212bc5b981b911aa0c3400087b70fb6036c07980a71216142c5648cc1086a230c02586070d3218f424484fb0d5d07e62f081b9001223520e4c0c70bc201ec0fc8221039203cc46a830d0c1e2b9c5b982f30a76169400082e50cd607cc2b3843b080d08860dc85e083f306e40048c74818f24742f0807b05ce2ccc56780c706b224f417c809703da07cc06d85ff037207e45b981e904e607240f186cb1689036e03d85bd01b507e609b807b05ce2ccc49e81ed06b20be45b081b90626070c19f81e9063609cc17781911689031e5b080c716e607e40dc86b9118601bc44a41f980f62b3c1738b3316c214ec0dc81c901e626dc6608af703e60bc20e4c6b90fb5031e5b0822103920c4c35c80c7118607e444a422180f62b3c1738b330a76323c5a38321150e2a444b28b1304420a62194c4e306510c0604b807b117633044e781fb10a50ac6189830081230c84048804c844f16b40b986c90e12089c65841999336024442c40b388b606642ce80b3056219221cbca4307350e1e2c188168233)))) (q (q (ReplayFast.packedGroup 6 0x32144698b090df61b7a024c07b002a009c00f803d0b6e012459981e116122c4c3c481030c6e18cc02e81f300a6019c20c8ba3063e196c281805080cf009c021883b0232140c1df843f0871017603d80270b6e1e2402182e5122a157c2b180e9080614fc5d1836480a701ec0fd81f3004e16dc0f1860d028a089c08180e9083e1b2429487070d5a28ea028c23f00c5012600f807b002a009c01e804307ce18043a084ff096a0cbc63c8651063e06cc0d88b3302e61e24335853f0aae1bb201ec6b90bc1009619f81bb0355007e00a802700f61edc01285bf03ee00f46a8801f043616a448883e300920f0427f86090eaa0ea2024c07b0b5214ec602802711a617ac31e8589043a08640b987890d99007e013807b004a16fc00a801f03ee00f46a887b705ce014402483c109fe0cbc0cf8c790a4a189401d876f0cd2190c328855e80a301ec2df80431172009c0c2852516d613ec46183bb112a01841ab83a08093009c03d80250b7e005402181f7007a354460287b711a6012429e855f0bd21ac45b4866b06460d3a024c6d3004e01ec2df8d510f6e010c45c88d307521b7c27d850316b2230c35883bb052a33cc44a403d80f6009400a8049096a27d401e404980f6009c0fb85bf122a301402184d50e821d1429e855f0bd22da4667403d80f6009c00a801f004a07dc2df89150f6e0b9c27f84b518f200ee03d8c050086009c58988690cd61e24364805b032900960138015003e010c45c807b102e0a1c18686bf00922f1c461869900a600ec01285e70c7a0e54358825b0636275c1818733037200f43e3402580f6005400f8817007614ec013830d0d7e014c02188b9050e01245e388c30d320094327805100ba25d42ae81ed07b60d5c292889509f6138409782c680bb0a1c013807b0bfe0ffc1f1852b122206bc0f680cb01b6068201dc0270d7e010c45c803b096e32ba029c5a50b7a210c44a4051803e009c00a881700860124012807b0f120c3435f864f050e1edc17386c7078610cc369875f0e161c9c1d4860908060014074850b05ca14ec2d285670cd6157412b80d31805012600a807b003e010c013881705ce133401d853b0b4a19ac25a804909aa1d043a2863d0e1216243588b6905360014667404987ce3552023c081050900ee01386bf03a6183c41e833701ce146a012c02709fe2e3c293831b035e032a00fc015004e01ec02487b710961e2400f85bf03ee301401c8bcf022e0eda00fc01500f6212c013878916c21edc00f807b0a76010c013832112ca19ac0ef8b8f06e5007e00a807b0092212c013878916c2230c22287b70086121c1908b47191e2594483806f171e0a7c085810f09f6225439a84930b7a14fc0ec83810abe333c52485e908650056013801f004a005401d801d0d721a644cc403b85ce010c0e1830f0d72014445b831715120c6c01d833e802b1f6c012802703860c3c004804902021afc0e8833f065620f4196808108d200a41ee8175001600541084025803e011c01287c10d72307c3ec4025803e01ec02380270086014441f8025183e025a023c7db003e011c01381c30202014c02e8b61102e230c18982c109320c6c52d405d80ba009a029c01f00f600944254047808601ec41f802500a5007e021802700f6007c22a80470d7200740e1830f00120144405879f116e32840fb8b13161200ec57c833f06360cac41e832d129a1acc05688af15861ec417b89150499011e00f80490fb6009c0e1830f0012040435f81d1067e0cac41e832d010211a401483dd135605d43fa8a9f05fd007e013807b008e007c02887c116c21f44243809280a31a3c27481c3020211a41168051054e084c23a8681091d0146080868f09d212940ab855304a5007e02386b90326009c02187cf107e22dc0e18b61115e007c405828706260b0418d8b3f171e0bb410a80b31112018c02882591386099a031c027083201ec1cf834707120d5c50e401f80f6010c41f8027008e1ae445b831d16c222bc3cf819303ee27f457c806f111210640c5801f015206d418f818d016a02bc65f405d965a2352029c027165a025a023c7db008e009c02181c31172212c4618101093211140ae89448093010c45c40478802009a021c04710c6010c16440478086011c44186b910fd011e0218053004e113c0218097008e012435c807b004e113c02180970b7e12ac23e80cd05ca115c52581e508b221c41dc4047804e113c0218097008e01243ed40478086235c0e8804700f6009c227809703860c3c19f883d0102032420b889480a71edc35c87b2808f009c2278043012e23540248027089e010c04b8b61063a2d1c190896516be2e3c0c8807f0bda2d12021c07b004e16dc029844f026e2dcc02180f319821e2c07b827f0141010e033806300a601ec013806d0086011c04a877f1a1a0af45d3869500ba1e52050c07b004e16dc5898b09019e018c3ab8af30dbd019e031805300f6009c050806d00ce1e1a050c053026e113c5b9406d80f6014c01385b701e6330406780f704fe26dc22e855916122c4c548890480b71c1c2d6805b057214b2029c05305ce01ec01380630c1601b442687ff0f86136c1378851184e115413a406d80a6009c03687db04a2007434c8c270fa101b602982e700c6182c03d80270b6e193c18781c300121afc40080eb019e2c245898153067e) (q (ReplayFast.packedGroup 6 0x120f8c5df000907861f6800483bf0e4400241dd86c20012045c08b000905560aa800483b30fa400241d5878e00120e9c249000901960328004839f0b3c00241cd86b600120e5c533000907262b98004805700ac0024037806e00120e2c585000906fe01e84d8836b080c00241ab881200120d2c2650009067e3108004833b160400241998a0200120cac5a70009064e17e8004832323340024083810600120c6c2710009061e3c28004830b0fcc002417b9aea00120bac88d000905ce1fa800482df0b0c00241698b2a00120b3c45f0009058e436800482c3231c00240a3814600120aec5fb000905662cf800482af103c002414f8b2200120a6c3c5000905262a78004828b15d400241438b1e001201fc03f000904be248800482570b2c00241218412001208cc55b0009045e2a1800482232e34002410f8a620012084c3f10009041e4b680048207146400240ff982a001207dc3cd000903de645800481df13ac00240ed98ce0012075cc5f0009036e325800481a700f42a240d186fe0012066ca8d000903264328004818b262400240c1938a001205cc29d000902ce1478004815f0a2400240ad8ad60012054c5d70009028601e836681330814002409786ea001204ac3790009024e2b78004811315dc002407f8af2001203ec54b000901ee2a4800480df10ac002406d8bb20012033c68d0009018e1b6800480bb0dbc00240558bb60012029c691000901460d28514809b001422a80a30d2200fc1a18575085615bc1c68585114a246445a80fb024224242638016809300143488106808f001434882a500b206042348c0f010e020441e85e30fce0b7c0a44045800a11541e3830d0559010e00281cf09461a440808115030208b447a89e9018a0542020c005014623342078575023500f62aa8004804f00241878499102604a40b087f5196d0096589801581320e82002c005004e005400fc0010a6d00564318005950e007c00a8043004e01ec020879f000a009410d803b8d7222da012c01500f6009c00285bf008601043cf804905ce007c35c88b7004a07c44a98b131612239c0b98055180a1b32012c0430082007c35c88b7009201ec00285bf002a1e7c173803a800b010c020879f004e01ec02482e7003e00f42db8b131612009429d8a9b0c6e309c335832f0206225c3848443000a0892012c01f007a010c0208049101601ec00a802716260c34143879f026e11540238603008a013419481090e660094169816f07a5011e02480410086202c119801f007a01ec00a80270b6e2c24589830d0f3e04dc08180530c5e1d5c39b865b077a106402688890b3a0092022c233061a01ec2ff8603009a01440c386750d55010600a802700f6007c274868f0d72064c0208045008e14ec10d84ab0cd6244417284351a81011e03d8049003e13a435c8193002a009c020804505ce2c4c02381f100ba2c244a9805b11ce015460286c880bb01ec0c9868f048a27f45e0861101ce0df2023c07b0092007c27486b90326005402080450d1e0b9c2ff803b0d561a0434d869d008d00ee03d86010c06009c5848b1300b61b4c64284b50075011e03d80270326010c3d984ab164230141ec878905ca065407381be808301ec00a8027003e1ae40c98043007a2c2458980410a7618dc4b78afd19fa0cbc08186030c022de4561874103662762020c015004e007c35c8193162600f45848049026e010423c8503129a2da43b2831b0c5e011c02e8025028612c439b89eb0ead009622a8287061a08cc012405d8092115400f84e90d721a3c355867f0d061a0434d869d00a22bfc0ce808906d6055c1fd846d020a03f41d8859b0eb9011e00f803d004e01ec00a84e90d7201045b486330c5e253418d85030eca11e4024845516262c2434780430bfe180c32886ab159614a433f86830e8206cc02884fd13260672020c027003e1ae40c98b13007a2c2402480470bfe01043bf8143101a040c25880ef0c661cdc402875717be018a020c01f008e0a2c0ff85ff0092115400a80270d72064c589803d16120c34119805312e2017402087a301de267c3ca405d804e040c3ab862f0e6e12c41854053815a06cc5ef883d0495011e00f868f09d2012435586830d36014c14380510656011c41e4053803e1a3c27486ab0d3a1a6c34186b900922bfc4068089135e1794029806b051a0ce444d40538d561a6c33f84550b0e08e42354051861a21ea026c027063620f45c780b880930054021802700f601242df804d0f3e20fc60281f713fa08d401c8a0b179e35441db8749122a0ba45c784d4809b01ec02485bf003e13a4347804d048a01f45e0835308ea20e433d8681073a109c355404d803e13a435c868f002a01ec0138049008617fc355869b0d3a0134301860116660ed403e8c0502ae1e2441d8403120d0136013804911aa2c844838b5f168e0c741ec84ff0e5d012600a802700f6007c021803d0b6e01243cf883f03c61e24028804d0c1a323c0ee873480a3005403d8043004e1e243cf86030c02241c4b2810f0805012603d8015004e007c01e85b709d20124599805116122c4c3c481030c6e18cc02981f30e6a01740d985ad0eae1b2439b8169088212e202ec02713b2019a029c07b0f122ccc34782e50abe158c073853f06a61cd41098475050624fa028c07b002a009c59986030c02) (ReplayFast.packedGroup 6 0x7b459b8ab1032e0b9407380f503860f8427181110ae205540da8487100a1d7457f8bff089a048c27d80918326124c070851d0052021e14081f68067019c04186ab099a065c55886b90bc221fc09b803103da0b9407a85708063020c03386ab002a028c0448d0307de0dec1a8819500620ce419e8033056500be01381cb00861ae40418067010e1e1c41b87c1109203cc067802f10820ff44ef402f8ffa03cc56085c5106e11e4017883b08322a7415b8b5112e20d5414b820f037d021e01381cb00861ae45b08087004a02ec686886f1182272c2e2831d046a03cc0f18ac10405021e01380150396010c033802f095e2ccc35c8067005e121c0d284cd010e07b40da8155136e1f243bc87d917fe113427d819301ba1232043c1a5099a2ac400a8b730d7200e403380a301120d4c68184610332065413080f3056a079c16d87c8808f121c0be4043839a005441f8b610d7222dc09d808300ce010c00288890b8610640c581cb10160c7435584cd13b2149427f80150f3e21ac19481130bce017c4a9825f037d010e00a883f16c21ae445b813b0f3e020c03387cf03c61aac26681cb101600bc18e888913b206cc0894027804e218a019c12702b50016002802e804f00cc010841b008600cc013804d090e00540238a871666235c45c884b112a205c0678321120e062c6478b09015a2cfc10b843511761b4433580d30865013600a816703b20a1c18981c9009a09a468183cb02c9009e243849f0716009c33980a6808700cc0108015150e021c02188b90fb6212c40b89cb01e62b0405f4087890e00cc05181570c46052415780870122174435f408783b20a1c0e481e900c617e42284043802a076414380930391009e013802e8067010c019841a809b074c026403380660f541e4844b010e0134056c487002a011c5438b3311ae22e44258817112a323c4b2818b0642241c18e821702162cfc27d88bb09260b941c082471341011e051803f008d013600a8167050e0c4c02640878146127c0ab8623071605242a682af024e192438b812b015501360e4803506f500ce019804380de1afa019c043099a005401980bb117229444614033802a2a1c02184bd099a0f542438087012212bc0638033070200e445c87db1096205c44a80f1189e02fa023c17d1095010e20d804300de0054225804d095e011a026c0a302ae046a023c9451095010e1e480470cde009c0268027079200bc0568155008502b600a80a301a20222023c01507aa028c023866d0ce6035407e8025062a06ec1598517099605dc0d085870416079c056838e81fb0f5400a816703b20a1c0e481a103d2340c4d681eb074a02ca06ac0470cda0f54043809100661afa04fc513013e1232068c3d50792340c1bd81a104c20034146827c8067005401f81d10066031606880939a060682048c0a302ae188c0a482af0146055c311838b029219243a881e703a207a2043c3d5002a076414381c9034207a468189ad0291011e1e48027008e013605d8025009a005418a80430376055404382a8809b00540ac81ed05ca03cc45c4047804e0f24051848708961a2c017804300160b82021c0a3002a0dec044803383da0b9445c80f30fb500be24380a302ae0e2c3a88158804f07640b04025858a1ff200ac0850029008604c80af0f4100564318015004a014c013804d0d7e010a00ac8830029006611b81b500420062012c0850fb6009404880530f6e218c02286bb102e235c00180330bfe026405787a109ae063444a802f1612011c07389c910461bf2019c863032222540298045102e115408a804701ce06e44d482dd046e042c57a40258fb6218c0298091008a03142278817112a172401285ff013202bc07d83950f420adc20c8a9d088e0d4c32a8381009211b431781b9095a08dc0b44025912a014c0488045102e115422780a3038a009446b82b7153a0d4c1c0808903da06d401987c70372085416f80490736291c34585f70729014616f844501aa04b4322805101c9009605185c900c21edc029864f007e078404981ed06a60092074c095020a012206ac05307a20f7407e8423009103160a286be8123024404288828177052c3e04091802a021627481cd01061432036c06d0021010602980c908e6213c0578d62802b218c00a884b00821aec021404196c2230c24c844500822512021c4a3020204540a6804280732cbc0ce85e0802b005442587b711ae1f6c001808503da0764172881701d22adc01c40859096235c05d814f112a235c00187db0f6e028c02981d701fe205c18e89cb012217fc0178039010a03a44d44091912a1f6c029808906a60adc04840bb8fb6053c44a80030f6e212c22780c5102e0c7411a89cb03062d840f18a9d0176230c1c08971088a121c09c8bce818b053c0518167018a03543e340ff801a059c143811901fd067659783f88333178442488930fb20184620803881ff059c1fb857d17aa192206ac0fd00a606740b3811901fe0a1c05180c507ba05c40c081bb038e01e4055823104d5005605180530c9e00fc0a2806f03c2066404981ed0d760d4c42587b70fb6225440b85c900c2078c00a40058402001201ec03d01a9015e01e8056817700f405d407580ea0012101c03d061107fe182800483fb1094002407180e200120fdc2d1000907e6210800483ef119400241f387be))) (q (q (ReplayFast.packedGroup 6 0x1f4200ec0031182068c45b400b8016001434c801d002e00843278699000a019c0e681a507c2138c00381fb004e007c014c003039a020c194877d05ba022c09e8550804f1a640418067192d008600b800b000a1a6400e8005003e00ea00dc6b90021002e00b80030016006c01083410f790086002801f81e6019c0e681a5099a0f8427189b708c207b41a98089019a001a00dc9a70005002e02a800500ce040c0d2800b0cf20f840034017810a0012007c6b9000b000c00781d3102e16cc00286bb11ae005c45c805916be212c26f82bb086e2a2457e866b063615042408178802f129c08081150299003e00286bb11ae003c00c800305ce1f6c00788170b66005c45c80f31106016431b83a70d621f2c18a8b09099a26dc0528ab113be07d439e40198352000a007c003001e1aec4258c1f11ad005e029805d094204540ee846f09f211b200ac30f0d3204a439f849f00e623b41bb4005800600140e981a9000a1afc18781c303a20cfc0de883c801b070c029805d094a0404032819f109e236417584f30d12112466881cf00810016001800d001e00141c987b711061f6c40b85b3136e07d40f7801511ae005c00c8a59023a2dfc1f183db105d00660f781f501e6113c26684d1004602840d7821f0e3a11dc09f8291144a04342e04017800603cc23089bb09a2047200ac00303de07d40f685b3072601bc054807f16260d4c0ed89bb043a2dfa007c055050e0764186826918b608bc41e821f0195003600180050352000c2278055050e076400587db01e6003401980210f4204840f4807f01d6068413d811907a6090413c8353010219cc059821f01560ebc1d2816d030204c448588c2801b000c079884b050e003c00a8003001a076408b806f00560d4c06081e9034203dc4858461048209dc04088c3099a02cc05583af013d003e00183d51096003c00acc1f0021003e00181d900aa045c03781e9048209f405982ab0859001600288b88017076402a8099005d0016001805d00a60e4c002807d036a04bc0ba83dd11ae309c0d54005800601740dc81df000a230c657807b015e05ec61388d6800f19fc343807b19a1001602984750cf6014c23a88390d0a1a042238a47038a07f404c8cd08007000c002801f00e90016002800f000e000c35c80170072070c2c18137034a002c26684e300322cdc00a81ed036a055438d875d00362c2458981e502a60cea00ac1cd000a0c3c0338015014600c404484a906f630f46884019834a13340e685830d72005444488b7065226440e78031115d005e0ab830f00ce028c0e6815d02b207ec11581b51276020403980f9060d003e007800508aa000c00e801710a20004430801510ae1e2c426808300ce07340e580750d561ffc15b84cd02fe0d542f3823a802f005442b800300ce07344dc8158801f000c00280270b061ae4033804508aa007400a81a5099a0f84271800b001e0b7400c400b834a138c1f081cd0086115400a800b05be005c1bd8193020e037c07180d915ea102c0148547010d003e016803d02aa003c0838353149900f6033875d069626da016c889101622dc3be8803056e05541a98106804f001400181570b06019c22a8015014607340d2815d02b207ec2668353036a24ec48c8193086a113422c8135115d000e0018862800f07cc03b81868007001c00181c3000a0c3c22a80a3004e0494136806b02520cfc1c6831b05f60e5a013c0070006070c002830f026e005445c8125013a026c1b187f5005a12a4040806b0d7e043c03787c705be03e422680e502e202f41498284800f055c00181c3000a0c3c00a88b9024a027404d82f7118601a400a88b908aa028c0a3400390c6001c00a800505ce016400188b9023e22540798027102e01844db81f503de2d440a0876d17ba2962013c4550079000e0038059000a0b9c0ea8027002a047c079881711061edc01184cd0d7626dc46b81f503de208c558800316121b2402d403d8466059c0b18045099e0c341c686751136061401f400790c6001c01387db01e60b940f6803d0d7d00fe06d80c2800f218c00a800503aa22e40ab800508aa028c3db88830fb6205c07981471626230c17281db0c460c8c5214005800a01d4003403d802a00fc0e8803580de0312003c863109600d40028027102e220c3db803d11ae0c741908965191e241c59f8af1042e22ec17283a303ea10ec003808e807b001435d403590c600f40028047062601640b380150146013414381d90582197401a8143021203b411881c106620f5c1c6404782ce001408f884b0642028c4f98047118500f61c982430079010e04180670d56019c00a80a302ba0fbc088403382e613da017c06300fd009e00a88b8800b001400f8026804b03cc0f189cb05ca2b040f78203064e1cc2002c027039a009c02186b90106019c01780250f0e20dc42480cf000a210428187470d56133416680b70265001635c88490106019c00a80a3000a20ec01881ed03861aac26683e109c62ffc1728ae3022213ec0738487039e11340918090804b04dc0e580430d72020c03380a316c200cc0128d0d10de23042e2831d019e1aac26681970126222c0cd81a702260d4c02f82b913f60222049c4cd0b8a3434033816f02b207b41f08c930bce2ab424540338396010c0338005166600cc09b8067002a028c0d28031099a) (ReplayFast.packedGroup 5 0x18dc2d58b33002210644ec8659016a004c00f87c08027009c0014011800a007c3e4400f8006001c0058067089e00140e681a50d72006c00984e307c22c8403d811080172cb4001800700160014007830f112a235c07d84531186000c0e8830f0012070c19f883d06560cb40408285047a043c07789d707a5003e227801900060014189801100da0b5c0ec811700de09a4681824e80172cb400a82e7000e113c0078b7300161f6c40b80f316a227244d481af004613344db8ab101e2277c0f7873c802b000c00380150c6e16ac599800b08321964012884b004f2d7c0c581890ead009605a80b108ee1f6a00ac0071666113c007884b089e2dcc3ed8025102d003e002801105ae003a005c0051129001e001800500160b9c003801511121e7c0138137062e2c4c0d286b9099a22dc4ec86370b8e00a658480b50f61009e0018005002a22242d8800700ce002c02584af0076193c31b8c27083222bc32c81a50d320ad40638685089a00dc014401d80061a9433485b4802b0214003c8b9165a002c0038003000a012c5fb830f026e070c35f81d1067e0cb428b889508a60232003c8d70006002c00a80050b2e205c003801d0fb6000c266886f000a1edc44a88c3072a01841c18c7716d223f45b585e709fa19040d8841100ad007600284ad00de03a400b807d036a03241a987db0006001444a88c300c231da00bc0530541001e001800500de014c02584450d32007400b84e707ba031c0038467038a01443e3401d8d32111403781d100a601f416e801c802f00140dc8016803b06d403880ef0116068434f821f01021324206883d0156344c0d6401780061a642228053009603a402487e7012e2464028812d0c8a001c26280e4802b2cb445c800b000a0024186801100da0b5c267800300a6076408b80b900de07c404a8079009e33c2005c0030016005c00a89a6802f000c00d8085183e20fa00ac0850017006400588b8801f0764008806d0069002e596800b0006070c1898005009601b408080530836111424c851109e611cc063815f03f203ac091816b1275002e596800a801b307c425400b802201b400182d7000a01bc08b81d9034202540f48081048201e41354005800a160c00b800b001e003400281c3002a000c43786370b56002409b81a5099a009c686801d0006309c40640278006309c45740178016003c0068003000a1ae40e188b7002a068c460400f8016003c09b800503a6069400186370b560d1459984cd002e007620a89ef0a56149432c818f08fd005e0018c1f0ff9003e00180050d7221245af85e0801700142c1800b002e000c002800f003a309c010c8af003e)) (q (ReplayFast.packedGroup 3 0x1843db85b30c6e193c3588afd147a13ec00588b901e611dc582874d0ea623943818659083a06da006c00701ad002600385830012003440b400b80b2001424a8445022a002c0ff815100d610ba006c00300b2160c544831b01960032005c0030096014c24a8445022a07fc302801701de357c2878333196619dc10640098bc21aec003c00b001e001c00181370c6e16ac1a28005034a13340098795002200241878805082a2a2432c852b06360ad45e24013800616ac31b841917fe349432c852b0a0e00a2008c003000a307c41d40078006001c005800f0022309c227801f09ba0082008c003001606942668007001e) (ReplayFast.packedGroup 2 0xa01d4000864f000614da000c00310c20004002c8630007001c004800b0006035c31b8243000a012c2c1889503520c3c4ed86af057613ec4ae400b8012001c0068003000a047c2d985830f6e2254005800300c218dc1a28383175200745d786310c72104a005c0030576047c0028583112a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476286 : (runProg 6 (evenMask 217) (s2476286,get4 s2476286 0) p2476286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h28 h29 h30 h44 h58 h60 h63 h64 h90 h93 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u32 := (R u30 (R u29 (R u26 Z1501 26) 29) 30)
  have u22 := (R u30 (R u29 (R u26 Z1505 26) 29) 30)
  have u14 := (R u30 (R u29 (R u26 Z1506 26) 29) 30)
  have u62 := (R u30 (R u29 (R u26 Z1507 26) 29) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u57 (R u29 Z3118 29) 57) 63)
  have u127 := (R u63 Z3211 63)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476286 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3985,(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,(R u37 (R u7 Z1971 7) 37),Z2754⟩,⟨⟨Z287,Z4096,Z287,Z287⟩,Z1108,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨Z479,Z1388,Z2386,Z3472⟩,⟨(R Z701 u94 94),Z1765,Z2607,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4005 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z2034,Z2793⟩,⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),Z2260,(R u128 Z3186 128)⟩,⟨Z522,(R u63 (R u29 Z1566 29) 63),Z2444,Z3635⟩,⟨(R u71 Z742 71),(R (R Z1844 u44 44) u164 164),Z2647,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R u57 Z2083 57),(R u63 Z2824 63)⟩,⟨⟨(R u71 Z365 71),Z4143,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,(R u101 Z2313 101),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1659,(R u57 Z2499 57),Z3742⟩,⟨Z795,(R u37 Z1885 37),Z2663,Z3943⟩⟩,⟨⟨⟨Z161,(R Z4075 u32 32),Z161,Z161⟩,Z1011,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z2896 128)⟩,⟨(R u65 Z430 65),(R (R Z1282 u90 90) u93 93),Z2365,Z3384⟩,⟨Z596,Z1730,(R (R Z2565 u58 58) u178 178),Z3811⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R Z2695 u124 124),(R Z3963 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3989,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R u101 (R u71 Z1997 71) 101),(R (R Z2777 u22 22) u62 62)⟩,⟨⟨Z293,Z4105,Z293,Z293⟩,Z1125,Z2217,(R u121 Z2944 121)⟩,⟨(R Z491 u90 90),Z1392,(R u63 Z2394 63),Z3501⟩,⟨Z705,Z1791,(R (R Z2616 u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4009 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z2056,Z2798⟩,⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),(R Z2270 u124 124),(R u128 Z3198 128)⟩,⟨Z529,(R u63 Z1572 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3649⟩,⟨(R u71 Z749 71),Z1856,Z2651,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z976,(R u121 Z2100 121),(R Z2856 u127 127)⟩,⟨⟨Z386,Z4149,Z386,Z386⟩,Z1219,(R u101 Z2322 101),Z3319⟩,⟨Z574,(R u37 (R u1 Z1678 1) 37),(R u121 Z2519 121),Z3749⟩,⟨Z800,(R u101 Z1891 101),(R u60 Z2667 60),Z3948⟩⟩,⟨⟨⟨Z179,Z4084,Z179,Z179⟩,Z1018,Z2158,(R u57 Z2926 57)⟩,⟨(R u26 Z443 26),Z1358,Z2369,Z3390⟩,⟨(R u29 Z618 29),Z1737,Z2573,Z3821⟩,⟨(R u65 Z856 65),(R u101 Z1932 101),(R u37 Z2703 37),(R Z3968 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3993,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z914 u90 90),Z2022,Z2781⟩,⟨⟨(R u7 Z304 7),Z4109,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,Z2221,(R u121 Z2980 121)⟩,⟨Z497,Z1428,Z2415,Z3521⟩,⟨(R u7 Z716 7),Z1817,Z2627,Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4013 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,Z2061,Z2807⟩,⟨⟨(R u7 Z340 7),Z4133,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2276,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z540,(R (R Z1605 u93 93) u127 127),(R u128 Z2475 128),Z3665⟩,⟨Z765,Z1861,(R u60 Z2655 60),Z3930⟩⟩,⟨⟨⟨Z141,(R Z4067 u32 32),Z141,Z141⟩,(R (R Z996 u28 28) u148 148),Z2122,Z2862⟩,⟨⟨(R u1 Z398 1),(R Z4156 u62 62),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1223,Z2340,Z3324⟩,⟨Z579,(R u101 (R u65 Z1704 65) 101),(R u121 Z2532 121),Z3756⟩,⟨Z806,(R u101 Z1898 101),Z2679,Z3952⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,Z1022,Z2166,(R u121 Z2932 121)⟩,⟨Z455,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2373,Z3425⟩,⟨Z632,Z1753,Z2589,Z3854⟩,⟨Z868,(R u101 Z1937 101),(R u101 Z2729 101),(R Z3973 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4000 u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,Z2028,Z2788⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),Z2253,(R u121 Z3041 121)⟩,⟨Z514,(R (R (R u29 (R Z1473 u25 25) 29) u61 61) u157 157),(R Z2434 u127 127),Z3551⟩,⟨(R u71 Z733 71),(R (R Z1839 u44 44) u164 164),Z2643,Z3918⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4037,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u57 Z2070 57),Z2813⟩,⟨⟨(R u7 Z344 7),(R Z4138 u62 62),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1201,(R (R Z2299 u61 61) u173 173),(R u128 Z3305 128)⟩,⟨Z547,(R u128 Z1650 128),Z2488,Z3689⟩,⟨Z785,Z1868,Z2659,(R Z3936 u62 62)⟩⟩,⟨⟨⟨Z157,(R Z4071 u32 32),Z157,Z157⟩,Z1002,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u65 Z422 65),Z1227,Z2358,Z3351⟩,⟨Z591,Z1726,Z2551,Z3769⟩,⟨(R u1 Z814 1),Z1905,Z2686,Z3956⟩⟩,⟨⟨⟨Z189,Z4092,Z189,Z189⟩,Z1053,Z2170,(R u121 Z2936 121)⟩,⟨Z467,Z1381,Z2377,Z3445⟩,⟨Z687,Z1758,Z2593,Z3896⟩,⟨Z880,(R u101 Z1941 101),(R u101 Z2742 101),(R (R Z3978 u14 14) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3986,(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,(R u37 (R u7 Z1973 7) 37),Z2765⟩,⟨⟨Z288,(R Z4099 u62 62),Z288,Z288⟩,Z1118,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z481,Z1389,(R u63 Z2388 63),Z3475⟩,⟨(R Z702 u94 94),Z1773,Z2610,(R Z3901 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4006 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z2048,Z2794⟩,⟨⟨(R u71 Z328 71),Z4121,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),Z2262,(R u128 Z3187 128)⟩,⟨Z523,(R u63 (R u29 Z1568 29) 63),Z2450,Z3641⟩,⟨(R u71 Z745 71),Z1847,Z2648,Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,Z2086,Z2829⟩,⟨⟨(R u71 Z366 71),(R Z4145 u62 62),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,(R u101 Z2316 101),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57),Z3743⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),(R u60 Z2664 60),(R Z3945 u32 32)⟩⟩,⟨⟨⟨Z162,(R (R Z4077 u32 32) u62 62),Z162,Z162⟩,Z1012,Z2148,(R u128 Z2900 128)⟩,⟨(R u65 Z431 65),(R u30 (R u26 Z1305 26) 30),Z2366,Z3385⟩,⟨Z597,Z1732,(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),(R Z2698 u124 124),(R (R Z3965 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R u65 Z21 65),(R u65 Z21 65)⟩,Z909,(R u101 (R u71 Z1999 71) 101),(R (R Z2778 u22 22) u62 62)⟩,⟨⟨(R Z295 u69 69),Z4106,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1126 u94 94),Z2218,(R u121 Z2945 121)⟩,⟨Z493,Z1393,(R u63 Z2401 63),Z3505⟩,⟨(R u7 Z710 7),Z1799,(R (R Z2618 u59 59) u179 179),(R Z3909 u32 32)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,Z945,Z2057,Z2799⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4128 u62 62),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),(R Z2273 u124 124),(R Z3209 u94 94)⟩,⟨Z531,Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u71 Z751 71),Z1857,(R u60 Z2652 60),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4048 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),(R Z2857 u127 127)⟩,⟨⟨Z387,(R Z4151 u62 62),Z387,Z387⟩,Z1220,Z2325,Z3321⟩,⟨Z575,(R u101 (R u65 Z1692 65) 101),(R u121 Z2523 121),Z3752⟩,⟨Z801,(R u101 Z1892 101),Z2674,Z3949⟩⟩,⟨⟨⟨Z181,Z4085,Z181,Z181⟩,Z1019,Z2161,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z444,(R (R (R Z1362 u25 25) u28 28) u155 155),Z2370,Z3412⟩,⟨(R (R Z621 u5 5) u14 14),Z1749,Z2582,Z3823⟩,⟨Z859,(R u101 Z1933 101),(R u37 Z2712 37),(R Z3970 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3994,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z916 u90 90),Z2023,Z2783⟩,⟨⟨(R u7 Z305 7),Z4110,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1135 7),Z2222,(R (R Z2998 u90 90) u124 124)⟩,⟨Z499,Z1437,Z2421,Z3524⟩,⟨(R u7 Z722 7),Z1818,Z2630,Z3914⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4015 u22 22) u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z2062,(R u63 Z2808 63)⟩,⟨⟨(R u7 Z341 7),Z4134,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,(R u37 Z2278 37),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z541,(R u128 Z1639 128),(R u128 Z2478 128),Z3666⟩,⟨Z776,Z1864,(R u60 Z2656 60),Z3931⟩⟩,⟨⟨⟨Z153,(R Z4068 u32 32),Z153,Z153⟩,Z997,Z2124,Z2863⟩,⟨⟨(R u1 Z402 1),Z4158,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1224,(R (R Z2353 u14 14) u62 62),Z3325⟩,⟨Z581,Z1712,Z2537,Z3757⟩,⟨Z808,(R u101 Z1899 101),Z2680,Z3953⟩⟩,⟨⟨⟨Z185,Z4089,Z185,Z185⟩,Z1023,Z2167,(R u121 Z2933 121)⟩,⟨(R u26 Z456 26),Z1368,Z2374,Z3427⟩,⟨(R (R Z649 u69 69) u93 93),Z1754,Z2590,Z3866⟩,⟨(R u26 Z873 26),(R u101 Z1938 101),(R u101 Z2732 101),(R Z3974 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4002 u22 22) u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z922,Z2029,Z2790⟩,⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1146 7),Z2254,(R u121 Z3136 121)⟩,⟨Z515,Z1553,Z2435,Z3613⟩,⟨(R u71 Z736 71),(R (R Z1840 u44 44) u164 164),Z2644,Z3919⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,(R u57 Z2074 57),(R u63 Z2815 63)⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R Z1203 u22 22) u32 32),(R u101 Z2304 101),(R u128 Z3306 128)⟩,⟨Z548,(R u128 Z1651 128),(R u57 Z2490 57),Z3701⟩,⟨Z787,Z1869,Z2660,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z158,(R Z4072 u32 32),Z158,Z158⟩,Z1003,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u65 Z424 65),Z1233,Z2359,Z3353⟩,⟨Z593,Z1727,Z2560,Z3771⟩,⟨(R u1 Z823 1),(R u37 Z1906 37),Z2689,(R Z3958 u62 62)⟩⟩,⟨⟨⟨Z190,Z4093,Z190,Z190⟩,Z1056,Z2188,(R u121 Z2937 121)⟩,⟨Z470,Z1384,Z2382,Z3446⟩,⟨Z693,Z1760,Z2594,(R Z3897 u14 14)⟩,⟨(R u26 Z884 26),Z1957,(R u101 Z2745 101),(R Z3980 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3987,(R u1 Z15 1),(R u1 Z15 1)⟩,Z902,(R u37 (R u7 Z1974 7) 37),(R (R Z2775 u22 22) u62 62)⟩,⟨⟨Z289,(R Z4100 u62 62),Z289,Z289⟩,(R Z1123 u94 94),Z2201,(R u121 Z2942 121)⟩,⟨Z484,Z1390,Z2389,Z3488⟩,⟨(R Z703 u94 94),Z1787,Z2613,(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4007 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,Z938,Z2052,Z2796⟩,⟨⟨(R u71 Z330 71),Z4122,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),Z2264,Z3192⟩,⟨Z525,(R u63 (R u29 Z1569 29) 63),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u71 Z746 71),Z1848,(R u60 Z2649 60),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z971,(R u121 Z2093 121),Z2833⟩,⟨⟨(R u71 Z367 71),Z4147,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,(R u101 Z2317 101),Z3317⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),Z2511,Z3745⟩,⟨Z797,(R u101 Z1889 101),(R u60 Z2665 60),Z3946⟩⟩,⟨⟨⟨Z163,Z4080,Z163,Z163⟩,Z1014,Z2154,(R u128 Z2902 128)⟩,⟨Z436,(R (R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58) u154 154),Z2367,Z3386⟩,⟨Z598,Z1734,Z2568,Z3817⟩,⟨(R u65 Z845 65),(R u37 Z1912 37),(R Z2699 u124 124),(R Z3966 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3991,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z911 u90 90),(R u101 (R u71 Z2000 71) 101),(R (R Z2779 u22 22) u62 62)⟩,⟨⟨(R Z296 u69 69),Z4107,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1127 u94 94),Z2219,(R u121 Z2977 121)⟩,⟨Z494,Z1425,Z2404,Z3506⟩,⟨(R u7 Z713 7),Z1813,(R (R Z2619 u59 59) u179 179),(R Z3910 u32 32)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4011 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,Z947,Z2058,Z2802⟩,⟨⟨Z334,(R Z4129 u62 62),Z334,Z334⟩,(R u71 Z1172 71),(R Z2274 u124 124),(R u63 Z3231 63)⟩,⟨Z535,Z1585,(R u128 Z2467 128),Z3661⟩,⟨Z754,Z1858,Z2653,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4065 u32 32),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z994 u28 28) u148 148),(R u121 Z2106 121),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z389 1),Z4153,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1221,Z2329,Z3322⟩,⟨Z576,(R u101 (R u65 Z1698 65) 101),(R u121 Z2525 121),Z3754⟩,⟨Z802,(R u101 Z1895 101),Z2676,Z3950⟩⟩,⟨⟨⟨Z182,Z4086,Z182,Z182⟩,Z1020,Z2164,(R u121 Z2930 121)⟩,⟨(R u26 Z450 26),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2371,Z3422⟩,⟨Z626,Z1750,Z2583,Z3824⟩,⟨Z864,(R u101 Z1934 101),(R u37 Z2716 37),(R Z3971 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z2025,Z2784⟩,⟨⟨(R u7 Z311 7),(R Z4112 u62 62),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1137 7),Z2250,(R u121 Z3039 121)⟩,⟨Z500,(R (R Z1446 u90 90) u124 124),(R Z2432 u127 127),Z3545⟩,⟨(R u7 Z723 7),Z1819,Z2641,Z3915⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4035 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,Z954,Z2064,Z2810⟩,⟨⟨(R u7 Z342 7),Z4135,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,(R u37 Z2281 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z545,(R u128 Z1641 128),(R u128 Z2480 128),Z3668⟩,⟨(R (R Z779 u14 14) u32 32),Z1866,Z2657,Z3932⟩⟩,⟨⟨⟨Z155,(R Z4069 u32 32),Z155,Z155⟩,Z999,Z2126,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R Z4160 u62 62),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1225,(R (R Z2354 u14 14) u62 62),Z3327⟩,⟨Z587,Z1723,Z2541,Z3765⟩,⟨Z809,(R u101 Z1901 101),Z2683,Z3954⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,(R (R Z1046 u5 5) u22 22),Z2168,(R u121 Z2934 121)⟩,⟨(R u26 Z460 26),Z1378,Z2375,Z3430⟩,⟨(R (R Z651 u69 69) u93 93),Z1755,Z2591,Z3868⟩,⟨(R u26 Z878 26),(R u101 Z1939 101),(R u101 Z2736 101),(R Z3975 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4003 u22 22),Z35,Z35⟩,Z924,Z2030,Z2791⟩,⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1148 7),Z2256,(R u121 Z3137 121)⟩,⟨Z519,(R u29 Z1564 29),Z2437,Z3632⟩,⟨(R u71 Z739 71),(R (R Z1842 u44 44) u164 164),Z2645,Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4040,(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,(R u57 Z2076 57),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z361 71),Z4141,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1206 u22 22) u32 32),(R u101 Z2307 101),(R u128 Z3310 128)⟩,⟨Z551,(R u128 Z1652 128),(R u57 Z2493 57),Z3703⟩,⟨Z790,(R u37 Z1875 37),(R u60 Z2661 60),Z3940⟩⟩,⟨⟨⟨Z159,(R Z4073 u32 32),Z159,Z159⟩,Z1008,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z2887 128)⟩,⟨(R u65 Z427 65),(R u121 Z1276 121),Z2361,Z3359⟩,⟨Z594,Z1728,(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨(R u1 Z827 1),(R u37 Z1907 37),Z2692,(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,(R (R Z1075 u69 69) u93 93),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨Z473,Z1385,Z2383,Z3469⟩,⟨Z696,Z1761,Z2601,(R Z3898 u14 14)⟩,⟨(R Z887 u22 22),Z1958,Z2748,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,(R u101 (R u71 Z1988 71) 101),(R Z2776 u22 22)⟩,⟨⟨Z290,Z4104,Z290,Z290⟩,(R Z1124 u94 94),Z2202,(R u121 Z2943 121)⟩,⟨(R Z490 u90 90),Z1391,(R u63 Z2392 63),Z3500⟩,⟨(R Z704 u94 94),Z1788,(R (R Z2615 u59 59) u179 179),Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,Z940,Z2055,Z2797⟩,⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),Z2267,(R u128 Z3195 128)⟩,⟨Z526,(R u63 Z1571 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u71 Z748 71),Z1852,Z2650,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z973,(R u121 Z2096 121),(R Z2853 u127 127)⟩,⟨⟨(R u71 Z368 71),Z4148,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,(R u101 Z2320 101),Z3318⟩,⟨Z573,(R u37 (R u1 Z1677 1) 37),(R u121 Z2516 121),Z3746⟩,⟨Z798,(R u101 Z1890 101),Z2666,Z3947⟩⟩,⟨⟨⟨Z164,Z4082,Z164,Z164⟩,Z1017,Z2156,Z2908⟩,⟨Z440,Z1341,Z2368,Z3388⟩,⟨Z599,Z1735,Z2570,Z3820⟩,⟨(R u65 Z849 65),(R u37 Z1913 37),Z2700,(R Z3967 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z912 u90 90),Z2011,Z2780⟩,⟨⟨(R Z298 u69 69),Z4108,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1128 u94 94),Z2220,(R u121 Z2978 121)⟩,⟨Z496,Z1426,Z2409,Z3519⟩,⟨(R u7 Z714 7),Z1814,Z2626,Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,Z948,Z2060,Z2806⟩,⟨⟨(R u7 Z339 7),Z4132,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),(R Z2275 u124 124),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z538,(R (R Z1603 u93 93) u127 127),(R u128 Z2473 128),Z3663⟩,⟨Z758,Z1859,Z2654,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4066 u32 32),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z995 u28 28) u148 148),Z2117,Z2859⟩,⟨⟨(R u1 Z392 1),Z4154,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1222,Z2330,Z3323⟩,⟨Z577,(R u101 (R u65 Z1703 65) 101),(R u121 Z2529 121),Z3755⟩,⟨Z803,(R u101 Z1896 101),Z2677,Z3951⟩⟩,⟨⟨⟨Z183,Z4087,Z183,Z183⟩,Z1021,Z2165,(R u121 Z2931 121)⟩,⟨(R u26 Z454 26),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2372,Z3424⟩,⟨Z629,Z1752,Z2588,Z3825⟩,⟨(R u26 Z866 26),(R u101 Z1936 101),(R (R Z2722 u61 61) u181 181),(R Z3972 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3997 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,Z919,Z2026,Z2786⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),Z2251,(R u121 Z3040 121)⟩,⟨Z503,(R u30 (R u29 Z1449 29) 30),(R Z2433 u127 127),Z3550⟩,⟨(R Z728 u143 143),Z1822,Z2642,Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R u57 Z2067 57),(R u63 Z2811 63)⟩,⟨⟨(R u7 Z343 7),Z4136,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1189,(R u37 Z2291 37),(R u128 Z3304 128)⟩,⟨Z546,(R u128 Z1642 128),Z2483,Z3670⟩,⟨(R (R Z782 u14 14) u32 32),Z1867,(R u60 Z2658 60),(R Z3935 u62 62)⟩⟩,⟨⟨⟨Z156,(R Z4070 u32 32),Z156,Z156⟩,Z1000,Z2135,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),(R Z4163 u62 62),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1226,Z2356,Z3328⟩,⟨Z588,Z1724,Z2548,Z3767⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),Z2685,Z3955⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,Z1050,Z2169,(R u121 Z2935 121)⟩,⟨(R Z462 u14 14),Z1379,Z2376,Z3443⟩,⟨Z680,Z1757,Z2592,Z3895⟩,⟨(R u26 Z879 26),(R u101 Z1940 101),(R u101 Z2740 101),(R Z3976 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4004 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z2031,Z2792⟩,⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1149 7),Z2258,(R (R Z3155 u93 93) u127 127)⟩,⟨Z520,(R u29 Z1565 29),Z2439,Z3633⟩,⟨(R u71 Z740 71),(R (R Z1843 u44 44) u164 164),Z2646,Z3921⟩⟩,⟨⟨⟨Z88,Z4041,Z88,Z88⟩,Z967,(R u57 Z2080 57),(R u63 Z2821 63)⟩,⟨⟨(R u71 Z362 71),Z4142,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,(R u101 Z2311 101),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1653 u94 94),(R u57 Z2497 57),Z3706⟩,⟨Z791,(R u37 Z1876 37),(R u60 Z2662 60),(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z160,(R Z4074 u32 32),Z160,Z160⟩,Z1009,(R (R Z2142 u58 58) u170 170),(R u128 Z2890 128)⟩,⟨(R u65 Z428 65),(R u121 Z1277 121),Z2362,Z3382⟩,⟨Z595,Z1729,(R (R Z2563 u58 58) u178 178),Z3810⟩,⟨(R (R Z833 u25 25) u145 145),(R u37 Z1908 37),(R Z2694 u124 124),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨Z284,Z4095,Z284,Z284⟩,Z1103,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨Z477,Z1386,(R u63 Z2385 63),Z3471⟩,⟨(R Z699 u94 94),Z1763,Z2606,Z3899⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),Z2753,(R Z3984 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476286 ok2476286)
