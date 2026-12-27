import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 100616656707747) (lf 1925325) (lf 17114718439)) (node (node (lf 112710479093893) (lf 123158187999296) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 1761367) (lf 2056315)) (node (lf 84023517438318590189256710) (lf 100617327796375) (lf 140202833862875) (lf 3227925)) (node (lf 53330676293663) (lf 1614019) (lf 4353927054535982596166) (lf 3244383))) (node (node (node (lf 4630585349) (lf 15436316774) (lf 4630585349) (lf 4630585349)) (lf 26940786647049) (lf 15906513101) (lf 15906709681)) (node (node (lf 1433745) (lf 15301640259) (lf 1433745) (lf 1433745)) (lf 12953460905) (lf 123709622509769) (lf 8188166204)) (node (lf 18143619768341) (lf 101716973658265) (lf 53332622934048) (lf 3211559)) (node (lf 11476967587) (lf 112713432342661) (lf 57731273498665) (lf 3219847))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 1712209) (lf 811059)) (node (node (lf 14026940557) (lf 14362001487) (lf 14026940557) (lf 14026940557)) (lf 12282405043) (lf 14967070875) (lf 1153061709118619886)) (node (lf 118759605084296) (lf 173727132655668) (lf 6913040483) (lf 3277117)) (node (lf 10773348927598900822020) (lf 1646665) (lf 128108474212521) (lf 1597575))) (node (node (node (lf 110510650499205) (lf 109963377180726) (lf 110510650499205) (lf 110510650499205)) (lf 11879620749) (lf 6107603027) (lf 974951)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 32988905898004) (lf 123160135155868) (lf 3260675)) (node (lf 1302559) (lf 35738289143856) (lf 59930162274341) (lf 3342663)) (node (lf 125906229436549) (lf 8560262142083443769540) (lf 1639370194860933196) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 12080873524) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 1925315) (lf 131407411994799)) (node (node (lf 139271) (lf 13422362691) (lf 139271) (lf 139271)) (lf 16040452267) (lf 531476438915366934) (lf 8523833451)) (node (lf 118207768879251) (lf 1107986675685277846) (lf 140202833862815) (lf 3227927)) (node (lf 53330676293649) (lf 1613893) (lf 4353927053985891008550) (lf 3178861))) (node (node (node (lf 9463472261) (lf 105564391079976) (lf 9463472261) (lf 9463472261)) (lf 468396903785332744) (lf 15906611405) (lf 1071986469257216176)) (node (node (lf 1433759) (lf 17046683715) (lf 1433759) (lf 1433759)) (lf 1581233) (lf 123159866687688) (lf 2089087)) (node (lf 17593863946260) (lf 833265998702641304) (lf 123710025212121) (lf 3195179)) (node (lf 15235080355) (lf 918844288368394372) (lf 7047258185) (lf 1278087))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 1433771) (lf 12396576851988690042896) (lf 2023651)) (node (node (lf 936845489248239752) (lf 15301640271) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499315) (lf 1810525) (lf 1148555360443678942)) (node (lf 14698127515) (lf 69823350956079) (lf 6913024035) (lf 3244351)) (node (lf 12148056227) (lf 44535120437257) (lf 7449976939) (lf 1695751))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 1062946280492531852) (lf 102157552558725185994768402) (lf 8523800663)) (node (node (lf 46732801122309) (lf 126458870415456) (lf 46732801122309) (lf 46732801122309)) (lf 12148162724) (lf 53332690034775) (lf 3350935)) (node (lf 2080595991) (lf 141300197695665) (lf 486444291670442020) (lf 3260747)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 15906676941) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 1597596) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 5436448837) (lf 17248936173)) (node (node (lf 253959) (lf 1597519) (lf 253959) (lf 253959)) (lf 35737416622121) (lf 122610110881991) (lf 2089211)) (node (lf 100615985488019) (lf 106115288719541) (lf 9371954918371161129118) (lf 3244321)) (node (lf 2617548835) (lf 46734143692805) (lf 9076870068535266394278) (lf 3162479))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 101716705222823) (lf 663631) (lf 1007735)) (node (node (lf 1187857) (lf 13422461000) (lf 1187857) (lf 1187857)) (lf 12953460881) (lf 1794139) (lf 572024230805094494)) (node (lf 101715094462601) (lf 16845725851) (lf 141302345474257) (lf 3244337)) (node (lf 55528088969251) (lf 56630687899719) (lf 15638257893) (lf 12080701492))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 1925291) (lf 123709085556881) (lf 2056403)) (node (node (lf 5570207763) (lf 17046683727) (lf 5570207763) (lf 5570207763)) (lf 1466515) (lf 53332555767885) (lf 17248821441)) (node (lf 981871590655615122) (lf 11732417495893667069982) (lf 15772475619) (lf 3178821)) (node (lf 11342749829) (lf 468418346611163144) (lf 8255299691) (lf 1106004))) (node (node (node (lf 6198790635083801870468) (lf 139650191573046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433647) (lf 981902380672499858) (lf 7986667575)) (node (node (lf 30238247673875) (lf 139653412798566) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 53332690001951) (lf 3162383)) (node (lf 6375858207) (lf 17181450416) (lf 8707908163813707907236) (lf 3211601)) (node (lf 56628540153895) (lf 745551) (lf 1957999) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 1278036) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 7315497029) (lf 16040927409)) (node (node (lf 647215) (lf 14362001475) (lf 647215) (lf 647215)) (lf 11879702697) (lf 9076798002144061571222) (lf 8255283261)) (node (lf 6715326495144419672198) (lf 106115288719513) (lf 53332690051105) (lf 3178789)) (node (lf 6644097059) (lf 97926090784102505085681668) (lf 9076870067985174806694) (lf 3309935))) (node (node (node (lf 73735) (lf 123156577386536) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 1712335) (lf 1007715)) (node (node (lf 3288604689) (lf 126457259802696) (lf 3288604689) (lf 3288604689)) (lf 3557187603) (lf 14967087323) (lf 572022031244836926)) (node (lf 101165338640520) (lf 16778608794) (lf 1153045214564942032) (lf 3195187)) (node (lf 55528088969221) (lf 127008023060679) (lf 15638257833) (lf 12886007872))) (node (node (node (lf 79791760533807327459983364) (lf 139650057355316) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250923) (lf 14027399313) (lf 1728691)) (node (node (lf 10403111059) (lf 15301640276) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 12839366271999406669900) (lf 3195139)) (node (lf 14765236378) (lf 35738356260913) (lf 59930162520101) (lf 3211591)) (node (lf 125905424130181) (lf 119311039013063) (lf 9224444023324234498218) (lf 15033491552))) (node (node (node (lf 9731940485) (lf 12885549120) (lf 9731940485) (lf 9731940485)) (lf 7449485359) (lf 50583239802948) (lf 16577781975)) (node (lf 47832447000599) (lf 531458844581576726) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 14966579351) (lf 565315) (lf 1892455) (lf 3277139)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 13892780056))))) (node (node (node (node (node (lf 286725) (lf 126454038577176) (lf 286725) (lf 286725)) (lf 127004935774371) (lf 1794255) (lf 16040911023)) (node (node (lf 13758472325) (lf 125357211287616) (lf 13758472325) (lf 13758472325)) (lf 11879702695) (lf 47834326425623) (lf 1040507)) (node (lf 84023517546408279781031942) (lf 135801968320663) (lf 123710025195679) (lf 3277077)) (node (lf 35736342700049) (lf 1630403) (lf 4353927054535982596134) (lf 3277151))) (node (node (node (lf 2483200005) (lf 17046929534) (lf 2483200005) (lf 2483200005)) (lf 57727649128457) (lf 14832738501) (lf 17248886961)) (node (node (lf 1695889) (lf 15302418532) (lf 1695889) (lf 1695889)) (lf 11879653521) (lf 123709622509721) (lf 8188035132)) (node (lf 13745439023113) (lf 106115288604825) (lf 436900847076114464) (lf 3227943)) (node (lf 12013838499) (lf 125907571875973) (lf 7047274569) (lf 10200743943))) (node (node (node (lf 1237127) (lf 105565196386356) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 53331750395977) (lf 679987)) (node (node (lf 11879456905) (lf 14362992726) (lf 11879456905) (lf 11879456905)) (lf 1482931) (lf 14698569883) (lf 1153061709118619870)) (node (lf 1269787) (lf 35738356211759) (lf 7181475939) (lf 3309885)) (node (lf 11342749859) (lf 44535120453701) (lf 15638012073) (lf 13422362631))) (node (node (node (lf 92919001325701) (lf 12214460470) (lf 92919001325701) (lf 92919001325701)) (lf 15906152589) (lf 5704933395) (lf 974935)) (node (node (lf 29138736029701) (lf 126458199326806) (lf 29138736029701) (lf 29138736029701)) (lf 101167217918116) (lf 121510666272924) (lf 3285391)) (node (lf 2214846487) (lf 35738289143840) (lf 486445941139456068) (lf 3162443)) (node (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 15906726117) (lf 17046683655)))) (node (node (node (node (lf 1335429) (lf 12215091254) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 1925339) (lf 140203773452463)) (node (node (lf 253969) (lf 13423370312) (lf 253969) (lf 253969)) (lf 16040452263) (lf 531472590289027094) (lf 8523833435)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 140202699612375) (lf 3277079)) (node (lf 10625612834976808763408) (lf 46734412161093) (lf 128108608413863) (lf 3195245))) (node (node (node (lf 11074084997) (lf 11274838056) (lf 11074084997) (lf 11074084997)) (lf 468400752277372936) (lf 14832738445) (lf 1153052362329948336)) (node (node (lf 1695903) (lf 17047249022) (lf 1695903) (lf 1695903)) (lf 1450129) (lf 123159866687640) (lf 69827243663423)) (node (lf 13745371906056) (lf 864792845495894168) (lf 123710025212113) (lf 3309867)) (node (lf 8338730055520019054755) (lf 1026930679425286276) (lf 7047258153) (lf 11274616839))) (node (node (node (lf 22541666164741) (lf 12080242740) (lf 22541666164741) (lf 22541666164741)) (lf 15772016811) (lf 12396644407632502292496) (lf 2023635)) (node (node (lf 1204243) (lf 15302516836) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 53332555817045) (lf 17249067233)) (node (lf 10671579283) (lf 69823350956063) (lf 15504023779) (lf 3277119)) (node (lf 15369281699) (lf 57729796874249) (lf 7315742819) (lf 1105999))) (node (node (node (lf 110511187435657) (lf 123157516910646) (lf 110511187435657) (lf 110511187435657)) (lf 129754184630412) (lf 14698602707) (lf 8523800631)) (node (node (lf 10182836929063844724740) (lf 139653010145376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12349513892) (lf 69825498701915) (lf 3178761)) (node (lf 6375596059) (lf 12953518256) (lf 486445941139210276) (lf 3293515)) (node (lf 56627600613411) (lf 8560262142083443753096) (lf 1941733) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 13423050824) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 6241787981) (lf 16040960209)) (node (node (lf 385031) (lf 1695939) (lf 385031) (lf 385031)) (lf 35737416572945) (lf 122609976533143) (lf 2056427)) (node (lf 118208171532435) (lf 101717107974313) (lf 9371950412022486253726) (lf 3277089)) (node (lf 3422855203) (lf 55530236715013) (lf 8781695141208057757862) (lf 3211631))) (node (node (node (lf 13221798021) (lf 13892911144) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 647239) (lf 974947)) (node (node (lf 2214731785) (lf 117661166649416) (lf 2214731785) (lf 2214731785)) (lf 1466419) (lf 6376104027) (lf 572024230805094462)) (node (lf 119307280507017) (lf 11946770586) (lf 9445746397716005191888) (lf 3260721)) (node (lf 55528894275619) (lf 98530627489893313900199942) (lf 128108608659657) (lf 12214255623))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 15771984035) (lf 14027432081) (lf 2056371)) (node (node (lf 3422740499) (lf 17047347326) (lf 3422740499) (lf 3422740499)) (lf 1482805) (lf 6510321749) (lf 141304291655872)) (node (lf 121506572230797) (lf 11732696719620923834398) (lf 15504007331) (lf 3195205)) (node (lf 15369314469) (lf 468418346611146760) (lf 16040960235) (lf 14362001415))) (node (node (node (lf 7379382255801213173892) (lf 12885450816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719403) (lf 51132995624981) (lf 17114783975)) (node (lf 47830433718291) (lf 34638307581975) (lf 69825498701855) (lf 3211535)) (node (lf 3468267126628559306774) (lf 140750441873584) (lf 1044961022799544484) (lf 3244369)) (node (lf 56628540137507) (lf 876623) (lf 69826438324327) (lf 13087473688)))) (node (node (node (node (lf 1089541) (lf 14362574934) (lf 1089541) (lf 1089541)) (lf 26940786663461) (lf 7315628109) (lf 17248936113)) (node (node (lf 9961593105864873607174) (lf 14362894422) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460911) (lf 9076770979996205891734) (lf 8255152189)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 53332689952801) (lf 3195173)) (node (lf 3422904355) (lf 97926681079912863791333380) (lf 1908841) (lf 3342703))) (node (node (node (lf 188423) (lf 125355600674856) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 1695943) (lf 1007699)) (node (node (lf 5436088337) (lf 139651399532616) (lf 5436088337) (lf 5436088337)) (lf 3691405347) (lf 14832853203) (lf 141304358887647)) (node (lf 118757524684936) (lf 137450900242586) (lf 1153045214564909264) (lf 3309875)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 128108608430249) (lf 548871))) (node (node (node (lf 79791760605864921497911300) (lf 105565330604086) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11476967565) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 945853788618670227) (lf 15435874388) (lf 945853788618670227) (lf 945853788618670227)) (lf 32988906012708) (lf 123709890977949) (lf 3219847)) (node (lf 120956816408716) (lf 35738356260897) (lf 59930430971973) (lf 3227975)) (node (lf 12148056197) (lf 114912455614601) (lf 1941613) (lf 15301640199))) (node (node (node (lf 10537279629) (lf 13893107776) (lf 10537279629) (lf 10537279629)) (lf 4228243499) (lf 50583239802900) (lf 16577781943)) (node (lf 47832446984211) (lf 531454995955236886) (lf 105785658228184424664121374) (lf 3326223)) (node (lf 122056462254230) (lf 581699) (lf 61029942616135) (lf 3342675)) (node (lf 88859811120685952419553286) (lf 1695949) (lf 13503584176538449985582) (lf 10201235480))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 1925327) (lf 17114718383)) (node (node (lf 13758603405) (lf 126456722931776) (lf 13758603405) (lf 13758603405)) (lf 16040468655) (lf 52232641372183) (lf 1007723)) (node (lf 87421443301523) (lf 828762948696850582) (lf 140202833862871) (lf 3326229)) (node (lf 53328528744465) (lf 1728707) (lf 4353900032388126785574) (lf 3318163))) (node (node (node (lf 4630683653) (lf 98967321215016) (lf 4630683653) (lf 4630683653)) (lf 216195324652584968) (lf 15906480325) (lf 1153052362330144976)) (node (node (lf 1302663) (lf 15435874371) (lf 1302663) (lf 1302663)) (lf 1450153) (lf 119311441666201) (lf 67077457805372)) (node (lf 18143619768329) (lf 864792845495992488) (lf 53332622835744) (lf 3260711)) (node (lf 11476983971) (lf 125907840311429) (lf 7047274537) (lf 10201653272))) (node (node (node (lf 1368199) (lf 12080144436) (lf 1368199) (lf 1368199)) (lf 1400875) (lf 53331750395921) (lf 549504032302579762)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 12148170915) (lf 16846119067) (lf 1153061709118554334)) (node (lf 10671595675) (lf 35738356211743) (lf 6778806307) (lf 3326269)) (node (lf 99517145063587) (lf 40136939708425) (lf 1049465172316979368) (lf 13422878792))) (node (node (node (lf 110511187370117) (lf 13893025846) (lf 110511187370117) (lf 110511187370117)) (lf 96768433094796) (lf 6107619411) (lf 974903)) (node (node (lf 46730922074117) (lf 139652339056726) (lf 46730922074117) (lf 46730922074117)) (lf 12349513906) (lf 123160135041180) (lf 3293443)) (node (lf 4228128799) (lf 35738289045536) (lf 486445941139456036) (lf 3195211)) (node (lf 1368103) (lf 8560226109437932765320) (lf 1941739) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 12886179904) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 1053962173398220994) (lf 9372022478413690945710)) (node (node (lf 385041) (lf 647235) (lf 385041) (lf 385041)) (lf 1071953480082866342) (lf 531476438915268630) (lf 17114816747)) (node (lf 118208171548823) (lf 1107986675685179542) (lf 140202699612319) (lf 3326231)) (node (lf 10625756950164884619280) (lf 55530505183301) (lf 131407143297191) (lf 3244397))) (node (node (node (lf 13221568645) (lf 13087604776) (lf 13221568645) (lf 13221568645)) (lf 468400752277356552) (lf 8707854109071898083468) (lf 1153052362061512880)) (node (node (lf 1695919) (lf 13422420040) (lf 1695919) (lf 1695919)) (lf 12953460905) (lf 119311374549144) (lf 69827243532351)) (node (lf 17593863946248) (lf 864792845361676440) (lf 141302345490641) (lf 3178801)) (node (lf 1351717) (lf 1026932878448541828) (lf 57731139051561) (lf 11275395112))) (node (node (node (lf 40134925950981) (lf 13893009460) (lf 40134925950981) (lf 40134925950981)) (lf 1400995) (lf 14027432137) (lf 2023603)) (node (node (lf 1543675923) (lf 15435874383) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 6510321755) (lf 17249067201)) (node (lf 14698143899) (lf 69823216672815) (lf 15772459235) (lf 3326271)) (node (lf 125906229436579) (lf 468418346611163204) (lf 7315742763) (lf 1695879))) (node (node (node (lf 110512261177481) (lf 125356540198966) (lf 110512261177481) (lf 110512261177481)) (lf 129753781928076) (lf 14430134419) (lf 7986798679)) (node (node (lf 10182981044251920580612) (lf 126459138850916) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1499191) (lf 53332690034719) (lf 3211529)) (node (lf 4228112407) (lf 140750441873584) (lf 1062977070778040516) (lf 3342667)) (node (lf 30239724216359) (lf 647245) (lf 1941709) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 1278031) (lf 1597587) (lf 1597587)) (lf 8486322024707362447494) (lf 7315529805) (lf 16040960177)) (node (node (lf 385055) (lf 688195) (lf 385055) (lf 385055)) (lf 1369121227842846736) (lf 9076798002144061571270) (lf 2056411)) (node (lf 118209782145171) (lf 101717107974297) (lf 1843297) (lf 3293473)) (node (lf 6644080675) (lf 55531042086981) (lf 9076843046387410583718) (lf 3244399))) (node (node (node (lf 882795696314450053) (lf 11274977320) (lf 882795696314450053) (lf 882795696314450053)) (lf 128105521160359) (lf 778319) (lf 974931)) (node (node (lf 3288473609) (lf 123158724870216) (lf 3288473609) (lf 3288473609)) (lf 3691421747) (lf 6241869907) (lf 572024230804963390)) (node (lf 119309428007063) (lf 16778674346) (lf 1013431976714764496) (lf 3309873)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 128108608659625) (lf 12214919222))) (node (node (node (lf 40134926082057) (lf 125356405981236) (lf 40134926082057) (lf 40134926082057)) (lf 11879669925) (lf 15101206729) (lf 1859795)) (node (node (lf 5570224147) (lf 14362001492) (lf 5570224147) (lf 5570224147)) (lf 33538661834773) (lf 6510321741) (lf 3162371)) (node (lf 10537353356) (lf 11732696719070564040734) (lf 1876069) (lf 3227973)) (node (lf 99517145063557) (lf 119310502125765) (lf 15906726059) (lf 14362402902))) (node (node (node (lf 7379454313395251101828) (lf 13087801408) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 46734814781461) (lf 17114783959)) (node (lf 30238650343447) (lf 279253416822489110) (lf 69825364451415) (lf 3244303)) (node (lf 10671579287) (lf 140750441873584) (lf 1062975421309026468) (lf 3293521)) (node (lf 56628540203047) (lf 876611) (lf 69826438324271) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 15033663584) (lf 1409359877) (lf 1409359877)) (lf 22542605918217) (lf 14027432133) (lf 17248919785)) (node (node (lf 1187975) (lf 15033172035) (lf 1187975) (lf 1187975)) (lf 1450159) (lf 9076798002144061472918) (lf 7315628093)) (node (lf 7896026205551422750854) (lf 106115288703145) (lf 53332555735073) (lf 3227941)) (node (lf 3615787041520735256611) (lf 97926681115943859833552900) (lf 7047274597) (lf 3252619))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 1827023) (lf 1007667)) (node (node (lf 5436219409) (lf 688207) (lf 5436219409) (lf 5436219409)) (lf 3691405331) (lf 16846135515) (lf 140204310388959)) (node (lf 118759605084310) (lf 137450900242586) (lf 1153045214430691536) (lf 3195197)) (node (lf 10773132748219717271556) (lf 8486430125394151096454) (lf 15638241481) (lf 1597447))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 15906201765) (lf 1728595) (lf 2023543)) (node (node (lf 29138736029715) (lf 17046683732) (lf 29138736029715) (lf 29138736029715)) (lf 32988906012692) (lf 123709890863261) (lf 3227907)) (node (lf 120956816408716) (lf 35738356162593) (lf 59930430971941) (lf 3260743)) (node (lf 15369412773) (lf 128107668906183) (lf 7315742821) (lf 15301927012))) (node (node (node (lf 13758505101) (lf 12885590080) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 46734747664404) (lf 16577650871)) (node (lf 47832447049751) (lf 531458844581478422) (lf 105785658223678075989245982) (lf 3178773)) (node (lf 35736342749209) (lf 680003) (lf 61029808365639) (lf 3277149)) (node (lf 88859811120685952352403462) (lf 1679555) (lf 16040943847) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 11275567144) (lf 1106053) (lf 1106053)) (lf 127005338443943) (lf 1794243) (lf 140203773485287)) (node (node (lf 918820095555379332) (lf 139650862661696) (lf 918820095555379332) (lf 918820095555379332)) (lf 11745452199) (lf 531476438915366982) (lf 1007707)) (node (lf 100615582834835) (lf 1107986675685277862) (lf 123710025162911) (lf 3211543)) (node (lf 53330676293657) (lf 1859779) (lf 4353927054535982366758) (lf 3342687))) (node (node (node (lf 4630814725) (lf 100066832859176) (lf 4630814725) (lf 4630814725)) (lf 468400752277372964) (lf 13758931085) (lf 1153052362330144944)) (node (node (lf 1433735) (lf 15436636262) (lf 1433735) (lf 1433735)) (lf 12953460881) (lf 123709622395033) (lf 7248511036)) (node (lf 18143619751945) (lf 864792845495992472) (lf 53332488618016) (lf 3309863)) (node (lf 12013854883) (lf 1026932878649893058) (lf 57731273269289) (lf 1277959))) (node (node (node (lf 1630343) (lf 13087703092) (lf 1630343) (lf 1630343)) (lf 163834346455083) (lf 53331750363153) (lf 2056439)) (node (node (lf 14027202705) (lf 15034081376) (lf 14027202705) (lf 14027202705)) (lf 12148170899) (lf 9224371956933029675162) (lf 1153061708850118878)) (node (lf 10537361555) (lf 69823350956087) (lf 7181492323) (lf 3211583)) (node (lf 125905424130211) (lf 44535120453641) (lf 1925227) (lf 647175))) (node (node (node (lf 110512261111941) (lf 12214501430) (lf 110512261111941) (lf 110512261111941)) (lf 129754184630436) (lf 5839151123) (lf 8523800679)) (node (node (lf 46732801155093) (lf 125359358771296) (lf 46732801155093) (lf 46732801155093)) (lf 101167217918116) (lf 1826911) (lf 3326211)) (node (lf 6375612447) (lf 35738154827808) (lf 468429893160960036) (lf 3244363)) (node (lf 25841275035683) (lf 8560262138234951729288) (lf 15906726117) (lf 10470227992)))) (node (node (node (node (lf 1204359) (lf 1278019) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 1679437) (lf 16040960233)) (node (node (lf 647185) (lf 1695811) (lf 647185) (lf 647185)) (lf 1450033) (lf 119311441748167) (lf 17114816731)) (node (lf 118209782161559) (lf 1107986125593821334) (lf 140202699579551) (lf 3178785)) (node (lf 10625756967207516225552) (lf 55531042054213) (lf 9076870068535266394310) (lf 3260781))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 128104447402149) (lf 1695823) (lf 1153051262549885104)) (node (node (lf 927837191354318982) (lf 13893173320) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879653521) (lf 123159866572952) (lf 69826438225983)) (node (lf 17593863929864) (lf 12013887643) (lf 141302345474265) (lf 3211569)) (node (lf 29139809902627) (lf 1630279) (lf 7047028777) (lf 12080021511))) (node (node (node (lf 22541666230281) (lf 12080283700) (lf 22541666230281) (lf 22541666230281)) (lf 15771984035) (lf 15101206733) (lf 2056419)) (node (node (lf 3422724115) (lf 15436734566) (lf 3422724115) (lf 3422724115)) (lf 1466531) (lf 6241869909) (lf 141304358772929)) (node (lf 14698111123) (lf 69823216672799) (lf 15369789603) (lf 3350935)) (node (lf 12148088997) (lf 468414498119122952) (lf 7449960547) (lf 688135))) (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 129754184581260) (lf 14698569875) (lf 7986798647)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 34638307680279) (lf 69825498701911) (lf 3227913)) (node (lf 6375596055) (lf 17181450424) (lf 1062977070778040484) (lf 3178833)) (node (lf 56628003282983) (lf 745549) (lf 15906676941) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 1695900) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 6241755205) (lf 16040927441)) (node (node (lf 647199) (lf 1597524) (lf 647199) (lf 647199)) (lf 1369129474381430800) (lf 8191327264458147414166) (lf 8255283293)) (node (lf 118209782210711) (lf 106115288719529) (lf 53332690051153) (lf 3326241)) (node (lf 3422871587) (lf 55531042021381) (lf 9076870068535266164902) (lf 3285391))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 128104447402121) (lf 909391) (lf 974899)) (node (node (lf 5435957257) (lf 125357748158536) (lf 5435957257) (lf 5435957257)) (lf 3557187619) (lf 4501428942933745877018) (lf 572024230268092478)) (node (lf 119309428007049) (lf 16778674330) (lf 1153045214564942040) (lf 3326257)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 15638257865) (lf 12885426183))) (node (node (node (lf 79790579942186610048679940) (lf 126455917625396) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879669901) (lf 123709085524113) (lf 1859763)) (node (node (lf 3025491222364862709779) (lf 15033172052) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140480991253) (lf 6241820749) (lf 3187075)) (node (lf 120956816408716) (lf 1581121) (lf 59930162520133) (lf 3342661)) (node (lf 125906229469349) (lf 110514274869385) (lf 16040943787) (lf 15033171975))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 4228259887) (lf 51132995510293) (lf 17114783927)) (node (lf 47830836387863) (lf 531458844581576742) (lf 69825364418591) (lf 3260687)) (node (lf 14966579355) (lf 1597507) (lf 1062977070777794724) (lf 3342673)) (node (lf 88858040197222780681601030) (lf 876635) (lf 69826438291503) (lf 10201194520)))) (node (node (node (node (lf 2483101701) (lf 15302099044) (lf 2483101701) (lf 2483101701)) (lf 26940786663433) (lf 14832771277) (lf 15906709713)) (node (node (lf 1302673) (lf 15033983072) (lf 1302673) (lf 1302673)) (lf 12953460911) (lf 9076798001593970114710) (lf 8188166236)) (node (lf 1253401) (lf 106115288703129) (lf 53332622934096) (lf 3309861)) (node (lf 11208532131) (lf 125907840344261) (lf 57731273498697) (lf 3187075))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 1958095) (lf 811091)) (node (node (lf 9731940489) (lf 1695828) (lf 9731940489) (lf 9731940489)) (lf 11289650596080848748562) (lf 14832853147) (lf 9445881521099734106334)) (node (lf 972878684850667656) (lf 4362575925) (lf 1859683) (lf 3244349)) (node (lf 10773348921001831055364) (lf 8486466157489704943750) (lf 15638241449) (lf 1105987))) (node (node (node (lf 92918464454789) (lf 13087719478) (lf 92918464454789) (lf 92918464454789)) (lf 15906201741) (lf 5839167571) (lf 1040503)) (node (node (lf 46730922074131) (lf 123159664394326) (lf 46730922074131) (lf 46730922074131)) (lf 29140413874196) (lf 123160135155916) (lf 3252619)) (node (lf 14765236364) (lf 35738221944865) (lf 57731139018789) (lf 3293511)) (node (lf 15369281669) (lf 128106595147913) (lf 7315693645) (lf 15435874311))) (node (node (node (lf 10537246853) (lf 117660629778496) (lf 10537246853) (lf 10537246853)) (lf 7449468967) (lf 50583239688212) (lf 1144050110474928310)) (node (lf 84022336846697872777953286) (lf 101717107859607) (lf 123710025195735) (lf 3195157)) (node (lf 53328528793625) (lf 811075) (lf 61029808136231) (lf 3211615)) (node (lf 96218610196643) (lf 1794253) (lf 17114718443) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ce244864305f1 0x23d607e84f1068a 0x7c42c1864105ed 0x1026204801891ef) (w 0x23e62dc82090481 0x23ee0e281d50031 0x16ac45c8209105d 0x7742e248fd8b3a)) (q (w 0x1e7c39648ff839e 0x240604d82950de2 0x1ba437349038172 0xa3c1b04905800a) (w 0x242620584e2920f 0xfe436e879d0ecd 0x3bc17c490b800a 0x243e15a82dc921b))) (q (q (w 0x1b7e00286df0db9 0x1b64488c7a10de5 0x196a489c0050136 0xc741b6491588de) (w 0x246603d826e922f 0xd8a48dc45b0a71 0x6dc16d491d830e 0x248633b86c2923f)) (q (w 0x23da491c5eb0add 0x7742b748f78cde 0xe2423e49258bd6 0x24a60d682da924f) (w 0xc9a495c1f105ed 0x11cc458492d826e 0x15bc45b85410c8a 0x19bc35086a30bb6)))) (q (q (q (w 0xad416e82db035a 0x204a497c8611092 0x4c4057817b028a 0x8ec11e80c5064e) (w 0x22bc2ed82a50c5e 0x22d2062c1ad0f8a 0x132429b88b109a6 0xb6c06286a7125a)) (q (w 0xdc44308849056a 0x20bc152823b047a 0x18e42c181e503e2 0x192433785f1125e) (w 0x212415a82db035a 0xaa41b840c590c2 0x31419f8877125b 0x69410b40c59092))) (q (q (w 0x22e430280c4925f 0x1b0c49086c50c02 0x24c605f826e818b 0x1f14039802904dd) (w 0x1ce08280da8053 0xcf40d5814b0031 0x640a583369267 0xa40318933049a)) (q (w 0x22bc4458931015e 0x8dc32686490f8a 0x103404180188053 0x9bc0a5814d049a) (w 0x22bc4458337066a 0x32211bc64d0f8a 0x2bc409893180f6 0xa43e288af046e))))) (q (q (q (q (w 0x1b543cf87888053 0x6d420d80050bc2 0xcfc35082db0d46 0x24ce1b88876846f) (w 0x18e42a38549046e 0x155417d858301f6 0xa441785c503e2 0x22e433788890f86)) (q (w 0x22cc4308849056a 0xcfc49940298cea 0xad401481ad05b6 0x17c436188611092) (w 0x248430085ff0c0a 0x31430786190c2e 0x1ba437d40298d8a 0x8de3b080c58136))) (q (q (w 0x185e12088ff0471 0x90c374c5bf116d 0x85c2c181c50a82 0x19bc3e2861703ca) (w 0xbea30bc8b910c2 0x1bee33785830c82 0x1406588fb05d1 0x1f1444588890f86)) (q (w 0x24d607288b09267 0x22d422d84ad0a75 0x24cc49a8129030e 0x26c37986db0db2) (w 0x47c07c82f9068a 0x2c445988ad0f86 0x1a419086169267 0x59c0964617855e)))) (q (q (q (w 0x1bac379805b0136 0x1b5436c86d70db6 0x11f44584937800a 0x24dc49a812b0042) (w 0x24cc32182bd0912 0x22243e181f503e6 0x2c410c866f115a 0x3e437d88b301f2)) (q (w 0x245c43b86170fea 0x22e443088b3055e 0x1f0e0a283368c2f 0x1e7c37549179026) (w 0x16e04d805b0de2 0x2ba499c2ad06e5 0x1f144578617122e 0x6b42b746178c9a))) (q (q (w 0xa3c30c8615044e 0x245e0ee82e88c33 0x7c42c18541116e 0x193433a8617105e) (w 0x19bc30285f10d86 0x180445c892110c2 0xdca014c0290d8a 0x20ba30bc2ad0646)) (q (w 0x185e45c86170b4a 0xa4490c5a51171 0x8f249ac6c50c02 0x2bc0348335125e) (w 0x1a9c26484c7029a 0x15bc21285db081a 0xb6c0d682a50ae6 0x1b0c324864b0c9a)))))) (q (q (q (q (q (w 0x167415a833f116e 0xc6c19088611092 0x17fc3e288af1116 0x185c43b859b1172) (w 0x1b1430286010052 0xcf249bc935105e 0x24bc20680af029a 0x90c11d842500d2)) (q (w 0x6b415285730ade 0x22bc445833f05b6 0x24e632686490f8a 0x193449dc1d705cd) (w 0x212415a8938927b 0x181433b8861127a 0xb8a49cc6010bfe 0x24e4361493d8586))) (q (q (w 0x24dc49a882f0b36 0x167445b861710ee 0xa436286011172 0x185e26d840c8053) (w 0x51c19d493589ba 0x24e60f88582926f 0x148249fc4e70d61 0x16d42c8494189de)) (q (w 0x169411349438a96 0xb1c172494583e2 0x25261a38360928f 0x1d924a5c0ef01b5) (w 0xfe44a6c6f30f42 0x1e5c392494f8136 0xc7c19088288e4b 0x1ba6374882e92a3)))) (q (q (q (w 0x23ea4a9c5bd10a9 0x2ba47dc88b0f8a 0xfa24aac7d1117e 0x225c00c495788aa) (w 0xc841918842912f 0x256e152823c92b3 0x257619182a10471 0x8f2394c7a10e51)) (q (w 0x16524afc1d30b82 0x19d424c49618772 0x1154368862e92c7 0x11f24b2c5eb0552) (w 0x714171496788be 0x10e421d83e892d3 0xc14326830c92d7 0xb7a4b6c205061b))) (q (q (w 0xe0c1f3496f856a 0x1b024b8c0190702 0x16742b349738cee 0x7fc11e49758a82) (w 0x25de4ba888283ff 0xc244bcc647066d 0x1d763cb875c92f7 0x8fa4bec6010d81)) (q (w 0x19dc184497f8412 0x73c15282429303 0x26160e482e29307 0x15b24c3c1c905d1) (w 0x71c11f49898a96 0xb4416780189317 0xa940e98242931b 0x26461268266931f))))) (q (q (q (q (w 0x90a4c9c205015d 0x14f24cac241033e 0x2ba4cbc455094e 0x13bc35a49998532) (w 0xb240a2897a9337 0x2676126833a92f7 0x11fa4cfc0b506cd 0x194424c49a189a6)) (q (w 0x26960a280ae9347 0x269e28286750d85 0xdaa4d4c4550a69 0x5140bd49ab855a) (w 0x26be2e18240935b 0x16524d8c25f02b5 0x1d941fc49b38cf2 0x26de2a7856e936b))) (q (q (w 0x127a4dcc1cf05d1 0x17ac2bb49bb8772 0xdca4dfc1d3137b 0x9244d249c18da2) (w 0x271612483349387 0x271e4e287c3015d 0x4ea4e4c63d0d45 0x18f435a49cb894e)) (q (w 0x18c435b49cd8c6e 0x190c23e46b78d72 0x39c4e7c2dd0d73 0xf3c05b83cc93a3) (w 0x275622f848893a7 0x275e0bb84c10a21 0x27662e485cf0ac5 0x276e05a80b306c9)))) (q (q (q (w 0x27761c083870ae9 0x1b224efc6830d41 0xeea260c3370982 0x1b624f0c3bf0b76) (w 0x15042b249e38f42 0x43c1dc849a93cb 0x1b5c3b183f893cf 0x1d8c3cf87508daf)) (q (w 0x11e41fc80e90736 0x18ec343868508f6 0xa7c05749e98d3e 0x193c360429f8562) (w 0x15342b642b18b1e 0x11ac24a49eb8bc6 0x624f7c4ff13db 0x1bf24f8c1df0396))) (q (q (w 0x1407686d50f3e 0x27d60ec823e93e7 0x27de37b87970e95 0x10324fcc09b06aa) (w 0xcda4fdc4290baa 0x39c17049fd8592 0x7c42d3822893ff 0x16840f882269403)) (q (w 0x159431c86a09407 0xec01e82fa940b 0x24ae337892a940f 0x19e41dc85b30b29) (w 0xb41d44a098a96 0x8fc2b78573084a 0x18e42b24a0b83b2 0x283e1d18572941b))))))) (q (q (q (q (q (q (w 0x9ba508c0550255 0x1b8c3b44a13810a 0x1da63be86e387f2 0x18ba3bec201060d) (w 0xa3c1b54a158b86 0x2866073847c942f 0x15ba50dc08502bd 0xc6c1844a1d8b6a)) (q (w 0x15ba510c10f143f 0x23c2511c64f0b82 0x1540974a258cc2 0x28a60878308944f) (w 0x259a515c38f08fd 0x18fc23e4a2d871e 0x61c0944a2f8ace 0x28ce024822c9463))) (q (q (w 0x126a51ac1e5044d 0x19443238a37821e 0x28ee2a085629473 0xfe251ec45f08f1) (w 0x19944384a3f8ece 0x290e1d7858e9483 0x15ba522c65305d1 0x16f42b64a478b62)) (q (w 0x11ea525c39f1493 0x8241834a4d88be 0x2946042826c949f 0x26a529c5410b01) (w 0x1b6e36d8a558de6 0xbe252bc3b10b09 0x8aa52cc0f90ce2 0x190c23d4a5b83ca)))) (q (q (q (w 0x28ea52fc2df14bb 0x6dc4b74a3b871e 0x3d4078891294c3 0x299631d847a94c7) (w 0x27bc2c785510819 0x134c23d4a678772 0x151c2a4890a94d3 0x29b603783e694d7)) (q (w 0x4ba537c64d05c5 0x19542cc4a7181ce 0x29d622383d094e7 0x1a9a53bc2b505f5) (w 0xb0c1744a798bb6 0x29f63b683f894f7 0xbaa53fc33f110d 0x253404d4a81863a))) (q (q (w 0x12742358510929b 0x10ac26f4a838936 0x2a160ac81550976 0x2a1e33986010b1d) (w 0x1a9c34f82d91419 0x1bba506c4d314d2 0x3c409546ef8f3a 0x2a2e077848a9513)) (q (w 0x2532546c0e70315 0x1d524a6c3f902ca 0x1b540024a8f8f3a 0x1a141fc46d58f3e) (w 0x1ec0af4a918d0e 0x2a5634186b49527 0x2a5e23284e9090d 0x56254cc9c905b9))))) (q (q (q (q (w 0x2a7600c8a9b828e 0x6aa54fc1c303a2 0x9341324aa1849a 0x297416e4aa38386) (w 0x2a962a58a8694bb 0x1a8a553c0ef0931 0x18dc16e4aa98d06 0x27d603389f49557)) (q (w 0x138627283ff09c1 0x137a272c9c905b5 0x101c26f4aad8816 0x117c2454aaf87fa) (w 0x2ace31d84789563 0x10e43164ab58d46 0x15342b74ab7887e 0x10044844ab98bc6))) (q (q (w 0x1b1c32386c49213 0x1b1e03480c88d8b 0xb6a55dc10d015d 0x16bc3e24abd856a) (w 0x24844174abf8f5a 0xe041c183e09243 0x16bc2d1883c9583 0x24d440349219242)) (q (w 0x10f43624ac3905a 0x17c449f4ac5887e 0xee42a5858f093a 0x107c1f04ac78cf2) (w 0x2aec24e4ac98846 0x103429584570c12 0x27bc56483e914ce 0x182625386790772)))) (q (q (q (w 0x2892533c0ef0911 0x12e424a4a258cbe 0xee456484df0976 0x103255dc4a50cf2) (w 0x18b431784290ba6 0x2b3608381389597 0x15da567c31906dd 0x42c4c94ad18b7e)) (q (w 0x2aa24c9c309060e 0x9244974ad38992 0x74c4af8267125f 0x22142ce82a51106) (w 0x182455d4ad58f72 0x220c0e985708c13 0x19141c4855b0a7e 0x182443f845f08f2))) (q (q (w 0x1a0c34f85db15aa 0x1ee443d88750992 0x1bc42d86650b36 0x15c625c86c88ab7) (w 0x18a422a841f09be 0x1a442cd82a50c02 0x15c420646098ce6 0x21ec43a86010bca)) (q (w 0x182421486730d22 0x220c2f58ad48ae3 0x221c2b888850b3a 0x216c15a806f0ab6) (w 0x1a7c2ed85768ab7 0x157c31d83891106 0x25bc23d847f035a 0x13242ad87ef01ce)))))) (q (q (q (q (q (w 0x11ea2adc85b0b36 0x18e431d856505b2 0x176c26486a70d3e 0x157c2f588828abf) (w 0x15c608484988abf 0x182631f84750acd 0x11e434c85570c89 0x283616c8609141a)) (q (w 0x1a9c55a856105b5 0x158431d869e9577 0x28344b7847f08f6 0x2aee33282b51576) (w 0x103456ac2510669 0x21ec43a880d09b6 0x54c4c6833a95af 0x9441368ad980fe))) (q (q (w 0x203426e84db081a 0x21ec43a896f035a 0x7441364adb8f72 0x1a4c56b898d00fe) (w 0x137426d840d04a2 0x2b5e3dc887b10ea 0x263456ec4bf066d 0x288c21183a309be)) (q (w 0x2aec44181d30aee 0x1ee443a8ad71102 0x13242ad880d0abe 0x1a4c206455b90b6) (w 0x156e2e1855a8abf 0x220c2ba84230abd 0x6b40db864f097a 0x21ec43a896f15b6)))) (q (q (q (w 0x2b6e0db82de95af 0x10a440685e50c2d 0x185e43d887515ae 0x1b9c1cd874f0ead) (w 0x1a7c56bc0050832 0x11fc23d863b08c6 0x2aec4b781af036a 0xf0426486171102)) (q (w 0x2ad230bc8730f6e 0x3a416c81af15ae 0x1e342f04ad781c2 0xe6c2e587550f3a) (w 0x1d5623a84190c8a 0x8a40778049027d 0x28244424adf85f6 0x129456f81e503e2))) (q (q (w 0x1d5423c845f10fe 0x132456b84e50d32 0x199443987b70782 0x39c3f780e9056a) (w 0xcda272c8830c2e 0x55403f8ad7931a 0x103c34084df097e 0x132427289e90d3e)) (q (w 0x21e443988750782 0xcd2272c80d0f72 0x21d41288693131a 0x10340a080650f72) (w 0x27a626e84db094e 0x203443d887509ca 0x139630b80e70fde 0x139455d89e91101))))) (q (q (q (q (w 0x185c073880d0fde 0x139643d88750992 0x185e2f589f10add 0x191c2b782550bb1) (w 0x185c00982110b22 0x11542fe8629053a 0x152c2f584df081a 0x166c211856c8c2f)) (q (w 0x1694442854b0bd6 0xc9427285ab1106 0x156c414885b05a6 0x2b7e2a5856e93d3) (w 0x77c3dc887515ad 0x185c25e84bf15be 0x1ee443d887513d2 0x17ac2d288850b36))) (q (q (w 0xc9427285ab1106 0x156c414885b05a6 0x156e15a891e89cb 0x185e2ff85e50c55) (w 0x27a62db86010c59 0x10c02089cb0f49 0x2b7e368892c95af 0x17841cd8a8f0f19)) (q (w 0x11ec20c855701d2 0x2b8622f8a3d0c8a 0xdc21d6c3810759 0x1ec2714ae38da2) (w 0x2b2a572c0c90856 0x17b43154ac19582 0x2ba603d815495cf 0x24c2575c2b505ed)))) (q (q (q (w 0x1994434493188b2 0x100c26f4aed8cc6 0x12f456e4aef87f6 0x55430189a495bb) (w 0x26962f6842b0c52 0x2b740aa807f1319 0xefc1f24af1897e 0x107c2118931134a)) (q (w 0x2abc2708af109be 0x270c13549a595de 0x137c21581551387 0x2bbc55784e115e2) (w 0x24c44d2861d15e7 0x172c57049a589c2 0xad422f869f0c8a 0x1f943da87d50d06))) (q (q (w 0xdc436689a50f7e 0xf0426484a515da 0x24aa4d2cadf0552 0x10a426f4af5856a) (w 0x13845788af315ef 0x13844988af3955e 0x10c09d4af98552 0x2b7c4d28af915f7)) (q (w 0x2be61548af2934b 0x2b7c4d2804100d6 0x2bf60a28154934b 0x24c2520c65f1481) (w 0x194c1994aff8552 0x180415843398672 0x39c0d68a5e8563 0x1143d2823d1603)))))))) (q (q (q (q (q (q (q (w 0xaa426485c315e6 0xdaa57fc4e115fe 0xaa457f8b038652 0x2bfe56f89a505a6) (w 0x10457c806d1605 0x2b7c4d282a915fe 0x12142c249a585a6 0x2bfe179848a95f3)) (q (w 0x26a37bc7970ded 0x2c0e1a989f793ee 0x51419c825702a9 0x2c1e077813c960b) (w 0x2c2633c83b90939 0x233a38dc7a10e35 0x192c24e4b0b83e2 0x10e429d4497892e))) (q (q (w 0x181c360449d887a 0x13964d284e4961b 0x1a426f841f15c9 0x1ee45578af315e2) (w 0x51c4f849a589c2 0x1ec587c15504de 0x13843dc8aaf15e6 0x16bc55d88830bd6)) (q (w 0x220426489a51052 0xa7458280ae934b 0x2bbc4d28b058556 0x2ba4d2c4e10f72) (w 0x12ec4c6801900e6 0x54c03f8249049a 0x9bc13384df00f6 0x13845778aaf1426)))) (q (q (q (w 0x1bc43cf870e80e7 0x2c4e04d818b1623 0x64057811301b5 0x1fc124824d131a) (w 0x9bc133807b02a6 0x44e2708aef155e 0x8ac0c281ed14c5 0x15450881af14e2)) (q (w 0x44c14782a51052 0x21fc2ed85770b36 0x117c1c483910d3e 0x220c0d6845d0c76) (w 0x28ac4b78a6908fe 0x22044d287ef01ce 0x21e43dc885b10ee 0x139426487b710e6))) (q (q (w 0x16ac2d4882e8227 0x93413549a59576 0x2b9402e84290032 0x137c0aa841f028e) (w 0x2abc5798af100f6 0x152c2c94b1589c2 0x24ac35987e10be2 0x15da58bc047008a)) (q (w 0x1cca58cca130752 0x40414b870b0f2e 0xbec500822700a6 0x26ca58dca0703e2) (w 0x38458d87e10a96 0xd3458c81ad14be 0x1c15a8b17069e 0x12043e28047008a))))) (q (q (q (q (w 0x2b74326849e9367 0x2c6a58bc4bb0972 0x284c0d68a5f01c2 0xd3c1a68b1709be) (w 0x26cc2d887e11256 0x13241b886cd0fca 0xad408f84e1155e 0x12043e280470086)) (q (w 0x1eb455f869f0bb6 0x10c020813b0952 0xc8c3ec89a50fba 0x269658a84c906d6) (w 0x9144d9c1e90339 0x1b7413581ad000a 0x1e74214842b1426 0x2a4458b876709be))) (q (q (w 0x11e407480e10716 0x269431c863b14d2 0x1f143d6813b0952 0x1efc02080470fb2) (w 0xc8c58a80430f96 0x13842648a0706d6 0x139458a87b5056a 0x74400c46dd8226)) (q (w 0x51c55184291426 0x2bc40aa832909be 0xb4c579807b06d6 0x14423b3c4e1155e) (w 0x125c24d84b90cea 0x29a422e845f0faa 0x2943ec87a501ce 0x12bc3b38043008e)))) (q (q (q (w 0x13940898aef0dba 0x152c33c85988dbb 0x1a4433a86c88ecf 0x44c15486dc934b) (w 0x147c1e184868dbb 0x2a8e588809a9523 0x21b44f8829f00e5 0x5140a38479071e)) (q (w 0x137c214842b02aa 0x2bbc55784c915e2 0x39c3f687b509c2 0x218431a811314d2) (w 0x1b74332886b09ca 0x28f42778a9080e7 0x182423c411388be 0x220c2d4838f0dbb))) (q (q (w 0x297c0aa814713e2 0x2c463dc8875035a 0x2c4458ac5e504d9 0x24d4128869315b2) (w 0x21ec3dc8877101a 0x1cc27284c910ea 0x13dc27a894e89cb 0x118c230890a95b3)) (q (w 0x297c23d81b5035e 0x139456f8072962f 0x13962df883280e7 0x2b9258cc0e7121d) (w 0x6420f8ae58056 0x27ec0a384df04de 0x2b74155807b049a 0x1a444e38335066e)))))) (q (q (q (q (q (w 0x1cc5778aaf0592 0x2c4450949fb8f72 0xb2456e84df0856 0x1a0c34f85db00e6) (w 0x2c1426489fb110e 0x1832588c7b915de 0x18ac13585b70512 0x100420f842b1596)) (q (w 0x2bbc5578add09be 0xb545064acb8592 0x220c2d581b714be 0xccc21182550aea) (w 0x193c25e814509be 0xa7441489c7015e 0x21dc56582a50556 0x2aa434f85db1622))) (q (q (w 0x22043dc8aef0992 0x221c32f86830da6 0x12f603982c913f6 0x2c3c0f18ae504dd) (w 0x68420f8aaf15e6 0x10ac214826b1426 0xb4c1b5831709be 0x27ee15482c915ba)) (q (w 0x1e92506c0e714bd 0xaa418c8a131602 0x27ec0218045060a 0xb2456e84df0852) (w 0x39c54c49fb8992 0x107c214862a955f 0x12f44fd80729597 0x1fa40db8800897b)))) (q (q (q (w 0x2b962ff86c093f7 0x2b52579c6cb0d81 0x2c3e1648b018d26 0x14c631385310c51) (w 0x21ec43a8b0f1269 0xc1249ac073097a 0x2c461648043008a 0x43c24b4b1d815e)) (q (w 0x12f456f8934963f 0x24d62d58882897b 0x2702590c4bd1019 0xc3a4e0c4e10632) (w 0x10c02287e50cee 0x6b450687e69647 0x138c214842b04de 0x270426482c915ba))) (q (q (w 0x10a4215826a89c7 0x19f408b83089383 0x2c8415484e2964b 0x1252039c073097a) (w 0xef435884bd89ce 0x1e5c38944e3895e 0x129c4d447338e66 0x1d943d087929353)) (q (w 0x1ad23b2c3f90bf2 0x1ac4984b2189ce 0x41423780da9263 0x2bc00c840d028a) (w 0x9241268251131a 0x9bc1338a1300fe 0x2c9e3498334820b 0x416137807b0209))))) (q (q (q (q (w 0x10340a489b10671 0x157a4d8c5ed0bca 0x263419c83350292 0x2ca603f825f0abf) (w 0x157a4e1c9c302b5 0x270c042807f04b6 0xcd2082c1051526 0x26c408249c3849a)) (q (w 0x21ec43a8073020b 0x79417d4b2b8f72 0xa740574b2d81de 0x2c145954b2f8556) (w 0x157a582c87b0f72 0x157e042825700fe 0x26340a38695066d 0x94403f8019081a))) (q (q (w 0x99c509826f049a 0x57c0428b28931b 0x25bc0d6898d931a 0x1ee443d887500e6) (w 0x2cba594c7ef01ce 0x21ec595c15b028a 0x1cc594855f0f72 0x2c143dc887b10ea)) (q (w 0xb7a582c80d10b6 0x1782594c5650c82 0xfe43b1879f0f12 0x10340a483328ec7) (w 0x26340af808504b6 0x2034199c2c9161e 0x1ee443d887500e6 0x1a0c34f4b05960a)))) (q (q (q (w 0x2cce32085649663 0x164259ac5ed04d5 0x157c5954b378c9e 0x21ec03987b9160a) (w 0x1b2c4cb455f90ea 0x2c1607382dc932f 0x297a2afc55f1019 0xe3c2b54b2b89a6)) (q (w 0x2cee1c783cc9673 0x6b40db89dd1145 0x7942f8828c93bb 0x163a59ec2f70d66) (w 0x19e43018b3f8b62 0x16bc58d889b114e 0x9c41c183870226 0x44c524888a8227))) (q (q (w 0x99c0f18b3d069e 0x5640a280af0492 0x2a4c4ee8b2b01c2 0xad43418b310bb6) (w 0x217c455882d09a6 0xe040068017113e 0xb4c5208105070e 0xdac191811f00e6)) (q (w 0x134c34f41058abe 0xdc436681048227 0x16ac55d41058abe 0x93c1334a4989a6) (w 0xbe40b78a94849f 0x7c41144abb869e 0xdc436881049637 0xc641b541058abe))))))) (q (q (q (q (q (q (w 0x4162af8105167b 0x26425a0c32306d5 0x1fc0a3801913e2 0x232c2f5815f02b2) (w 0x224c5a088331492 0x1b4429c49f1918e 0x10e421e89f11687 0x27c459e886493e3)) (q (w 0x4162af8073020a 0x227c45586830225 0x26324d8c5db1362 0x176c089498d953e) (w 0x2bc124863b04ce 0x11ec03d8145035a 0x39c0af8159141a 0x263444f87f309a6))) (q (q (w 0x2636169836b0652 0x26324f8c05f0471 0x2636082855f00e6 0x26364c68ae30abd) (w 0x15d254fc6d90009 0x2d1e24f8b458c92 0x9bc126807f1539 0x18ec08985db04ce)) (q (w 0x2a760d6889314d2 0x25bc54e8b43118d 0x10e443287f901ce 0x157c039898d087a) (w 0x26c44ee498d820a 0x1b44348889f1656 0x20b40af807b138e 0xdac3f9831701ce)))) (q (q (q (w 0x1cc19982c906e2 0xcce4c681050abe 0x17242de85b109c5 0x138e58b85770cfa) (w 0x1b7a4c6c9f706a1 0x26c615c82b7036a 0x19dc4eec6910d91 0x2a7654e8b2a93ef)) (q (w 0xdc454e86d1118d 0x1fe4073855f00e6 0xdc2082c1050666 0x2a7641183338d9a) (w 0x18fc23c83c50ea9 0x7c42c385830452 0x157c0828a9c8eab 0x2d26332880a953b))) (q (q (w 0x16c42e489391041 0x10642bb8b170b36 0x29a423f863f0712 0x2b8c40e84d30226) (w 0x6b40db881f0bd6 0x203c3d3868312de 0x1d3c3cd4b17902a 0x7b408085f90e1a)) (q (w 0xbe449584ef0b92 0x1a0c54a86b305ee 0x144f187069697 0xbec0ce810113c7) (w 0xf3c02986da969b 0x1440983af0db2 0x7940f48a090b2a 0x16c42a58679169a))))) (q (q (q (q (w 0x13bc41084751036 0x172c35887550c8a 0x203c3d385c90b9a 0x26a36dc81f102a) (w 0x2d438586f78dee 0xbec11382290202 0x26c20c89d2969b 0x1e843b686f307f2)) (q (w 0xebc37386d90e9e 0x28242ca80051026 0x19e45a681e503d2 0x208440d85b10a96) (w 0x1ac43aa84ef09d6 0x207c40a880f0f4e 0x24443c546d98db6 0x105405d85e10136))) (q (q (w 0x1b6435785210a3e 0xd3440a87a70db6 0x28245968ac68db3 0x172435846db894a) (w 0x1b6c40d84ef15c2 0x16942d788211026 0xb645a586d90b36 0x44c5248aa9103e)) (q (w 0x1e9c341811f09a6 0xad455d8815101e 0x207236cc0e101d2 0x2c5c1b886d90da2) (w 0x2d244058b41100e 0x1b6e1dc8a6c8db3 0x4142af86d91539 0x207236cc55f167a)))) (q (q (q (w 0x207a373c4d315c6 0x176c1c4856115a2 0x201c3738b3108fe 0x6b41998823162e) (w 0x1b9e3f380e712de 0x1bce22f80f90911 0x1d5633c83b90b1d 0x4142af86d90dcd)) (q (w 0x1b9e0828b491016 0xe2440d84e3103d 0x6b40db85db0832 0x44c23f845d08be) (w 0x20742698a691656 0x203c3d388110da2 0x1a0c3f380e7102a 0x201c19988230cbe))) (q (q (w 0xc5c1b886d9020a 0x205c373855f06d6 0x29943514105820a 0x1b662a0858289c7) (w 0x275a1b9c6cd06e5 0xe0c1de46e7887a 0x183621f860c877b 0xefa1ddc3830775)) (q (w 0x10f428943bf8706 0xeae1c083aa8a27 0x11c21d3c381074d 0x10f42884471870a) (w 0x85e02282168a23 0x84a108c0450421 0x11410a4213808a 0x4660218118842b)))))) (q (q (q (q (q (w 0x46a08ec0430239 0x104038411b8086 0x1d6020807480e3 0x26121d4c3810751) (w 0xec080476d858a 0x40e01d81028203 0xeca225c4310895 0xfc1da43b3807e)) (q (w 0xede01f83b6876b 0x16202bc03900ad 0xde41cc40598072 0xe761bc839c8733) (w 0x13e227dc43509f5 0x10d427e44f9886a 0x17e621b85f889fb 0x11221cdc3790735))) (q (q (w 0x10dc2fd44498862 0x11a61be84688bf7 0x7e20fdc03d03f5 0xec07f41f9807a) (w 0x7de01e81f681ff 0x23f20fec03d03f9 0x16f44b248fd8b52 0x25962df898e9223)) (q (w 0x27124c2c2c5130d 0xe0c4f049878592 0x275e2ce89e4931f 0xcca4f0c8331585) (w 0xe402d49e58552 0x130634a84c080b7 0x1d92524c37f14d5 0x19c447a4765886e)))) (q (q (q (w 0x271e16489c691eb 0x298a505c00d1415 0x2adc5604a638076 0x264e18d899294d7) (w 0x2b1a536c40715e1 0x1b840024a9d8b66 0x1637280048dc3 0x26a372c6f50135)) (q (w 0x1be404d46f18de2 0x1bd639c82be8137 0xfe215fc73b057d 0x1de423443f98ed6) (w 0x11a63bd84688df3 0x1bc239cc79f0f21 0x1e8437f46f18f3e 0x1cee3d0873c8dff))) (q (q (w 0x1e2a39ec7a10ea5 0x1e8454f47538f42 0x1de63d089b48ed7 0x1d6a37ac7a10de9) (w 0x1e74380475b8f3a 0x1c263ce87088e03 0x1c8a38ec79d0e39 0x1e5c3c747238f3a)) (q (w 0x1b863cb86e08ef7 0x1dd23afc7850ebd 0x1e1438a47758f0a 0x163c280048e2b) (w 0xfe204dc7850135 0x1d3c38243f98f0a 0x1c363a7870c8e0b 0x1cda38bc74f0e2d))))) (q (q (q (q (w 0x1d3c3a247378e9e 0x1d363a7874c8e8b 0x621c3c3870031 0xff400c43818702) (w 0xe161c2801887fb 0x621bbc3770031 0x101c00c43838706 0x1d3e3de8018880f)) (q (w 0x623c2c8910031 0x222c00c478b9126 0x1e4641680188f1f 0x623cbc8ab0031) (w 0x204400c479d9146 0x1e8645380188f3f 0x623dec89b0031 0x21d400c4811908e))) (q (q (w 0x211e42f8018905b 0x623f9c7f30031 0x542064019913e 0x36006840c802b) (w 0x103200bc0170819 0xdec1d9440d8f82 0xed61bd83b48767 0xeca1dbc37b076d)) (q (w 0x10cc1da43b38866 0xede21983b6876b 0xef23c5c7cd0f15 0x10ec1dd43bd8876) (w 0xefe21d83be8777 0xdda3e0c045125d 0x11c1c143778f7e 0x1d3e01b874e8707)))) (q (q (q (w 0x10323c2c7cb0f09 0x10ec4c7440d8f9a 0x1e3e3e2878e90bf 0x1e5a3c8c7ad0f21) (w 0x1f743ce47978fca 0x1e7e3d4879e8f3b 0x1ef23d0c7e10f41 0x1f4444b47a98faa)) (q (w 0x1f463d888108f7b 0x211a408c7b91059 0x1e943f9482d8f6a 0x663ec80188fe7) (w 0x78a379c6710de5 0x17942f58017001a 0x6fa423c26b04ca 0x1b7c38c8a3f0bbe))) (q (q (w 0xc404348758daa 0x9343c580ae810f 0x5c3ce488b8492 0x1ef2448c5eb0bca) (w 0x9440068893802a 0x101a44bc8bf049a 0x19242cb489b829e 0xb4419d45938b26)) (q (w 0x227e34a84071136 0x207a451c2b505f1 0xcea453c807036e 0x1a5444f88ab859e) (w 0x51419c489f897e 0x19124c7c0af125f 0x1b8c37c89050a8a 0x26d627584ef14fa))))))))) (q (q (q (q (q (q (q (q (w 0x19124bcc64d12f1 0xa9c4c74a9f8a86 0x1a4419b498f8536 0x2b0602f80c89577) (w 0x2b0e16486910669 0x2b1e15b82b90dbd 0x27f60a4869513f9 0x2b4603584590191)) (q (w 0x2b8616882cf080d 0x125c24c86790779 0x131e34a84c695e3 0x2c5e1688b010029) (w 0x2c9e1268b27002d 0xcd4596c24d0425 0xc1418486470cf6 0xa845a043058592))) (q (q (w 0xa7c0858304967b 0xc6459e836b0536 0x6ac32483068537 0xb2412681c30402) (w 0xddc3c289129683 0x181c2a885d89693 0x2d3606287869697 0x59c25984f90172)) (q (w 0x2a541b183610d46 0x1ec1324b4f8d06 0x5d406c811c96a3 0x239c2d58838823b) (w 0x19cc303858e96a7 0x15bc21283a896ab 0x8dc1db4b578ae6 0x7a45314b598866)))) (q (q (q (w 0x1bcc27386c296b7 0x2d7e273852096bb 0x224a5adc1ed16b5 0x543cf4893802e) (w 0x195424a4b61802e 0x2d961d7849696c7 0x11ac23680170709 0x2d9e24b8499008e)) (q (w 0x2da604d87990bf1 0x5c00a800d1021 0x5400687d096d7 0x118c23d4b6d802e) (w 0x118c07880d696df 0x2dc6025822881af 0x4bc094804f14c5 0x29ce539849e96e7))) (q (q (w 0x2dd60278185025d 0x2dde27584f3129d 0x2de62d6838f145d 0x7c42d085410b09) (w 0x1d6c1da4b7b8cde 0x19a44cd4b7d8dca 0x111c2218b769337 0x2e061c7856696ff)) (q (w 0x2e0e07080e91215 0x20b25c2c2c105c5 0x219400b800d002a 0x2e260c3881c970f) (w 0x1dba5b6c84d16d9 0x15925c5c4490dae 0x1b925c6c5410b42 0x163a5c7c3490696))))) (q (q (q (q (w 0x4aa5c8c3af0be2 0x2d825c9c03b0072 0x21ec5b54b61801a 0x794077830e96d7) (w 0x224e0068892972b 0x15b25cbc07b00e1 0x11ea5ccc39f0b66 0x1e425cdc4610996)) (q (w 0x2e760068017002a 0x2e725cfc1db05d5 0xdfc3224b9d9066 0x10d43584ba186fa) (w 0x2a8c0c74ba3886e 0x5940b386b4831f 0x11f420b839a974b 0x1d443b5846308f6))) (q (q (w 0x40a5d3c6f114aa 0x13ac25b49e393c6 0x40a5d4c4610996 0x12cc23d4bab89de) (w 0x5bc0944bad88c2 0x60c1b24baf82fa 0x1dfc27c4bb18526 0x2ed614782269767)) (q (w 0x2ede1be837908f9 0x1c825dccbad09f1 0x2ef60138bbb8ed6 0x2efe23d841708f9) (w 0x9c1164bc18ef2 0x106423f4bc38096 0x10c421a8524978b 0x2f262b08226978f)))) (q (q (q (w 0x2f2e1c283870cb5 0xcaa5e6c04b025d 0x2f3e17482eb0582 0x14825e8c4490a4d) (w 0xc441724bd389da 0xe40964bd58582 0x15242c24bd78076 0x2f6e265852097b3)) (q (w 0xd925eec0550451 0x239a5efc22d024e 0x7c1154be183ba 0x6b41134be3844e) (w 0x13c0c1812e97cb 0x2fa60b6812897cf 0xc441714beb82fe 0x6c42b24bed8582))) (q (q (w 0x2fc60db8b2897df 0x2fce1a7834d14a9 0xd9a5fac6651081 0x115429c4bf7830e) (w 0x2fee33189d497f3 0x224a5fec1e50b05 0x2e541154893917e 0x2ffe042842c972b)) (q (w 0x8aa600c1fd0455 0xd8a601c22d0322 0x1fc01a4c0582fa 0x12c0dc822c980f) (w 0x302e28286c49813 0x1b925cacb950259 0x1c640e04c0d8306 0xbdc5ad82f8981f)))))) (q (q (q (q (q (w 0x304e188836e9823 0x253a4ddc6791375 0x305646488a10fb6 0x305e5c98bb7129d) (w 0x30662a585b30add 0x1eca5f7c54517dd 0xde423c4c1b940e 0xb1c4164c1d86fa)) (q (w 0x30860918228983f 0x10d428f4c2385f6 0x1541e84c258862 0x13663b484d8984f) (w 0x1da60bf80f50259 0x30a647386cb11dd 0x30ae149818306cd 0x30b63f188a9129d))) (q (q (w 0x4ba617c46108f1 0xa5c1154c318172 0xf404480931867 0x29f439b89050072) (w 0x30d639a82968e6f 0xa5c6014c378136 0x295404d876b0e6a 0x30ee0d7876a9873)) (q (w 0x30f61cb81b9145d 0x19ec2a9820d0b21 0x310603f815e987f 0x310e148834906c1) (w 0x2aa2622c2f30455 0xaa40824c4789a6 0x1e9c407894e9893 0x28fc2a286de9897)))) (q (q (q (w 0x89c0f28306989b 0x303e36a8c0e989f 0x289a628c63f0b09 0x1912629ca1102c6) (w 0x150c2b14c558a8e 0x316613c876498af 0x89a62dc1c10451 0x191262ec27f04f2)) (q (w 0x5bc2904c5f88c6 0xcac1754c6182c6 0x3196231847c98c7 0x1122153c2a71231) (w 0x134c29384790822 0x1b2c6054c67830e 0x31a62a589249817 0x237a635c4d30d45))) (q (q (w 0x57a636c8b50772 0x4842904c6f884e 0x19a42778a690912 0x1912638c4d308be) (w 0x7741754c738b9e 0x31de26786a298eb 0x31e62b1863f08f1 0x84263dc38f0b5a)) (q (w 0xaa41ba4c7d8516 0x121c5c886b086eb 0x13bc3584b918cd2 0x19ac35a4c7f8cd2) (w 0x320e3418c81868e 0x2b92642c1f10455 0x321e34986cb0cee 0x2b9e155845315cd))))) (q (q (q (q (w 0x1daa644c0f905f9 0x244a645c2bb057a 0x18a2646c0f701e6 0x119c4854c8f8882) (w 0x18f43594c9188ca 0xfae22a83ea9927 0x159a11bc2370765 0x1d6c51f4c95836e)) (q (w 0x32661648308992f 0xbe264dc1cf1279 0x266264ec2b5068e 0x51c19b4999855e) (w 0xb3c4e14c9f85a2 0x328e0dd82de9943 0xeca652c44d0859 0x1614653c76b0eb2))) (q (q (w 0x32a631a845f08c6 0x1b840b6870b0201 0xd8a655c2fb05ee 0x32be1a28cad8302) (w 0x2982658c54b0b29 0x61c1b24cb381ce 0xe6c4828756996b 0x32e61d88580996f)) (q (w 0x2e0a65dc0330751 0x30425c1c4cb09a2 0x2e3265ec6430c6a 0xa143064b8d836e) (w 0x1222142c62f0c4a 0x32fe07c8a590c86 0x125a660c68b0d61 0x1a2c4a74cc381de)))) (q (q (q (w 0x331e06980fe998b 0xbda664c393158d 0x117c2434ccb939a 0x33163448cc4999b) (w 0x2c9265dccbb0ad9 0x333e24d8a830cb2 0xc3a668c1ad05d1 0x334e165867b041a)) (q (w 0x28da66ac3890ac5 0x27ca66bc6550c92 0x18e434f4cd9804a 0x337626486a299b7) (w 0x3fa66fc3b107a1 0x11745344ce1819a 0x4b406f810299c7 0x7942c34ce5825e))) (q (q (w 0x33a60738a6899cf 0x26c416e4ceb88be 0xd2c4a74ced85c2 0x6dc1134cef8692) (w 0x2ff62f88bfc99e3 0xb6a679ccdb0ac5 0x37416e4cf59666 0x2954372876b158e)) (q (w 0x33e60718ac699ef 0x253a67dc2e105b6 0xd9a67ec4f109d2 0x253a67fc2930312) (w 0xd9c65783430312 0x86c16d4d0186c2 0x133451f4d0385ee 0x1a8c350841b1a0b))))))) (q (q (q (q (q (q (w 0x133434386a29a0f 0xad468183609a13 0xd1c3358aea9a07 0x3436208894e9a17) (w 0x4b2687cc8b05f5 0x3943b54c45988a 0x344e0958d1181be 0x3e468ac3b11561)) (q (w 0x6c44854d178cde 0x190c2454d198bba 0x34766458a549a37 0x61c68fc4d30a41) (w 0x348e0bc81189a43 0x244a692c21d0255 0x13ea693c1ed03d2 0xec42464d298efe))) (q (q (w 0x34b60d982da9a57 0x34be371878309f9 0xb6a698c72d0529 0xa943134d338322) (w 0x34de1c789d09a6b 0x1a9269cc3b1090d 0x7c42c346a58c72 0x314662884869a77)) (q (w 0x34f605b80b30a49 0xec436f81950b09 0x19cc360419581f6 0x1b2c35f4d3f8c02) (w 0x16c45524d418a0a 0x17ac0e9856e954b 0x31f43aa4d438a96 0x284a6a2c54b1412)))) (q (q (q (w 0xc7411d4d47854a 0x15443aa4d49855a 0x16c46344d4b8bfa 0x35360d986de98d3) (w 0x159a6a7c1b70529 0x247a6a8c2db0c82 0xc6c1834d538c82 0x160a6aac2090cf6)) (q (w 0x1b926abc27904ea 0x149c29080bd02e2 0xc6c0a04d5984ee 0x35761a38a949ab7) (w 0x1b024bfc31b12fd 0x1d441cc4d5f8c16 0x19cc6af43998daa 0x31362a18c4c9abf))) (q (q (w 0x28fc37c86890c89 0x11f431f85628df3 0x1a142ee86a09ac3 0xae406e82de9ac7) (w 0x299434f4d65836e 0x349669282fa9acf 0x127c24a84a30231 0xe0c3d485050cea)) (q (w 0x103400a8017070a 0x35a618f82e48233 0xee42cb4d6b858e 0x2d822cbc6790b76) (w 0xb0c19b4817902e 0x71c1c1859496c3 0xe0a6b6c54b03b2 0xb41d64d6f8596))))) (q (q (q (q (w 0x35c60058212805b 0xc2a2c5c58b0779 0x1b0a6b9c2cb041a 0x16626bac5010d1e) (w 0x46a6bbc59107ba 0x1b4121411b82ea 0x35e6037824282eb 0x10e421d802d07c1)) (q (w 0x10f435f4d7b87f6 0xb1c4084d7d887e 0x360629f86449aff 0x2fcc52a84f30d69) (w 0x18143604d838cd6 0xf9e1dc83e69b0b 0x361e16582cd1021 0x25a26c4c76f0891))) (q (q (w 0x7543cb4969858a 0x7641214d8b838a 0x1aca6c7c0671b1b 0x364633383490bee) (w 0xf9208dc0d90235 0x1df26c9c0670746 0x744121477d8596 0x365e151805f1b2b)) (q (w 0x366611d802b0481 0xc2a6cdc205060d 0x196a6cec043008a 0x1a44360447188e2) (w 0x368634186b09b3f 0x1fac6d1c33f0fdd 0x266c31d84869b4b 0xe4c4854da789de)))) (q (q (q (w 0x358c6834da9871a 0x167c2a08a569b57 0x36b60a3815c94af 0x149a6d7c4470a49) (w 0x127a6d8c4470312 0x12526d9c46d022a 0xb246cd4db58cb2 0xeee02383ba9b37)) (q (w 0x14fc31f89270ae5 0x32c62da8cb0924f 0x36de32b8649149d 0x25824fac5c113e9) (w 0x258610485bb1b6e 0x36de24f83dd0931 0x33524b0c67b12c1 0x7444f84cd58bb6))) (q (q (w 0x36e6164830693e3 0x32c26ddc38f08f9 0x15ba6dec2090cf6 0x9540644dbf8c92) (w 0x2aba6e0c0790056 0x3b26e1c4d3067e 0x543cb40ed8046 0x13ea6e2c8d3002e)) (q (w 0x159a6e3c0c50f0e 0x1e5a1c9c3930376 0x94419d4dc9928e 0x15042cf8b809b97) (w 0x160c2e885fa9703 0x12c68e45d18c8a 0x129c1f54d1d809e 0x234c0068dc487d7)))))) (q (q (q (q (q (w 0x1fc0a387969b8b 0x93a6e6c15f02b2 0x11c1de424f8396 0xefe02383be877b) (w 0x21a42fc04710bd 0x1142c54087884e 0x2d562a88b548b17 0x352a5a5c68d1695)) (q (w 0x19f46d94d4b8b6e 0x2d6601f8b589b67 0x2e62525c5e91495 0x1a2c5d44b998a96) (w 0x373e16382e89753 0x28da523c54b148d 0x19d46a04a378cfa 0x363e2e08d8e9a83))) (q (q (w 0x25aa6c9c5c11b25 0x167c51d4d7b9af6 0x27c615189f09477 0x35a127c5e7049d) (w 0x1a1c63b40d7857a 0x35162d98d449ba3 0x351a158c6730561 0x16d46b64d478bda)) (q (w 0x279e25289e69adb 0x2c9a4fac9f51415 0xc6c5a04a0b859e 0x22462f68890964f) (w 0x30b25a0c8151895 0xdf46484c2d91a2 0xe661bc83989897 0xdba648c5b11a85)))) (q (q (q (w 0xc5c4d54d43862e 0x258618b89609357 0x2d225bbc43516ed 0x19a43584b498e9e) (w 0x2b6621a8ad89ba7 0x3222646c03b1919 0x19c465f4c898ce2 0x32f61be8cbc997f)) (q (w 0x23ca693c03d1a4d 0x10d467e48f38ce2 0x369e3348da699fb 0x36a25bfc43516fd) (w 0xe468e4da986f2 0x35665e38d589a3b 0x652654c63f1951 0x2edc5d341958076))) (q (q (w 0x26d621a89b4974f 0x375621d843f0b25 0x375e02280470b25 0x279a06bc0df01ad) (w 0xdf465449e78cfa 0x65633781949953 0x15b24dacba11369 0x5242634dd98caa)) (q (w 0x17942fe85d8898f 0x19ac64e4ddb84a2 0x19bc0f882fa993b 0x70c5504ddd856a) (w 0x24aa6efc2cf0aa6 0x2a8c0c64de1939a 0x378e18c83089547 0x154c4b98d5f0421))))) (q (q (q (q (w 0x19cc2c9858f0c9e 0x6d40d786de9abf 0xb6c67c8daa9bcb 0x4b267cc33f05c2) (w 0x13543534de780aa 0x18f416d4de98bbe 0x6dc67c81b7067e 0x37ae44a88bd0f9e)) (q (w 0x21b26f6c33f19f5 0x40a6f7c8ef068e 0x15c26f8c6f70e16 0x52419b457188da) (w 0x9926fac6951be7 0x1a4c4554df78492 0xcd4129882c9157 0x1cc4334253993e))) (q (q (w 0x1a345724df986ae 0x37ee0d68c5c95cb 0x29ea6fec09b0f31 0x37e44208dff83b6) (w 0x614027812c9c03 0x37e453d88409c07 0x381e3a283409c0b 0x218c42e8e0994fa)) (q (w 0x1ac2705c4c91552 0x21b2706c6b50502 0x38462ee8e0f83ba 0x1a0c70684eb1c15) (w 0x2cc470886a91482 0x382e42084c910d6 0x137c0a1842b02a9 0x2532709c4b11752)))) (q (q (q (w 0x253629086b5030a 0x2ddc0c2804f19c9 0x28fc384894d09e6 0x218c3d9885d1c16) (w 0x13245988e110d06 0x29047098c711082 0x2536433886b0d52 0x1fb2672c5df1c1d)) (q (w 0x33941ab894d1ad2 0x210470284c91662 0xb1460f494d9bf2 0x2104700894d183f) (w 0x38140e788271bf2 0x9ba4a6cdf91082 0x27944384ce580fe 0x25361548ae3129a))) (q (q (w 0x2b8e36685ff0d89 0x16a46b4c38f1ac1 0x2e1c34982529bf3 0x41443342538292) (w 0x1fc1294e018f6a 0xb0c0ac815f010a 0xd5c1548e011082 0xb0c1724253929a)) (q (w 0x189a700c841129b 0xbaa210c62d0842 0x336c2b28e05835a 0x2dba707c4d31c17) (w 0x39461e4e1181be 0x3856073847a9c27 0x267270bc0b5025d 0x26760a4869515c2)))))))) (q (q (q (q (q (q (q (w 0x121a556c4011559 0x16142c3863f0d5e 0x7c41d886711256 0x14c53a4e198b4e) (w 0x387631886a09c37 0x211a70fc5ef002d 0x1faa423c26b0bda 0x38860c38361067e)) (q (w 0x387a711c2b514b1 0x38841b24e1f8bce 0x3896341899a9c43 0x389e0e58e1f04d9) (w 0x282a6efc2031bbd 0x44005899d010a 0x38a619f885a9417 0x322715c0cd1a4d))) (q (q (w 0x24bc5974a339466 0x190431982f69c5b 0x117c07c848a9c5f 0x20d42d588d89c63) (w 0x267450588469c67 0x7246ef80110016 0x9342a9820d0356 0xcfc6234e35859e)) (q (w 0x24bc5978e349c6f 0x21f271ac011049a 0x38b44234e3980e6 0x934008800b133a) (w 0x38b66ef82d31416 0x21540e4889104d9 0x9345058e270026 0x38b4008800b133a)))) (q (q (q (w 0xbf431b82f49123 0xbd4092822a85eb 0x23b40db885685fb 0x26742f280169c4f) (w 0x9aa71dc0110016 0x22ac0a28e3b165e 0x26741268a0b002e 0x852455c0110016)) (q (w 0x2cbc59a42158506 0x282c19c81450507 0x22ae4558011049a 0x267642a85ab1049) (w 0x29ca505c4d30d4d 0x29ec4264a738cf2 0x21ec71dc33f166b 0x38f634186a106e2))) (q (q (w 0x1a4471fc6731af9 0x375430e8e3d11a6 0x176c05682190422 0x96412e824d119e) (w 0x3906174884c9c7b 0x19cc3644e43867e 0x391621e843f0d22 0xbdc42682b305d1)) (q (w 0x22fa723c66515d6 0x21ec36888c70226 0x37540f28e47068e 0x18b472288d30d06) (w 0x20cc2dc843f0872 0x176c12e82591c7a 0x390271ec865119e 0x20cc2d58565036e))))) (q (q (q (q (w 0x37542c782090a7e 0x10fc33d82c90876 0xb2412e8e429c83 0x27dc46985db13be) (w 0x21ea722c43f087a 0x390430e8e4506e2 0x97446585db1c7a 0x38f646785eb04b2)) (q (w 0x20ca720ce4313bd 0xc4418b884d171a 0x234c720887b06da 0x10f421f82c913ee) (w 0x3c417d4e459196 0x18741b84e47857a 0x1b144694e4984b2 0x10fc71d89df1c97))) (q (q (w 0x1874724887b087a 0x205a724c25d0bb6 0x393e2978e4d82be 0x10141fd8af71c99) (w 0x10141fd8e4f0806 0x28ec4578d7b0806 0x17ac45f88cb0bb6 0x392412c8ab704be)) (q (w 0x16e46ea42599c7a 0x35f633b8d7c9af7 0xc4c71ec2c105c9 0x16fc0eb8d489c93) (w 0x8d41188ab69a93 0x233c10488648463 0x25ae037896a846b 0x219455bc0cd05f5)))) (q (q (q (w 0x6cc0dd89f7120a 0x135416d82dd14fa 0x1a9c6b1863d0d0e 0x21ec463833f0d42) (w 0x10f421f86cd0d96 0x393644787c9085e 0x3c4727cb3d0ff1 0x1f240d981bb120a)) (q (w 0x6c4da4e51911e 0x3346ef86b10f16 0x275c16f88cf0eca 0x1f242178a7d1ca2) (w 0xcfc43d8833111e 0x1a7c26a84d3099a 0xce40a382b50d06 0x176c4ef881704b2))) (q (q (w 0x100c20285eb1196 0x19c3c54e5387f6 0xe246ef88af07ca 0x15942b488cf0b52) (w 0x377e21d843913ae 0x394423480f91c9d 0x150c32280d51bbe 0xd3419c81471ca6)) (q (w 0x96415a8aeb05f6 0x101440b861d1066 0x231c26984cd07f6 0x277c19f887b0da2) (w 0x393446986830d3e 0x176c20185eb1196 0x11a618b836a81ab 0x21ec23480d510c9)))))) (q (q (q (q (q (w 0x393446989df067e 0x232c41982a50bb6 0x26e2234c1e50bd6 0x199411a49b98586) (w 0x8d641984690cc2 0x20cc11a89b91099 0x39041b6887a846b 0x85c0d386c511a6)) (q (w 0x8bc11880ad087a 0x10fc21c862d0b72 0x35f44694231854a 0x8c2234c6810d06) (w 0x16e411788cf1c8a 0x10e421f82350c5a 0x17ac41982a50bb6 0x21ec18b836c8463))) (q (q (w 0x39244264235867e 0xa9423486a1046a 0x1a0c4fb88d2846b 0x21321b6c43d087e) (w 0xc5c189887b067e 0x1a844eb81ad0476 0x176c11a861d06da 0x233c2f588cb054a)) (q (w 0x61453142359af6 0x231c3fc812b025e 0x21ec0fa86d10646 0xcfc0d982d901aa) (w 0x2194330888f085e 0x15042b18027046a 0x35ec467859d0bb6 0x12411d85eb1196)))) (q (q (q (w 0xa94118861d047a 0x6b459a8833035a 0x11a60a3878a81ab 0x170c4578a3b117d) (w 0x10fc4eb80d50c5a 0x233c15285db0872 0x8c42f588cb1af6 0x1b3456240d59066)) (q (w 0x243c23b88be9afb 0x390616183349bbf 0x158c3538ddf109a 0x15042ed86a10d02) (w 0x232c6bd88cf0b3a 0x20cc11a88650bd6 0x35612c823101aa 0x8a2118c33f13bd))) (q (q (w 0x28d46ea4235836e 0x33441134a35919e 0x31626bdcdd503ca 0x15942b58543082e) (w 0x1ad435984b319a2 0xb0c4478d7b06b2 0x1a7c350833f109a 0x232c2d5887b0cbe)) (q (w 0x176c06a85eb0d06 0x33444eb4d7b919e 0xcfc42682c31af6 0x232c2ed86830d42) (w 0x2cd26bdc5eb10f6 0x275c59ac1ad036e 0x154c4fb82109bbf 0x377c4678a871baa))))) (q (q (q (q (w 0x10f421f8d7b11a6 0x8642ed843b015a 0x35ee06a85eb1196 0x232c59a89d71195) (w 0x2fb44c28210966b 0x2b40d681b7109a 0x191c19a4ddf8432 0x8440d481a70b1e)) (q (w 0x86421d80ad087e 0x14fc2b241a79baa 0x377c0d3867b0b1e 0x35ec59a88cf1baa) (w 0x10fc2f588cb0b56 0x35412c85db0876 0x69e0d68a7a81ab 0x10f40898539118d))) (q (q (w 0x1a7c45f84c90872 0x3542ed861d0d06 0x6a456288d28353 0x22fa06ac0d50c3a) (w 0x233c2db88af1672 0x392a0d4c59b13ae 0x96621e843f0cbe 0xc6433e810f1931)) (q (w 0xc64311836a8c3b 0xaa43154ac5959e 0x35421f8acf8da2 0x1f346244b358872) (w 0x1e2a6bdc8bf10f6 0xbac0e48ddf83b6 0x36cc6bd884d0622 0x35ee43d843b087a)))) (q (q (q (w 0x10bc5ba8beb1319 0x10bc4c64beb8f92 0x17cc3bc4e458f92 0x11242db8771119e) (w 0x133426a8055115e 0x3dc2908525025a 0x223c2178e4502fe 0x37941164e4589de)) (q (w 0xd442928749017a 0x3914045804f030a 0x13bc2cd888f0f92 0x36847068beb01ba) (w 0x2f54426836d1c4a 0x198c6be88d309de 0x2cd44638d7b1186 0x21ec1768ac50ff2))) (q (q (w 0x7940778a728e93 0x24ac17b82f9119e 0x29ce21d843d087e 0x377a562c31f06d5) (w 0xcdc53d8817028e 0x10fc2cc864f0aa6 0x10ec201840507f6 0x31c445f4b358586)) (q (w 0x1fe459a86791186 0x2b166be88d3158a 0x213459ac105117d 0x7940f888cf158a) (w 0x1d2443282a90f9a 0x120c2c24ac590f6 0x2cd63e68b3497d7 0x21346bdc31f1299))))))) (q (q (q (q (q (q (w 0x2cd643d82a9166a 0x322c11480230255 0xd341a78d831a3a 0x10bc17d82f51c06) (w 0x30da6c1c88f0f92 0x10bc0118be316ea 0x16f44574ddf8f92 0x6c461c88cb00aa)) (q (w 0x223c3e4842f14c6 0x30e607880f50b36 0x1cdc37c85cb13bd 0x6bc6f282d90dc2) (w 0x133426a84d3109a 0x311405e852714f6 0x30e45ba8185009e 0x1f2421781ad1bbe))) (q (q (w 0xd3407880f5111e 0x234c3418d8305de 0x1be62cd887b1afa 0x8a4113804f186d) (w 0x1f24217834d0df2 0x234c3418d8301ea 0x166c43d86651afa 0x2cd43fc874910ca)) (q (w 0x347466882288df3 0x3d42cd888f085e 0x15445747378566 0x9e4467822b0b6e) (w 0x2bac42687370bee 0x230c37c86b314e6 0x1a0c59a87f91b06 0x21943328d7d11a6)))) (q (q (q (w 0x3e42cd887b0e92 0x2b1459a87f91b06 0x166c6be88d30d06 0x1d24432866510f6) (w 0x1be456788c68df3 0x21ec06a8439087e 0x6b4540884c8df3 0xe3c515897505b2)) (q (w 0x2a0239bc4d318d6 0x7446724749839e 0x21ec39b88be94e7 0x234c46386831066) (w 0x22bc31586cd0da2 0x170c15688cb119e 0x1be441985bf0b72 0x35421c843f10f6))) (q (q (w 0xb0c18a82e48df3 0x76c23483388e6f 0xba4234c2550392 0x100c1fd82c3102e) (w 0x11a453d4a81880a 0x23fe47f8a7a958b 0x18aa567c1f105e9 0x10fc35486d31502)) (q (w 0x1be41ab80d50872 0x7c45f24a818a2a 0x219446782e9166b 0x1a444fb82c31c7e) (w 0x20ca5f2c43d087e 0x188c5f28c37854a 0x2ad25f2c59b051e 0x35f62698c39871e))))) (q (q (q (q (w 0x222a6c1c1cf1c75 0x9bc133807f1b9e 0x377e3e680ab0146 0x36b471dc25b0675) (w 0x7240ed878b028e 0x205c57782c31bbe 0x100c20283fb0d22 0x2a942ef88ca95df)) (q (w 0x62414888cf129e 0x10bc1b183611256 0x32bc44787c90876 0x39160c480c49bbf) (w 0x1744242879b0a42 0x18e431d82fb0b0a 0x1f2421786a31392 0x234c5f28aee8ba3))) (q (q (w 0x2a0606a85151502 0x10fc577c6cb0d89 0x188c29c4be5887a 0x233a311c439087a) (w 0x16f42d888af1972 0x172c2e485dd1196 0x1b2c4694e4b8b36 0x55212cc65f04b2)) (q (w 0x51c726c33904b6 0x76c0e4878b1c9f 0xc4c1ab8bcf0f17 0x205c16082e5062a) (w 0x1be4201840507f6 0x2e9405c894e9ca3 0x172413c841b0966 0x1acc4ef8aa906c6)))) (q (q (q (w 0x1a0c1a389490d6a 0x1f242178be511a6 0x337c4574e53911e 0x1e0c41984f90b86) (w 0x1b8c14980bd016a 0x172413c8c59129e 0x1b2c46986b50d66 0x10e421f828f0c56)) (q (w 0x35444787c9085e 0x337e46382590b36 0x1fe41908c851065 0x1d944a789db0306) (w 0xd9444787c9085e 0x9fc644818c93b7 0x1e0c27c89db011a 0x172436b86e30e1e))) (q (q (w 0x223c21786b50d66 0x2cd453d470f86ca 0x38fc15288cf1066 0x234c36586910c56) (w 0x10e421f8cdf0e1e 0xb9412c859b01aa 0x20ca387c8c70586 0x1a441908e3f1616)) (q (w 0x234c17a87f90d96 0x276e5d2816302fa 0xbd436b81f11a61 0x1acc0b785c918b2) (w 0x18ac36588d30d6a 0x22c4ed8365051e 0x10e421f870f012a 0x96406a888f085e)))))) (q (q (q (q (q (w 0x1c3e46382c305ca 0x19e44edcb630b31 0xbd40f281f1119e 0x10fc251849701de) (w 0x23fa585c43b087a 0x127471f88ff894e 0x13d446986cb0d22 0x20cc1958b0b1186)) (q (w 0x2cd643283571b06 0x38fc15288ff0655 0x1b2c348862b093a 0x10fc59a8a9511a6) (w 0xb941ab80d50872 0x39444328e530586 0x2a0446386f904b2 0x23fe0ee8a7a893b))) (q (q (w 0x1a7c24e85df0e1d 0x394443288ff1196 0x6a224ec6f91502 0x23fc465869d034e) (w 0x96472888651ca6 0x6a637c8a81118e 0x1c3e3418be511a5 0x10fc1a38aef11a5)) (q (w 0x1c3c24e4aef887a 0x39444328aef0352 0x6a637c8a81118e 0x12765f28aa911a5) (w 0x377c0c880cd10e9 0x1f242178aeb1146 0x1c3e011833f111e 0x20cc1d885c3115d)))) (q (q (q (w 0x174417981f10916 0x19cc33a88cf1186 0x32bc38783430d92 0xdb446982db10ca) (w 0x1a0431d86870d0a 0x1a9c3518aa91392 0x231c21e843f1532 0xdb62cd833f093a)) (q (w 0xcfc1b686310d45 0xdb426988be86db 0x1be40d4884d118e 0x1ac41a584f8893b) (w 0x28fc2e48e4b0d66 0x2b1c69686de8ba3 0x230c7258a3f0ec6 0x133c3fc85350946))) (q (q (w 0x10f445f80e101ce 0x223c3e4842f0872 0x234c118841b0992 0x1742387c33f17ca) (w 0x1e04341888f085e 0x222c6d988c28ba3 0x161403f88af0762 0x7dc133826f0b86)) (q (w 0x1ac40db85f91066 0x12cc2f088171c1a 0x1e5439385d107ee 0x2b1c0d680050f1a) (w 0xb8432082b70572 0x10f41fd870f05ba 0x100c05580a3080a 0x223c3e687c90876))))) (q (q (q (q (w 0x188c28a859b01aa 0x1a0c72988650992 0x2f9446982310836 0x139446540a3867e) (w 0x22fa055c1bb036a 0x28c05582e101d2 0xcfc1b6849d04b2 0x28e37c81a9109a)) (q (w 0x2ae02c86ef0dc9 0x33c20d4c67d1451 0x84c52388cb0b56 0x20cc06a80ad03ca) (w 0xaa44fb86d2815b 0x21321b6c43d087e 0x41c18543f78e6e 0x10f421f89dc893b))) (q (q (w 0x232c0d68dbe89cb 0xcfc272855b157a 0x16ac5018a3489cb 0xb0c47f88cb19a2) (w 0x21341528833051e 0x21ec369883309ca 0xdb443282a9054a 0x10e421f86290c4a)) (q (w 0x2c2a1b6c0a301aa 0x125c087886515de 0x14d2272c43b087a 0x10f451e85d18992) (w 0x230c45f86238872 0x25ac1c4883309ca 0x21ec21d843907c2 0x10f42e88aa88877)))) (q (w 0xe3c31145d18872 0x213447f88bf1196 0x22bc43d85d1067e 0x30da21dc8d30876) (w 0x21ec21d88c309ca 0x877 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220933),(10,1053962173398220947),(11,1053962173398220963),(12,1008895386771816544),(20,77380661420835825108852808),(22,125358017388681),(43,9740061028098951421956),(44,9740205143287027277828),(45,193140408490553001469529890820),(56,756688309946753156),(57,121501739647029),(58,900812294115631236),(67,108312365498509),(77,14942214005766452543494),(81,1908943),(85,1582206226354241226135316910358532),(86,62568110023257134796808240),(98,15089787958356128956422),(106,1941711),(107,382836206641291283),(118,10182981051398947512338),(127,10256632915856673923090),(128,10256777031044749778962),(129,10256777044239291965458),(130,792707207401046069),(137,67077457846357),(140,42373889006630359676255567456345555030),(141,117658147291287),(142,117659959255191),(186,70125113957525223174865041),(199,237708063957665923211175526406),(202,540385680723699096694475761831415703068676),(211,1482789),(212,968375087236792473),(251,10846928735012546469922),(252,10847144907794660253730),(253,10847144912193109426215),(254,10847144912193109418018),(255,70124191579785292424700040),(264,819750800968704162),(265,1035923583082487970),(266,1035927981732987047),(267,1035927981531652258),(280,69826236653621),(282,3837377660033761067016),(283,212949263467218820030055710726),(295,129207985635491),(297,106115087179830),(300,15101190263),(321,7600981889761038925958),(322,77380624464303882124443856),(333,927847638392578182),(335,927847637989965958),(339,1062955625938657425),(344,1153061707910537414),(351,14905212434527920865298),(378,34088551759894),(382,257510268550921167363929022489),(386,828762948428431510),(390,101167352037526),(409,17114341552),(412,1392794),(438,1835215),(441,140200686059696),(442,17181450424),(443,89070240825411),(448,887298196832829572),(449,109412279795844),(450,950348591616016516),(451,1022406185653944452),(457,3837377684774920298501),(460,207996898847158477818741964804),(461,11953940561512800755716),(462,11953940565911115702276),(467,125358017413317),(468,112163609419908),(469,125357748953220),(470,125358017388676),(473,179226167279687),(474,179227241021511),(475,179227241136199),(477,14362935495),(478,15436677319),(479,15436792007),(499,70126220906306276448305288),(501,8560302670631463493768),(507,113811735650356),(508,14942340130748496445506),(510,923326993851793540),(515,986377388634980484),(516,1058434982672908420),(518,128657491853447),(528,1153052362061488304),(541,628943665956518552642038145177),(548,1513254010118275088),(549,1513262256791060496),(564,932344640547627165),(568,75566940541931965434445970),(587,999917878962077846),(590,74355727132375418844422291),(606,9076770979996205891679),(608,1148553160883396786),(611,999920078253867165),(620,262472305979671137239970709570),(624,15034196124),(625,50583239622676),(636,12913153249393756520478),(637,12913288357932669026334),(638,12913288357382577635358),(648,1144037465621479582),(649,1144036915530088606),(664,8781713156156256133296),(685,454896551404675113),(687,105558821044277),(696,9076798002144061104275),(709,128106528039079),(713,1071984270166769830),(715,8781690628810659405990),(764,1648378493627318318),(765,1648386740300103726),(772,3837377677628765667349),(774,1144045712696983726),(779,1153061708111675568),(780,72241767348670681707782182),(782,118210453495961),(850,59380272431164),(859,69826371108926),(860,46733808001044),(866,140754603065566),(867,7674638261116592070796),(874,14351864145614343290884),(875,14352044320389790793794),(876,4353927054535982620710),(877,574474001664461016664517189785),(878,31435797966661147397750805),(879,14647012050793696116740),(880,14794586003383372529668),(881,14794766178158820032578),(882,14610172612439680614406),(883,139653010940059),(884,1049448671051579432),(887,3252489),(888,14351918195407746891782),(889,423386199433338905),(890,14499384064906310729746),(891,14794640053176776130566),(893,4058752127205888016406),(895,3219733),(896,3252501),(898,3350805),(900,3252503),(902,3350807),(906,3318049),(907,3350817),(909,3219749),(910,3252517),(913,3252519),(914,3285287),(916,3219755),(921,2498849),(923,12282405017),(924,3187055),(925,3219773),(926,3219781),(930,3350845),(932,12953493673),(934,3350847),(935,89070240825351),(937,3219821),(938,8781695141208057897161),(941,3252551),(942,3285319),(943,3318087),(945,32947139744651717431099458),(946,33551602663466231138893870),(947,8781690636508180562086),(948,436879402505281544),(949,14499438098204019703812),(950,12349513891),(954,3318097),(956,14499618272979467206722),(957,3285357),(958,1107986675685204131),(962,89070240825423),(965,113811601531037),(967,900808995714924616),(968,756693807639068712),(971,1144003375592931454),(974,1026909785281298532),(975,89070912028804),(976,1035916984536039526),(980,963859390498111574),(990,89070240825428),(992,126456052408487),(993,137450900152477),(1000,810737003167514676),(1017,729666712316706840),(1032,864780198695960640),(1035,128657491853468),(1046,819744202422255670),(1059,65894058038300359716569228),(1071,128107467563177),(1082,148380726074083323128878091581093799051268),(1093,6309498122223804792964),(1096,1040444774560276580),(1097,128657491853396),(1099,119860459036756),(1101,986377389238960260),(1103,995415925581725828),(1105,531458844581601302),(1107,1026913084486623269),(1109,13825761437),(1145,423386197889835030),(1146,436896996973273119),(1147,4058752127206357917737),(1148,8523224525002375504008),(1149,7379512873936181411912),(1150,900820541996081253),(1151,1876149),(1152,23575861470592067547824134),(1153,23575861470592067749265414),(1154,15089733908562725355524),(1155,97311141642300),(1156,15772393628),(1157,2150158270771006118228631549427716),(1158,680108419080183858),(1159,32989040254996),(1160,125909182521537),(1161,1582191371073917402547305542893572),(1162,9224480046622621188243),(1163,15369412786),(1164,1062946280089821329),(1165,1153045214564941969),(1166,436884902144081945),(1167,454896551270432809),(1168,126457260343401),(1169,127558718603428),(1170,127558718603445),(1171,8560320664682497744916),(1172,90713736257586),(1173,463904850171019305),(1174,2097345),(1175,11409809565),(1176,905320292662059153),(1177,140750441873577),(1178,1026926275203694633),(1179,1125997774787289235),(1180,35667370430758769427669033),(1181,1031425481885761705),(1182,12349513892),(1183,1004372544080232558),(1184,572010485164728352),(1185,9076870067985375895718),(1186,463901001410486308),(1187,12349513875),(1188,571992890830938160),(1189,945853788618645527),(1190,1507509),(1191,2150158270771006118235229424582662),(1192,833265447134036008),(1193,1049449226176331828),(1194,95668115996756),(1195,8560302678878136615048),(1196,833258850064269364),(1197,1044928033423917192),(1198,7121204412059384750216),(1199,8449514106052442112136),(1200,8523364146487569604777),(1201,9408839395470833500310),(1202,125906430795912),(1203,47834460618772),(1204,101167217844387),(1206,828762948495548566),(1207,30240126828564),(1208,574469467638996418572978274436),(1209,1153061709118554295),(1210,56631627382820),(1211,8412580045369423429668),(1212,2023578),(1213,828762947421708438),(1214,1153061709118619879),(1215,70126220757662197494259848),(1216,1148519072331612310),(1217,1044936280767799432),(1218,1482915),(1219,16778715311),(1220,1062977070912282820),(1221,70126146975189502417723528),(1222,193137991266166129909121024006),(1223,7600927850414606622854),(1224,129754184581283),(1225,609128765760427313283235709062),(1226,8560118009301034098824),(1227,1148541614803198105),(1228,927838841360072838),(1229,572024229395619902),(1230,1026919682362122292),(1231,292766963275538441),(1232,53332018757652),(1233,9261373532570816012438),(1234,140203706269911),(1235,1153061709118447831),(1236,1013431976714641561),(1237,12953510057),(1238,122056462278806),(1239,7416419876731041923208),(1240,119988322805688495799312390),(1241,29620711947609596695445539),(1242,11602029752402043787644045980056605914803732529156),(1243,1062977070777532579),(1244,1482921),(1245,8523395679382683590806),(1246,127558718357668),(1247,127558718357673),(1248,121509793628330),(1249,16778674339),(1250,16778674351),(1251,9224299878993865343110),(1252,6174507059),(1253,1013420427345838216),(1254,69825297104947),(1255,382843355748802580),(1256,382843355748802585),(1257,468414498119122961),(1258,531476438915391510),(1259,59380540940324),(1260,499958389490360388),(1261,609138438938069845619039060134),(1262,140204243271902),(1263,8523710524),(1264,1053966022695256104),(1265,1744450650320982405170890815881220),(1266,2089153),(1267,8523364151435908800665),(1268,9445881510651823202480),(1269,129208187396292),(1270,9076798003793396162758),(1271,9076811514592278274246),(1272,828755251309977733),(1273,207993875130454222513822023684),(1274,70126147164348933305843845),(1275,140203706269879),(1276,311984466277931287501548421126),(1277,8412471985915394564120),(1278,14698340509),(1279,382838957232390169),(1280,3800358072196287201288),(1281,3800484172986323378212),(1282,486445941139144740),(1283,64874877435911),(1284,1040457422434017446),(1285,59380138156092),(1286,414377898519330841),(1287,8560320698774203957381),(1288,328785314464317460),(1289,1062962223813787805),(1290,9445795929614049476777),(1291,12953518129),(1292,382851052867067929),(1293,14765629597),(1294,8707903660214080315556),(1295,9076622340864785719446),(1296,9076766458802244755609),(1297,9261328500421825994916),(1298,17047535735),(1299,328785314934104084),(1301,454914145604149268),(1302,454911396825079828),(1303,3837377677627759034388),(1304,436884899660742676),(1305,515036254428967580543150792740),(1307,7969961829224420925593),(1308,9261238420732495978649),(1309,486445391383535689),(1310,50583374045252),(1311,14610298737421724516418),(1312,17047142519),(1313,9076870068535266394183),(1314,16845807780),(1315,129757876101284),(1316,255045572327589054522597621764),(1317,125909249663177),(1318,50583374045204),(1319,9076838516946374115497),(1320,1062962223411134621),(1321,4353927054535982620742),(1322,14462598659850004201478),(1323,4353895527688249614374),(1324,391847256133091353),(1325,752158315597078536),(1326,414377898989232148),(1327,414377898519330836),(1328,454893802491289620),(1329,1582191373794443236556237485244420),(1330,67626139820052),(1331,680108421227929682),(1332,53332018872340),(1333,633895425966095133300089233584),(1334,121510732996742),(1335,135802035544228),(1336,382835107532316680),(1337,1062946280425365637),(1338,3837359656632313847816),(1339,531454996156563478),(1340,15905554492),(1341,1482916),(1342,15053020595190753755202),(1343,1144019866924589109),(1345,5152341173534668555024111376777366),(1346,123159463567514),(1347,1148545463832297670),(1348,247711724743057416),(1349,680108420758126662),(1350,713079154663467799570886598672),(1351,3252549),(1352,292183169190877664491053064261),(1353,14765236369),(1354,69826907979838),(1355,531478088451285062),(1356,50581561843732),(1357,14765236371),(1358,4685803660271455836545386384670838),(1359,4501537037571811065906),(1360,1017911383462019235),(1361,237708063293524588112805756934),(1362,140203236565190),(1363,9076798002144061571095),(1364,8523579452),(1365,65424968818708),(1366,15772418269),(1367,414377898989232153),(1368,531472590490353686),(1369,67626139820100),(1370,50583239688252),(1371,4353679326865300561939),(1372,129208187396260),(1373,17114218650),(1374,32989040255012),(1375,109962438172777),(1376,7674638261116055158917),(1377,17114259626),(1378,113811601629341),(1379,14647012061241271173124),(1380,8560284664479895593158),(1381,1153052361323290800),(1382,828762947018973320),(1383,463904850170945558),(1384,905320292393558156),(1385,14832099388),(1386,16779141298),(1387,123708548112408),(1388,2576128491667288936085706539925510),(1389,454892702778335252),(1390,14832853170),(1391,1843393),(1392,120408536825988),(1393,140203504943297),(1394,140754603131115),(1395,140753461944465),(1396,10537353361),(1397,531458844581601318),(1398,14362787959),(1400,67103352950441143751065734),(1401,1148555360443678945),(1402,463904850171043881),(1403,130307162087642),(1404,292185285143130409415026720791),(1405,118757524570247),(1406,10671595660),(1407,35666521781434042695475239),(1408,1925298),(1409,311984466314865308045613858822),(1410,382838957232504857),(1411,118759605084183),(1412,8523395679932774949014),(1414,9445881521099734081767),(1415,1925303),(1416,12349530247),(1417,193137990638882247014325813254),(1418,129204026114188),(1419,119860593524883),(1420,382838957366747161),(1421,3837386668332527419400),(1422,7600887321316763615376),(1423,8191327264457341984921),(1424,1004372544080232510),(1425,100617260425342),(1426,968375087236792479),(1427,100616656674969),(1428,3984965149811403948052),(1429,436895896656183316),(1430,1035923583283822759),(1431,113261577224326),(1432,8523710556),(1433,486445941139071012),(1435,9261373541367982907558),(1436,3984965149813551734820),(1437,3837377677628564643910),(1438,12953395353),(1439,9076870067985376362694),(1440,47152018080079915230937104),(1441,1013431976714698945),(1442,1112518865702125732),(1443,4787215710103102958645855959416982),(1444,3286111874179291240596150509764612),(1445,1148547663124029610),(1446,12949965645805820968966),(1447,21103887995129252705357533728846757894),(1448,792727003912708241),(1449,1026943871617933408),(1450,1148547113166889158),(1451,8560320698774136848516),(1452,3763523139640452431888),(1453,1582191373794258791633498526580740),(1454,633902378359595103555808583705),(1455,122602056810528),(1456,16778698906),(1458,999917878961684551),(1459,4990052185540049432698621602742404),(1460,274854729019061305799199555590),(1461,1053962173263904832),(1462,1053962173263806516),(1463,50583239294995),(1464,3837107435809445978117),(1465,12961311734124079252163651856108781572),(1466,436871705521192977),(1467,2576128492272046993798200480104454),(1468,3726625148992582090772),(1469,463926291654434857),(1470,252563344724350988826827685894),(1471,2576128492272047016320048250077190),(1472,463926292661215268),(1473,17614238568164229386743450646725435398),(1474,101167352160420),(1475,1053962173263822902),(1476,1008892082800304153),(1477,262470492148165809933201719312),(1478,486445391383273513),(1479,119688341966159519812812806),(1480,4990047236500343923828957760905298),(1481,1677885447),(1482,4989925902353725485285291006828552),(1483,6198813157480253694084),(1484,1062976521022054601),(1485,53332421550100),(1486,1053962173263708200),(1487,12349513861),(1488,67078128689202),(1489,69827176611919),(1490,572024230804463647),(1491,136127071398036826470888273034426607255556),(1492,572010485097603098),(1493,688333048816540419273290604562),(1494,52232909922324),(1495,427877700808679444),(1496,292768063391211537),(1497,14462679751585358856222),(1498,797194311400996900),(1499,5704802324),(1500,105784551419031454325391380),(1501,10883876259756947587076),(1502,89160825144518992206118918),(1503,46734747738132),(1504,973052910733325468065098907668),(1505,3837233542096906035205),(1506,490942942623146004),(1507,6510207008),(1508,32947065962167475334619174),(1509,75566940325728392431321220),(1510,184665178586120197),(1511,864790645533081752),(1512,101553347930352102320373776),(1513,436899747496984607),(1514,12953510069),(1515,2147688455),(1516,4353900032386247475235),(1517,436900847009046560),(1518,3837251552646923583513),(1519,257511175503540295367609491477),(1520,1008905833407086688),(1521,468400752277372933),(1523,292756517445337105),(1524,283744370790965268),(1525,292185285143130405016711774231),(1526,106115154485412),(1527,486445941138989091),(1528,3984965149811403989012),(1529,118479416146543790589607942),(1530,100067638698036),(1531,436884902009765913),(1532,1153045214564942025),(1533,51682885672982),(1534,8818295833249102749794),(1535,8707854109071898083485),(1536,5963285945831363328468749115473928),(1537,468400752277348360),(1538,292768064666329113),(1539,882795697455300741),(1540,3837377657284981891077),(1541,140203706294487),(1542,980472087565787576298069237766),(1543,247607957051727731906119254020),(1544,19607695129203419520865495694713159684),(1545,140750441865397),(1546,564532698138107373520033136656),(1547,17614096571487847502423012084151386128),(1548,1062976521022021796),(1549,100063477383175),(1550,6174711875),(1551,819754649997312054),(1552,31433584114150981452881941),(1553,2393581841383643347899954636202005),(1554,6510313551),(1555,3837283095438648746009),(1556,1157550457016320096),(1557,292766963879583761),(1558,628911625031406149845175746576),(1559,50583642480708),(1560,220690126978818056),(1561,752698978318211617057430175752),(1562,1819489437118480400),(1564,454914145604149308),(1565,973040820109872077192202076164),(1566,3837377677625946963973),(1567,1071984270166646947),(1568,14765236357),(1569,571992890830872617),(1570,257510570782376071020819980296),(1571,69825498619964),(1572,869268401066344501),(1573,262469585527588075253608267780),(1574,2048768509300306193827614299308036),(1575,609122116668419397081599647780),(1576,35667149065321336745279526),(1577,328785314866995220),(1578,4501537037571945283634),(1579,486447590608248900),(1580,33551602663466231138893873),(1581,5922721126019523259307649279262724),(1582,499956736397221924),(1583,4501537032622934736915),(1584,53332488216599),(1585,7084369478953727197336),(1586,46733807747091),(1587,831925025987217026776547139600),(1588,15504023733),(1589,67076719550524),(1590,8523404677778193956936),(1591,120960037986461),(1592,572010484829167641),(1593,4501537039771236974642),(1594,15369437365),(1595,67076316897340),(1596,3984965149814021595204),(1597,3984951634066867298345),(1598,1076460377775333538),(1599,572024230268117079),(1600,572024229194113079),(1601,69825297129527),(1602,3837386668332997222408),(1603,140203504967863),(1605,14499438109751106387972),(1606,1764762774112797123438590556241924),(1607,1071986469256953937),(1608,15504023721),(1609,572022031244574771),(1610,3837377684774584754217),(1611,12064648055249806393410),(1612,135252279746710),(1613,12349513897),(1614,571992890495377430),(1615,16778502291),(1616,2048163),(1617,454892702778163205),(1618,8707854107422362206348),(1619,212947450041573385342862540804),(1620,2109625640120602663034315274764292),(1621,160627567726412864958653021312499385942020),(1622,436884902144081951),(1623,436884902009823263),(1624,9076838541686392299686),(1625,3726625139097782788121),(1626,436884902143983641),(1627,2028429149014349121198275170451460),(1628,35667370430758769427931209),(1629,71335183677961895713243301),(1630,205521622862499596563317391364),(1631,423386197889835033),(1632,572022031244836955),(1633,999917878962077719),(1634,2576170576490284032236265043787782),(1635,10256632927401948676119),(1636,982954919263072627079889969158),(1637,4686004471159463534630),(1638,531476438915391558),(1639,42207978893596004802757520400305283222),(1640,12148162597),(1641,127005875265686),(1642,1067461420562292834),(1643,8375794705194437501081),(1644,207994783005455591848856928262),(1645,7248568412),(1646,14832058428),(1648,10256632915856673923093),(1649,116004986986516),(1650,1062946280089821317),(1651,6161744005855139651654),(1652,436895898602479641),(1653,436896998315434009),(1654,119988322837214792702394374),(1655,21103644591356310488466182758950109190),(1657,486445941139406916),(1658,3984965149811873849380),(1659,106179065827373837923690248959914928029700),(1660,20272775699273879990605115785906167814),(1661,119988322837214792366891014),(1662,2150175607069896720337866078683142),(1663,436884902009708561),(1664,144295842289536806560234485352461299482630),(1665,35665710034617308832768041),(1666,119687567288492211101597762),(1667,119688157624837165476757564),(1668,6510305340),(1669,571992890495377446),(1670,17614096561584326929975633642000613382),(1671,973056536625205464232729034756),(1672,118780098020886115820675078),(1673,973046562987099060803037364230),(1674,4353895519991534002198),(1675,3800421139085892444185),(1676,148379895306585960579731324446134734209028),(1677,531472589483565078),(1678,1582191373794627758048966672064521),(1679,53332622876704),(1680,436900846606229529),(1681,1004402782663532690),(1682,292170473846228521325665894420),(1683,1582191373794258791636246970105860),(1684,14462814860124271362078),(1685,4353895523839958917142),(1687,2555846082063747991168796903096350),(1689,270245118056128547),(1690,1153052362330144937),(1691,3726625148993857298457),(1692,4353895523839958990921),(1693,35667370430758767548620841),(1694,53332622319625),(1695,140754603163879),(1696,1148555359906701527),(1697,140750441865385),(1698,69823915659915026832359586),(1699,112711284588701),(1700,1031430429688012966),(1701,129208120172745),(1702,982954919004746136508650536964),(1703,91882088771732427979923472),(1704,3837377668281373466660),(1705,454917992216961065),(1706,1040432131183288473),(1707,4353900032388126613551),(1708,119687235224564391571881990),(1709,972878136168620168),(1710,572022030170857527),(1711,77380661366798129219289256),(1712,3984965149813551693844),(1713,7181475900),(1714,454892702174224403),(1715,59379802611732),(1716,3984965149813551734804),(1717,106115020038291),(1718,74357461333478982599090322),(1719,896316943174353028),(1720,1035923583082487941),(1721,9076838516946373992598),(1722,1153061708850012379),(1723,74357719596934553291792550),(1724,70125113957525223174865049),(1725,12953493657),(1726,454916894383218748),(1727,7084364974254185283648),(1728,1022384193541914674),(1730,1153061709118619823),(1731,864791745782644800),(1732,1747441190741540880),(1733,9371761233896812986494),(1734,70126146975193350909526149),(1735,8449514110450958409861),(1736,572024229798092847),(1737,8449545644995675234437),(1738,8560118009301033877637),(1739,1044936279962296453),(1740,8560118009301034123397),(1741,1107986675685253289),(1742,1107986675685277831),(1743,140754603131118),(1744,69826908110942),(1745,864774695432921112),(1746,864790094702682136),(1747,572010484829044798),(1748,2150185509078721673959301611405318),(1749,119688157602319167339905084),(1750,120956816351372),(1751,436900845800652817),(1752,436899746289295377),(1753,999917328065290387),(1754,9076798002144061472947),(1755,74357535088955371766227094),(1756,135252279746726),(1757,454910297112125460),(1758,1040457421293019305),(1759,1112518865903722660),(1760,936842741811388549),(1761,436895897461628953),(1762,1144042962843959422),(1763,2555821323262962247516906628186118),(1764,9371774751292563423358),(1765,137454725513370),(1766,1144035262504083582),(1767,12148048019),(1768,6107603004),(1769,572024230268092503),(1770,127558852665510),(1771,130857454854279),(1772,1062977070777917636),(1773,137454725947618),(1774,463901001746030614),(1776,4685936917165052977193),(1777,9076667379610442473622),(1778,119988322805682997972582406),(1779,328785314934104086),(1780,55531847393340),(1781,30528955991957792698474521),(1782,119988322859732790503743494),(1783,9371972910221762240575),(1784,1744480360882367976155257424183302),(1785,137453651771549),(1786,14698299549),(1787,96768768639116),(1788,486444290798067732),(1789,743154968391180329),(1790,13540261456164526620678),(1791,1482885),(1792,101167284011060),(1793,436871705521209361),(1794,12349513765),(1795,224854423347252),(1796,262470492037476332793594617908),(1797,6789217030038277103708),(1798,572024230804963375),(1799,55617265910073566033616981),(1800,50583239335955),(1801,3837377677625947004933),(1802,414377900465627161),(1803,220693975605084177),(1804,38387195193896963911598121),(1805,3837359656632314044433),(1806,7986839612),(1807,1067479020399607971),(1808,6641512467009475428400),(1809,391847256133115929),(1810,69825498636350),(1811,8486529193584326156325),(1812,864791188107345973),(1813,12961311734122568021084137928221917188),(1814,1040444774560276533),(1815,54429986775078),(1816,4353823461296977666073),(1817,125355600715860),(1818,1040444775902503069),(1819,572010484694786101),(1820,121508920295477),(1821,1125997774451720333),(1822,12349530293),(1824,16778698922),(1825,932342990406950973),(1826,1012664271464551554390421651462),(1827,531454995149824019),(1828,12282405033),(1830,11074248858),(1831,11074248851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e406a82a50c51 0x15043b144e5887e 0x135c35785810b96 0x10bc55486a106c2) (w 0xfda2e8c683111e 0x174424343f7867e 0x2aa4267845f0762 0x89c0d680ac8ba3)) (q (w 0x233c6ea8c3f03ca 0xfdc39b884d0ba2 0x1b2c4698259051e 0x21ec41986290b5e) (w 0x10e406a86250da2 0x2b1442640ad887e 0x21944a4833f102e 0x230c45784e5015a))) (q (q (w 0x10ec25184a7117e 0x1b44365887b11a6 0x100c20283fb06da 0x28c3128629051e) (w 0x2b621f843901aa 0x205c161878b1c85 0x10141fd833f109a 0x1894368887b0806)) (q (w 0x35421c843f0146 0x21344d889fe86db 0x13e422f864511fe 0x17242ee86b11196) (w 0x22fc26787790b96 0x2e3c0628a550f0e 0x277c615841b174a 0x2aa41b38c4306c2)))) (q (q (q (w 0x223c3e4842f06da 0x145405687f9051e 0x1a0c368887b04b2 0x20cc31286cb11a6) (w 0x10fc0518629054a 0x29ba12cc0d50872 0x27dc23486c90656 0xcfc4268691102e)) (q (w 0xa9443d86d317ee 0x10f41fd843f0552 0x1fe41478403080a 0x18943148259118e) (w 0x10fc21c80d50146 0x3bc24640a3815a 0x3560d28210815b 0x16212cc5450339))) (q (q (w 0x379451f436d8dde 0xfee13e822687ef 0x244a201c07f02b9 0xa8408244058322) (w 0x10e60ea82ea885f 0x288221dc9050ec1 0x10fe33e843d8592 0xc2a234c38f1431)) (q (w 0x1c2408144e58592 0x148420985248ba3 0x188e10f812c8827 0x376a37cc46b098d) (w 0x2032387c5510d26 0xe942bb4781867e 0x206a3c3c5ef03be 0x57a3c5c80b0ce2))))) (q (q (q (q (w 0x12623c6c0851382 0xe841f347c98dce 0xcfc442406780ce 0x2be05180ae87cf) (w 0xa7a3e6c0a3138d 0x28c541429f8146 0x20ce0518b2e8ff3 0x264a426c0a31639)) (q (w 0x28c14d48658146 0x5e05180168537 0x2d9a43dc0a3131d 0x28c58b488f8146) (w 0x560518014915f 0x2662006c0a30019 0x28c66748bf8146 0x46605181189187))) (q (q (w 0x387a423c0a3108d 0x28c71a48c78146 0x233e0518e2c9197 0xa0a448c0a31121) (w 0x28c45542838146 0x22ae2ed856e8147 0x13f629384b309f9 0x21a2469cd230929)) (q (w 0x19c447149138cda 0x19bc489494990de 0x18042c849139292 0x25ae0cf82109293) (w 0x22aa4c7c1e50619 0xa8c3e648ab835a 0x26662ed89189327 0x23624d8c16d0259)))) (q (q (q (w 0x239a4e3c8351bd6 0x11a631a88d708d2 0x21f4510c0e71555 0x271e6e189c69453) (w 0x143c51ac605015d 0x2372540c6c30d82 0x221c475865f1b86 0x29fc16e4a838cbe)) (q (w 0x18dc46e80e7158b 0x5c3c74aef8cbe 0x6b42ed8a469617 0x2a1a58bc2db1c3a) (w 0x3bc0964a878b6e 0x2c5e31b8b16963b 0x2cbe67c8d4d1b55 0x2cd646a83b91549))) (q (q (w 0xa3c2f58c8f07a1 0x22c42d7805506ce 0x18042d88b35075e 0xcfc58288db154a) (w 0x198c3308aef0c6e 0x20d24e3c9c7030e 0x21f24e3c9c71b86 0x271e31a89c719d2)) (q (w 0x39c59ac33f05b9 0x271c46b888116c7 0x16dc31249c78c6e 0x2a944714b678c02) (w 0x198c46a4be58776 0x322648f88e0986f 0x14142508cdd0a65 0x18c43658455186e)))))) (q (q (q (q (q (w 0x2f946444533867e 0x30de33186610c6e 0x198446d86010d89 0x2362647c5050d96) (w 0x323c61b4ccf923e 0x271c577833f0a66 0x30de02483e28a67 0x14ce31b8b630a65)) (q (w 0x21fc605c6011815 0x271c5778533110a 0x3502299c6630cc2 0x2d8c41a49c78c02) (w 0x14ce31b85331052 0xee430085b71abd 0x197c46e4b638d9a 0x5c00687a0991f))) (q (q (w 0x18044b94cdd802a 0x23a443589738d9a 0x33a64b98aec99bf 0x14ca678c4490a3d) (w 0x22da647cc8f13ca 0x23aa67cc5af0b56 0x39c32f863514d2 0x34b631a8a689a47)) (q (w 0x39c332866119be 0x323c69186911a46 0x5c00c4c8f8a66 0x1ea266fc015001a) (w 0x348e0068015002e 0x14ca698c4a10a75 0x269a299cc8f15be 0xb346b74c8f8d22)))) (q (q (q (w 0x197418b8db89adf 0x2a0c2998a250412 0xcfc5554a839482 0x360e10280ae9557) (w 0x27da6eac2c9061d 0x164c6ea84938926 0x2cba6edc5b90c02 0x152c4a44b2f867e)) (q (w 0x36646b74ddf8b6a 0x37ae32b82090b2a 0xc1c70ec65312e5 0x1a8270fc209062e) (w 0x18c431b82db1156 0x38b6129880a9157 0x38d6330866311c5 0x34b271fc33f10f9))) (q (q (w 0x219a696ce3f01ce 0x390e69686651442 0x3745978ddf11b1 0x22543e78aab01c6) (w 0x8245148a21117a 0x2a0c29986310cba 0x236a514ce431a5a 0x19846968a291442)) (q (w 0x22d42a584689443 0x16e430085970b22 0x23a446f886b0412 0x2a0c299865d1442) (w 0x11a633286630cc2 0x2a0c2348e1f1c59 0x165e332865d0a66 0x11a42cb89ab10dd))))) (q (q (q (q (w 0x11a629986610cca 0x4122cbc33f10fd 0x1e0471f833f1326 0x29fc34882c91646) (w 0x38a24c9c5330cbe 0x16624c9c9930cca 0x35022a8c6070aa2 0x18042c94a21966e)) (q (w 0x217c2c84a298b72 0x2c1446a485f8b32 0x2882541c6630c6e 0x11a45418a218b72) (w 0x824300865d0a66 0x2a0e4c98aef0a66 0x219a510c6011441 0x18dc5418665160a))) (q (q (w 0x2c1446d4a839326 0x18dc4c98a830cc2 0x11a43688d429327 0x2a0e29989931482) (w 0x1b3c555c2a106e1 0x264c2348a830a66 0x14ce54987cc88d3 0x18cc1c785ad0acd)) (q (w 0x2a0e2e48c589327 0x14b6313852d0c51 0xc32577c063027d 0x11e2597c31b0412) (w 0x2ba59bc635071e 0x1ac0a04d2d80d6 0x377e31985669a87 0xb6c01180e11875)))) (q (q (q (w 0x1b1261dc63705ba 0x262a70fc5f109ce 0x3674432498b8402 0x390e2698b369b3b) (w 0x14ca725c20d0b29 0xaac49845338d22 0x182e305885e9263 0xc6c6ce80af0cae)) (q (w 0x22fc47c4e518412 0x39563188c6a9ca7 0x46272bc0050f31 0x29b42634119801a) (w 0x2d2e1288b4a94db 0x3400a80170f39 0x396e00a87f29cb3 0x1afa37cc50b0df1))) (q (q (w 0x34d272ec68f0a16 0x6dc4c94d358b72 0x397e0ef85749327 0x137a730c4c91881) (w 0x108c0af4e638846 0x327a732c3a9010a 0x1a345864e678d22 0x26060858980961b)) (q (w 0x22aa734cb5907a1 0x16c42a5865f14fe 0x39ae49887cc9157 0x18dc0db8a7f05b5) (w 0x20fa736c65f11de 0x29040878e6d165e 0x11a4402866311ca 0x2cba455c8ab0cbe))))))) (q (q (q (q (q (q (w 0xc6464c4e6d821e 0x2904087865d1156 0x11a4402866311ca 0x124c64c48ab8cbe) (w 0x22ac32e8601154a 0x19943f686630ffa 0x864169832d08d2 0x18dc6d182da8927)) (q (w 0x11a424989fb08d2 0x11041e644938432 0x39be71f8b1693f7 0x198c46f85971ca9) (w 0x39ce02e813a9ce3 0xcfc58b4e758f9a 0x21ac7148e54962f 0xb2459185329cef))) (q (q (w 0x197c3c080731cf3 0x31ac455866510b6 0x18c47378b171102 0x39be19f82da962f) (w 0x198c31b88e1036e 0x335c5434e7b962e 0x333e31b8cce9cfb 0x333a48fc91f10d9)) (q (w 0x39f273fcb17067e 0x377c1c788b518da 0x31b65a988e7036e 0x31b26efc145015d) (w 0x22ac331833f1caa 0x39ec58b84930432 0x199473f8e771cfe 0x399c73a881098db)))) (q (q (q (w 0x1e0416488cf1646 0x6dc16d885b0d22 0x21fc42d8883021e 0x197c31b8b1718da) (w 0x124c45586650cc6 0x39be31b8e6e98db 0xf5c1c181071395 0x179c61f85770746)) (q (w 0xf5e2d9860716aa 0x272e26d84dd1a45 0x2bb433183d7132e 0x198473781ad17ca) (w 0x3224331881b1156 0xf5e3318637067e 0x258e4b18651138d 0xf5c4cbc505021e))) (q (q (w 0xe7c5c34c3f9156 0x27bc24a8b551bb2 0x322628283b90b66 0x231a737c63705b5) (w 0xee46a28c8913de 0x1a34347801693df 0x11dc1db83ce9913 0x241435180490ec2)) (q (w 0x219c16e80e10282 0x6bc4f788610b5e 0x21741928e6f036a 0x18c431b8c3f0f66) (w 0x864331866105a6 0x124c63683d7067e 0xf5e32e86651156 0xcfc1eb8c3f123d))))) (q (q (q (q (w 0x31b424986650c6e 0x21fc4cb885a87af 0x198c2498c6d07ae 0x23521ebc8ab0cca) (w 0x2382249c6631ce2 0x2354459899317ca 0x11a43fe8493094e 0xf5c45586630cc2)) (q (w 0x235c4c988b48927 0x11a43ff88e7094a 0x2a9424889f6923f 0xf5c24988ab0c02) (w 0xf344e9844a8923 0x1dc420d8477076e 0x30ec35086a30eb2 0x3954433499385ba))) (q (q (w 0xcfc332849110d6 0x247c72a8cce8923 0x124c1eb833f0922 0x1cc73c880c8923) (w 0x197c248885b10fa 0x264a248c8ab0cca 0x1fec3fa85af1b46 0x128c25087f10f46)) (q (w 0xf5c24984910a2a 0x198423486310c6e 0x5c72d43d78cc6 0x25cc3f64491801a) (w 0x11a445583d70cca 0x124c34888aa8927 0xf5c67488aa8927 0x378a318c8ab0d22)))) (q (q (q (w 0x18c408786379c3a 0x124c1eb88ab0cba 0xf5c3328e2c8927 0x142c4f643d78926) (w 0x2d541f4841d170e 0xee403785bb0db6 0x1a47294493894a 0x2cbc588810b1ca2)) (q (w 0x20dc18d88ab0cba 0x11a433187fd07ae 0xcfc72a88348c63 0x18dc41446db87ae) (w 0x1fa441c810f0db6 0xf5c45584690cba 0x19746ed46378c62 0x18dc10486311156))) (q (q (w 0x218472188668c6f 0x1fb41eb88270926 0x19744558aed08d2 0x124e332863710d6) (w 0x21b236dc14701b5 0x199431b8493162e 0xc8c36689328927 0x18dc3f688270926)) (q (w 0xf5c455866508d2 0x141425189628927 0x11a43f48837021e 0x124c1eb88ab0cc6) (w 0x18c41048a2087af 0x1974455849307ae 0xf5c6058aec87af 0x84a1ebc8ab0926)))))) (q (q (q (q (q (w 0x32846ea84938492 0x289432e86911586 0x21bc2348803021e 0x19841eb8e350cca) (w 0x18de037813e8c63 0x1994437843d0c61 0x197471a84691006 0xf921ebc3d70cc2)) (q (w 0x392a21ec02b0066 0x1f2406d44698aa6 0x18c6166846d022a 0x1f2633d820f061d) (w 0x22ae3e487c3015d 0x55248fc3a50069 0x2a1406d4933828e 0x258e1648107028e))) (q (q (w 0x25ce70687650d61 0x1bf24c9c67b0611 0xb244c946fd8daa 0x14824c9c4a9021e) (w 0xe4423c49978302 0xe3c36e8a2a93db 0x150c2a28b8293df 0xe3c2b389ef16f2)) (q (w 0x16c42344a21836e 0x77c4f78854944b 0x2db42118035035a 0x2a4c0aa8aad097e) (w 0x1c26988ab00ee 0xcfc42487d10b5e 0xcfc41240778592 0x2a160f28bb49157)))) (q (q (q (w 0xd4187878d035a 0x57c0aa84230662 0x1f445b685af0102 0x1a4c34a833f1092) (w 0x12a408788ab00ee 0x311c33d89630592 0x1de4c981370146 0xb824c9c67b1ae5)) (q (w 0xe2c3b14aad81d2 0x2ad435386850d0e 0x288453f8c6b09a6 0x20fc58bc8bb0b5e) (w 0x21643f188a911a2 0x1fc3de407780ee 0x258c5dac15f1707 0x2f9655484c90146))) (q (q (w 0x133426a85c912e5 0x237471f8be49817 0x277a61dc07717cb 0x30ec4274c3f9816) (w 0x6c436f407780ee 0x13542e487649877 0x311c40c4c6d899a 0x20243c08823199f)) (q (w 0x28fa03bc07719d3 0x266c5cd8bbf0d12 0x117c0c0835b19c2 0xed42088c969ae7) (w 0x28f428f86890d16 0x325e277899b1b4e 0xec01f8ab10fa5 0xdec6d388989bb7))))) (q (q (q (q (w 0x2df62198b7c9bc7 0xb7270ec4ef1999 0x38d667080ff01a6 0x3682656c34b1959) (w 0x310c554823118da 0x235444a883509de 0xfdc16d4c6d988e 0x1a1c721c0e10832)) (q (w 0x2ad44e486a70d0a 0x23742698c6b1532 0x1f8c45488d1107e 0x12942bc833f18da) (w 0x331c3224c6d80ee 0x31fc4cd85cf0696 0x132c3bc4cc78d12 0x2df2725c5210826))) (q (q (w 0x6040c48d731886 0x1d6c3868cc71c96 0x2fec1da87590ec2 0x213c277845f1c3a) (w 0x212c42c882510a2 0x129463687af108a 0xbb408f80770782 0xcfc42940778af2)) (q (w 0xedc3af872698db 0x398400c41fd83fa 0x1d7e05189631552 0x337a4b1c0e90dbd) (w 0x2c3c3e686951436 0x31b43af881c9ae7 0x89a03bc07711d6 0x9dc13e84631bca)))) (q (q (q (w 0x17d42e586b30c8a 0x1341c58ac714fa 0x13ac28d83d1079a 0xedc34181131c1a) (w 0x1c4c38b875b0dee 0x12042bc818b0e22 0x16bc43987b710f2 0x196c2478b3e8e2f)) (q (w 0x2e9435b86810be2 0xb2438b84f302ca 0x220c2a584a90cf6 0x21cc3db88791442) (w 0x220443b85af110e 0x300c0fe822a891f 0x23405c80531c36 0x21dc24085af091e))) (q (q (w 0x22042bc82ed0952 0x34c56d839a83fb 0x3fc5df89670002 0x1d8439e870d19c2) (w 0x2fec1da81630eb2 0x21fc277845f1c3a 0x47c0fe83c1094a 0x2204443857905da)) (q (w 0x1acc13e861881a7 0x16c42fa86250c5e 0x13ac22084430ec6 0x44c70685270bb6) (w 0x34c369868309a6 0x21e451088830a96 0x16bc44388730f6e 0x2dfa0fec88110ee)))))))) (q (q (q (q (q (q (q (w 0x2a5435985270b92 0xd4434184d30226 0xbb40fe86f70e96 0x21cc3db887901a6) (w 0x20a443b8843110e 0x347a0fec0771102 0x1dc440888709e6 0x111c2698526891f)) (q (w 0x220443b848f03fa 0x1dc421882901a6 0x38340b6835083fb 0x392c3a686891336) (w 0x2fec1da87590ec2 0x129443f84ef1c3a 0xbb406981fd0782 0x210c43988790af2))) (q (q (w 0x1dc44088871052 0x27ca03bc07710fa 0xb7416d81b5035e 0x36e2069c64308ce) (w 0x1dc18d82090cf6 0xc1c32b885e80ef 0x82433d86b10be2 0x299c27241fd89de)) (q (w 0x82433d81fd0c76 0x1da1a8c87f09de 0x3bc5fd40778e6e 0x17d62778bfa891f) (w 0x18660e681e11021 0x124e18784930669 0xcd238bc83304dd 0x2e3a0d2c30f034a)))) (q (q (q (w 0x148467081890e12 0xd2c2778a4d17f6 0x2ba4057474d984a 0x34b23afc00f028e) (w 0xa4c5c5485f8082 0x299e1b284130a4a 0x1bdc5df870b19c1 0x2b6e0c08189198a)) (q (w 0x299c14883b10ec9 0x2ba621983650826 0x1a2434585f715b6 0x117c277899b0d6e) (w 0x123256dc43306f6 0x204a59fc03b007e 0x31b64108bbf8762 0x2a8a0d2c1a50925))) (q (q (w 0x2fec4274d2d8166 0x3946388818a9b73 0x318467080bb0e12 0x396e52685210a3e) (w 0x398663f857d0c89 0x1f8c45488d1162d 0x2c5e5f284a51c6e 0x1a1c51e8e430d4d)) (q (w 0x134c54c863d0d0a 0x234453f88e518d6 0x2f966ed8e371152 0x390e3bc87071c69) (w 0x13342448e6f8be6 0x34c6568c7f09aa 0x38fc3418aa909de 0x236c46a88bd112a))))) (q (q (q (q (w 0x2264277848681a7 0x34a738c37b06fa 0x2c5c5f282ed023e 0x13bc59f4e7780ee) (w 0x237458b8e770fa6 0x20d258bcb1717ca 0x20fc5f2c8ab188e 0xd6c2904b17962e)) (q (w 0x253a73cca951cef 0x3ac1c580cf18aa 0x1bfc53484790036 0x36cc52a845d0fa2) (w 0x139c27584f3093e 0x134c6d880a31cf2 0x213c1de8849188e 0x47c33e810f094a))) (q (q (w 0x364442588450f5e 0x1d3262ac8570d06 0x3894427874d89a6 0x1ebc42c8c5510a2) (w 0x1dc176811f162e 0x1b9c0ac4b1799d2 0xef42498651093e 0xb2433e810f094a)) (q (w 0x27541a58e6e98ab 0x133c3418a950d62 0x2a8a674c33f1552 0x39be1b083630526) (w 0x160c563821b1559 0x2a8c2a383670c8a 0x39bc2d28b8f129e 0x292c4734aad9b22)))) (q (q (q (w 0x2cc66f822d036e 0x1f341b3864f0d2a 0x2c3c55680b10526 0x33a427b8e6f0d5e) (w 0xbb422f84cf0952 0x2aa420d87d9113a 0x1a0c6c8833f0d42 0x237c46287d70b4a)) (q (w 0x47c0518c5511ae 0x2aa4264883911d2 0x214c40e833f11d6 0x2c4a556c077162e) (w 0x147c5d28b178176 0x2ba62ace0d0a42 0x1f0c4c380071526 0x127c6d986511022))) (q (q (w 0x134c0398c5509ce 0x43c252887d077a 0x1edc43c811f0cfa 0x203405182c90d06) (w 0x3154269887c99d3 0x47c674887f09de 0x220434187b710f2 0x1dc5568843110e)) (q (w 0x33a61438b2c955b 0x39ee1648335060e 0x1c5a73ec3e7188d 0x134c73c4e7f8bd6) (w 0x1cdc5564e81988e 0x3a0e28c8362955b 0x287e087867d143d 0x2ab418d81a90951)))))) (q (q (q (q (q (w 0x36442f98b769d0b 0xb247424e878d66 0x18ec590849e9d0b 0x360c1864b2188ba) (w 0x17d44714d839622 0x333e3c08cce9d13 0x287e24f8659143d 0x1bc745c31b0271)) (q (w 0x38dc4044e8d955a 0x3a4671b88509d1f 0x3a44277848f1d19 0x4e2247ce85094a) (w 0xec41e74e8580d2 0x25ec74289549d1b 0x2ab440c831b12da 0xbc568496d891e))) (q (q (w 0x265418187bd10ca 0x170c45f82430482 0x42c09984a90592 0x25b4021810f020e) (w 0xbe2478aad0636 0xc6c742897b1b05 0x253c0c48dae891f 0x32b426a84cd0be6)) (q (w 0xcfc5548da11b22 0x23043e988b30d06 0xb7438080ec92db 0x17cc19f8d0705b6) (w 0x18ec23384330d62 0x25b4244848d0c86 0x30fc6d040ed9ce2 0x3b41f386831552)))) (q (q (q (w 0x34ac42840ed9ce2 0x3b607688571092 0x2ab24b6c0630271 0x263c2c2497b891e) (w 0x20324c7c4870c7e 0x21fa4bdc02f12f6 0x3bc087887d17f6 0x287a4bdc02f12f6)) (q (w 0x19f408784a5077a 0x25ec27384ef10fe 0xbe5568077005e 0xba4bdc31b1c79) (w 0x7543d4402f8e6e 0x1ef24cac2eb038a 0x287e17581c503aa 0x30fe3b5872103ed))) (q (q (w 0x34ae3578ce70619 0x355a71ec48f1039 0x363c55188e70a82 0xd8c1b0828f0172) (w 0x363a749c7d7118a 0xae461f4e95917e 0x15043228583056e 0x1abc3568e9511ce)) (q (w 0x86400d8e930692 0x3a4e3ec87d7113a 0x6274bc8bf0471 0xbb408f8e93164e) (w 0x62749c8810636 0x1674473898b1d2a 0x3a4a74ac7d90b36 0xc6c74a8881067e))))) (q (q (q (q (w 0x235c22f8bfb09ee 0x42c09988df0952 0x38f4077810f020e 0x1dc4748aad10a6) (w 0x75400c402f805e 0x25ec0174133838a 0x81411c402f955a 0x38f62778e8083ab)) (q (w 0x123e411810f091d 0xc0421e845910c9 0xc6c45f82410486 0x1f942e1810b00de) (w 0x3a0459387969d03 0x3a060378e8b020e 0x1f942e188bf0481 0x3a4e0e18e968483))) (q (q (w 0x42c74083030481 0x12a4037831b1d16 0x1dc556848f077e 0x334245402f805e) (w 0x35c403a407788ce 0x2a404f813b061e 0xef451b87f90cb2 0xcf2120c10f0cfa)) (q (w 0xc0e373830f165a 0xc3a247c8c70add 0x28dc32c8385033e 0x5623fcc10f0cfa) (w 0x1b9e37385110972 0x1f42463c4eb17b5 0x149a105c30f0416 0x1941054aad8882)))) (q (q (q (w 0x19f4318813b10be 0x90418a810f0592 0x125a105c02f0af2 0x15e41ef8a390606) (w 0x8da181c10f0cfa 0x8ac2c282930522 0xc3c42a81e50a82 0x335c3fc846b091e)) (q (w 0xf0442587af146e 0x4ec03287d10092 0xc5433e8631021e 0x18a42f58854846f) (w 0x161c14785410be2 0xc3c0f2822b0b0a 0xc0c11b83af07b6 0x2a40b0813b0092))) (q (q (w 0x15e4120820b014a 0xb2441285a50cfa 0xbc18a810f1c6e 0x1daa0b0c3151d22) (w 0x582105c70703d6 0x144424c41619c7a 0x84c32886950152 0x69616481a48427)) (q (w 0x134c62a84e71346 0x1edc43c867d0d06 0x2fec2698e5a846f 0xbb411b887f09de) (w 0x5842bc802f023e 0x43c2fa887e846f 0x5860b0823701de 0x19f418782130349))))))) (q (q (q (q (q (q (w 0x34a109c0a30592 0x47c10980d38f9e 0x5842bc802f05da 0x8dc0b08818846f) (w 0xbb408f80d2846f 0x58411b810f0af2 0x90605e8524846f 0x17cc4a7818906ce)) (q (w 0x13346c88da1195a 0x1a0c2778aa909aa 0x58411b88348607 0x8dc0b0884e846f) (w 0x10641cc4237862a 0x8dc0b0887c891f 0x8de0328d6e82c3 0x15e471b80d31069))) (q (q (w 0x21443a68e2481a7 0xbb408f87370f5e 0x213a3fcc2c90352 0x6a406987f90e6e) (w 0x584176811f0592 0x1fe65838bfa81a7 0x21f416481a910fe 0xb240d4887f09de)) (q (w 0x34e069802f02c2 0x6a409f82370779 0x58633e810f1186 0x2aa42648a931ae5) (w 0x8de40e87d9067e 0x220411b873710a5 0x43c10940d381a6 0x39cc57e80ae8427)))) (q (q (q (w 0x232c5da48c380fe 0x2cb66a985669347 0x38dc55484c91345 0x19f43188213067e) (w 0x3a4446a49a3805e 0x230a4d1c9a3176b 0x1f2446587d1000e 0x19ec08786310592)) (q (w 0xbc4d1885710a2 0x3a3c40c48c381a6 0x2c43e648c39186 0x36846058aa89197) (w 0x13bc19f86830462 0x213a4d1c4811ce2 0x230c06989a31c7a 0x331c72548c38e6e))) (q (q (w 0x117c5488a3c9347 0x302e73e88da97b7 0x19442368e750709 0x28c43f810f0932) (w 0x31543c084e709de 0x47c3418c4709a6 0x1ee43db8879005e 0x210c06988850cf6)) (q (w 0x34f411540d39186 0x230c069887c998f 0x1a0c2698c5481a7 0x34e39b80d29187) (w 0x34c440823710a5 0x2b44c740d38e6e 0x502056c5a30762 0x58211bc31b00de))))) (q (q (q (q (w 0xbc0b0498f8636 0x35b44bf41618636 0x25fe104867b0b6a 0x13bc244863b03f9) (w 0xd46736835083fb 0x22c20b0c16101a5 0xbc09f4cd79c6e 0x21226b6c0d30636)) (q (w 0x3a240568cd799ae 0x3b65da84ef01da 0x2cfc45e8e3f0605 0x13bc6058e7117f6) (w 0x13bc6b680ef1b72 0x3b2181c161176a 0x47c181806f160e 0x584069831b005e))) (q (q (w 0x1ef471b87d081db 0x264c1858aef059a 0x586104867b0636 0x2ed40b080ef03f9) (w 0xbc0768e6d0636 0x13bc46140ed81a6 0x47c4c7887f10fa 0x1edc43c80d3005e)) (q (w 0x34c18d80ed06a2 0x22d4077863681db 0x58618d80ad13aa 0x1c2c1b180bb0ded) (w 0x3bc71a83d11a56 0xec40a08ab10092 0x13dc176811f0b46 0x50411b88b48283)))) (q (q (q (w 0xbc4c788df02c2 0x1f5c46280d30636 0x23a44408d91067e 0x3b442988d70d06) (w 0xc2c16680188283 0x620b0c67b1326 0x18c0b081070efa 0x356c104867b0636)) (q (w 0x34c01780ed0282 0x301a069c0d312f6 0x5061d180ed83be 0xf320b0c2131045) (w 0x16120feca3d0a2e 0x82e52480ff0416 0x82c15c80e11589 0x13c40fe838b0722))) (q (q (w 0xec454b84871562 0x1f8c46885a51152 0x29fc63541fd88be 0x208c3f28e6b0d02) (w 0x23c447281fd1176 0x58408f82ed107e 0x58606988eb005e 0x4ea0fec8910f2d)) (q (w 0x1a043e6420b821e 0x174109ca7f0d46 0x134c10581fd0fca 0x1f8c45d85af1442) (w 0x7f641f88d11152 0x334c3cb80650275 0x23ac087863103fa 0x19ec51241fd8cf6)))))) (q (q (q (q (q (w 0x1e5c083813a8417 0x28f41c480ed0416 0x16bc51088ef09a6 0x22a43f188bb0776) (w 0x8de472882311a2 0x2bc32786030b1d 0xebc2db89311cd6 0x1f94077810b0916)) (q (w 0x208c09d845f0cf6 0x84a11bc8e5046e 0x1d7c3cb42138fca 0x84c050809f00ba) (w 0x23bc41184d30416 0x23443f185af1442 0x82e45d83bb1152 0x208c47584d30425))) (q (q (w 0x8dc105806b01a6 0xbc411816103fa 0x1ae06988eb107e 0x34c035873710b1) (w 0x5860178d5b00d7 0x22ec1d88b071561 0x263c472816100de 0x1ac18d802f11e2)) (q (w 0x134c51e402f81a6 0xeec65888ef071e 0x23940b0806f1176 0xbc33d82091cda) (w 0xbe03580d311d6 0x2372035c3df0779 0x3362017c0d3005e 0xb6c17082b70572)))) (q (q (q (w 0xadc15c89f281a7 0xb6c170839302c3 0x1b6a0fec1b71aa6 0x33444ba420b88da) (w 0x219c4368213871e 0x1bdc1498be2846f 0x1c1c3858c8b0607 0x17dc1bd84f30202)) (q (w 0xaf44e6803b086e 0x2b3c47b8e2f0b0a 0x8dc1a8c1f11256 0xf7e017811f0b4e) (w 0xbc1ef8347046d 0x134c23c42378586 0x20ec1a3838f1642 0x23fc11b8827106a))) (q (q (w 0x8de1e083bd005e 0x21b21efc6db1059 0x169c1a888671702 0x37bc5c088668c63) (w 0x2e0441d4637868e 0x23fc31b8631106a 0x8dc32682e9035a 0xba211bc02f023e)) (q (w 0x84c44146198c32 0x21f4161820b0c32 0x311c4334213846e 0xf0410984a8846f) (w 0x84e0178325026a 0x20bc1a3892106a1 0xd1c1a8463190c2 0x21a441b86378b4a))))) (q (q (q (q (w 0x18c608f8631094a 0x18c443b84a510fd 0x1e82109c02f0426 0xba40f081cd0416) (w 0x230e26989ee8db7 0x1b6c47682e9035a 0x129445c89210586 0x4d410988e311b6)) (q (w 0x219a109c02f064a 0x18ec495848915b6 0x2cfc4cd8da7139a 0x15fc35b46db89de) (w 0x320431e82f71c3a 0x264e08f86da931f 0x209c41a8347131d 0x1d34433498f89de))) (q (q (w 0x47c4c983470f66 0xbc109898f005e 0x327c32880da8e9b 0x1aac2c14993828e) (w 0x220c2a08a258c8a 0xbbc16189930c32 0x169422f8de113aa 0x216c414887d03e2)) (q (w 0xbc19281350e9a 0x1d923a6c21309de 0x134435b82f703da 0x325c31e86890d16) (w 0x236c43783471902 0x2294466883d110a 0x13bc25483c10e9a 0x84e01782130902)))) (q (q (q (w 0x7341ef846d1059 0x159a1efc2e903c2 0x1d3635a863919a2 0xd9462e829314a9) (w 0x134428c86b30ef2 0x159c4f786390a86 0x2b1627984eb071e 0x21743d9874d19a2)) (q (w 0x21b41c785af10c6 0x219c252886107be 0x38aa1efc13510d2 0xbdc17c81810312) (w 0x1d3661289cd0a42 0x11ea56dc1db05d1 0x322c23182f9019a 0x1e72577cc1d0ed6))) (q (q (w 0x230e0d688c30416 0x724461820b0f1d 0x230e1748cf915b6 0x2b6c0e4820b0f79) (w 0x398a461c2e91186 0x57c0aa8035097e 0x12944614b2180fe 0x7461e48c3826a)) (q (w 0x7b437286ef00b2 0x89c11681810312 0x159a603c5ab06ca 0x19046458c3d872e) (w 0x32c384810105f2 0x13cc3d486e514aa 0xa4454a81db0392 0x23040d68c070526))))))))) (q (q (q (q (q (q (q (q (w 0xba42d588990fa6 0x12a446a88e10782 0xf7e1ef811f1186 0x1a2460d843716d1) (w 0x230e64089cd0d6e 0xbc192891707bd 0xf7e01783250586 0x20b45b4c1db1641)) (q (w 0x21a4161820b0146 0x4d409b83df068e 0x1de21efc02f064a 0x1a2c64b875909a2) (w 0x266c21983b50d12 0x325e2408de31c3a 0xebc2f885b70b25 0xbdc24386b703ca))) (q (q (w 0x13bc640863d0c76 0xf042bc8c9710ce 0x1d363a6847a9963 0x36c0aa86511c75) (w 0xbc6584cd3828e 0xf7c24084a90426 0x62438689a29963 0xed45be87590ec2)) (q (w 0x219c22f89d51c3a 0xd243d9885d10c6 0xf0465883470696 0xf7c24084ef0952) (w 0x84c2bc802f023e 0xbc48b832487bf 0x9fc39181f89347 0x15147178a3f0d66)))) (q (q (q (w 0x106c26586390a86 0xe3c2b589ef0ace 0x118c38080ea8a87 0x1c0623c8a3f0046) (w 0x20ec2d48cd10a85 0x20c44158835068e 0x209c10989a30af2 0x1294417802f064a)) (q (w 0xc9416183df106e 0xf042544543805e 0xd1c2a18481192e 0xbc1ef8827106a) (w 0x20421efc2130af2 0xb0c1058adb0146 0x7b42fc4543826a 0x273435b868905ee))) (q (q (w 0x9024d1c4ef1336 0x186449a42418172 0x90416189930456 0xd341798b7d1a7a) (w 0xed43ad87951346 0x13bc4ea8e1d01fa 0x150c254887f0782 0x1edc42d882910fa)) (q (w 0xc94109857907be 0x1daa109c135005e 0x404383870b0606 0xaec15e816f0bee) (w 0x24ac6f08acf11ee 0x62181c34703e2 0xb0c10580a315b6 0x6b42b343df8952))))) (q (q (q (q (w 0x2be22a1c2e90a7e 0x16946f08acf1c5e 0x2ec551493583e2 0x24d42db88e895f3) (w 0x32c641c8881068e 0x16542c7819f18f9 0x17241ca8ad898fb 0x159c14982910d66)) (q (w 0x38bc113863d1666 0xbdc4e6834705ee 0x106c2b54cd9868e 0xf545f085729a57) (w 0xf562a585550b1e 0xf561ea864d122d 0x2f8653d81ad19b1 0x1f5c44e859303ca))) (q (q (w 0x33661a3893511d2 0x2ac41788d811aed 0x23a422f8cd9075e 0xd1c35985f1126a) (w 0x334c00c4cd983ca 0x19341748adb0146 0xf544738be119b2 0x227434186b30be2)) (q (w 0xd1c49a88e90fae 0x237c65888391102 0xc9409a83df094a 0x84c017886b11ae) (w 0xf546348b5287ab 0x129446f893511d2 0xd1c09a832507be 0xbc43588391102)))) (q (q (q (w 0x38dc43341358426 0x4021eac8410427 0x1b9457787090002 0xf7e6d88c6114aa) (w 0x215a577c1df0751 0x47c5f0c3511816 0xbc1ea84a90902 0x18c447143d59242)) (q (w 0x302e36d8c968c63 0x18c460586db11b5 0x47c1ea83c1094a 0x38dc42043d5805e) (w 0x32c638180ea8c63 0x6e42318cd38dc2 0x27bc51584790362 0xb441054a2b871e))) (q (q (w 0x103c577898899b3 0x21543b185b1148e 0x28ac2ed84eb0b92 0x134c0898a950d66) (w 0x211442588490d06 0xf5408f8e370f5e 0xdfc5d18c4c95df 0x3a426884cb0c72)) (q (w 0x29844f7856701c2 0xf326a9c1b7071e 0x110c1c585b11486 0x13ac2f885c90ec6) (w 0x1a0c0898a950d66 0x1554422884b1092 0x2bbc2d78cd68717 0x331428d86b49487)))))) (q (q (q (q (q (w 0xf3410f844306ca 0x36c46308b59079e 0x213c71f8d028a37 0x290e0178a4310ce) (w 0xf042bc8c971769 0x10ee21d83b495df 0x230a577c4a515dd 0x23d453381ed0312)) (q (w 0x3204344868b15d6 0x225445e88d509de 0x12945778867109e 0xf542bc8a430782) (w 0x386c58943d5805e 0x2dfc3b38527075e 0x1acc63085c90be2 0x1a0c2698113152a))) (q (q (w 0x21dc2d78a211106 0x1edc43988790952 0x2bd444288a310fa 0x1d9e57581ed03ca) (w 0xed43ad87951345 0xf04252887f1c3a 0x210c43e8af50ece 0xbc08f83d510b6)) (q (w 0x1d9e2698a2a87ab 0xf52105c1090415 0x84a1eac135129a 0xd1c700802f068e) (w 0x84e09a802f07aa 0x2042105c2d10415 0x1cc051820b1882 0x288643e84a91347)))) (q (q (q (w 0x290e2908b170a3d 0x129443f84ef09a6 0x1edc43c811f1442 0x216c1a6834f10fa) (w 0x25344214a21805e 0x4d410983d51442 0x20dc4c78c968427 0xd1c41a83c1094a)) (q (w 0x76c3c843d5904e 0x2094175820b0146 0x20d41ea84a91c6e 0x4d401782131052) (w 0xf5619f8d028427 0x76c0e489470031 0x4d41ea885305d6 0xbc4358839068e))) (q (q (w 0x2ba209ac2131102 0x84e0f688c30312 0x209c41b84ef1905 0xec01e82f49443) (w 0x2bbe55986b295d3 0x3204344868b14cd 0x31a440f4a67868e 0xd445158821162f)) (q (w 0x206c25288130b5e 0x20641a384d31c7a 0x202c40487a7101e 0x4d40178ccf023e) (w 0x2dfe0c08e4486a3 0x203409a8351100d 0x4d609a881d026a 0x36d21a8c1f114ad))))) (q (q (q (q (w 0x16dc63e4cd78c9a 0x356e24a82e90caa 0x82c0518adb1059 0x21a471b88410586) (w 0x38f401788671016 0x5026b6c02f10ce 0x13cc533414180ca 0x3a4149835f1a4e)) (q (w 0x6dc5308c0701c2 0x212445b8d0315d6 0xd1c5748889115a 0x233c00d87bc94cf) (w 0x29840f480cd13e6 0x236c64e8aeb0416 0x18dc44a884f11b2 0xd1c574811f0902))) (q (q (w 0x1e84032813e919f 0x327410580a301de 0x17c44ed413f90ae 0x18f44e686b309ce) (w 0x19e417a82f903ca 0x340e383810093b7 0x2f861a3892117c1 0x152c42485af0715)) (q (w 0x47c5f086791c6e 0x213a1c5c481068e 0x22446a24be187aa 0xe2c71b855510ae) (w 0x120431b834717c2 0x1d9c42a438b823e 0x33e45338e37108a 0x276a448c34715d2)))) (q (q (q (w 0x224409f83b9160e 0x120431b8347026a 0xc941c588cf023e 0x4fe5f28d6d005e) (w 0x84a1c5c4d10ec9 0x2bac35b86890d16 0x23d46d3899b0db6 0x378c46a884f09de)) (q (w 0x13bc3fc4213868e 0x4d408f8213176a 0x4fc6b6802f064a 0x1adc13f838a8427) (w 0x1a243458aeb17b6 0x13bc4c78c971902 0x20ac41a8837104a 0xd1c017813f0426))) (q (q (w 0x190c4f6413f9ada 0xf7c52a82f91916 0x39a2109cae91b62 0x145c1b28293043e) (w 0x7a410983df8a32 0x1e82109c43503da 0x276a28bc98503b6 0x14661dc8b0901de)) (q (w 0x7b41ef8c1d0425 0xba46fd86f68427 0x125c38583af1c36 0xaf407786b30202) (w 0x84c17b82f50c7a 0x139c1a38ae90902 0x162109c4f3086a 0x7b4375822b17c6))))))) (q (q (q (q (q (q (w 0x1d9436b8c59011a 0x1fe62ef86b30bba 0x222445b86830226 0x18dc1a38cf90426) (w 0x84e27584350902 0x1a0c08985ab0ff1 0xf0428c88a511da 0x139c21a84eb0426)) (q (w 0x18dc1a382c31aba 0x84e47f811f0902 0xacc32c8aa705f1 0x35b409a82128ff3) (w 0x18dc46d4213827e 0x172420c8b769123 0x2ccc0f686b30ace 0xbe417a863d0c82))) (q (q (w 0x2ddc6628a9e919f 0x7b41ef851b071a 0xe36279834705ee 0x1acc2b385c91b51) (w 0x190415d82bd1666 0x11741c6451b8c7a 0xf7c0778db10932 0x146c17b82f903da)) (q (w 0x13ac2738481068e 0x1fe448b438d89e6 0x19e41a38d5d09ce 0x22c4668838c87bf) (w 0x2a5427385190ff2 0x19e41ef8e3311b2 0x225445e88910af2 0x4d408f82130f9e)))) (q (q (q (w 0x120409f8d6d068e 0xe360dc8c3c8427 0x3bc24b83af0b09 0x15042d081f1159e) (w 0x146e32687f887bf 0x82c0518adb0f21 0x84c54a84e70a36 0x4fc6b68347026a)) (q (w 0x302c1c58bda8427 0x1adc35a868b0d12 0xe341c5874c8ff3 0x7b43fc88e10b56) (w 0x18ec344868b05ee 0x37844e686b70c72 0xe2e1a38de30d6a 0x76c08080cb0f51))) (q (q (w 0x233c37b870b130a 0x2b1460382930522 0xd1c5748de3035a 0x16ac27784f3086a) (w 0xe2c27788e114f6 0x35b4017811f11fe 0x1d921c5c213027e 0x15942b38c5d0832)) (q (w 0xb0c17486db035a 0x1a243458e3311b2 0x266c35b88ff0c72 0xe2c44a88d509de) (w 0x4fc6b68347023e 0x84c510802f0426 0x28ac58b413f805e 0x208428c88130b5e))))) (q (q (q (q (w 0x2a5440d863709ce 0x333c74784d31c4a 0x201c3d3880f1032 0x47c6b68347027e) (w 0x7244c8413f826a 0xe2e05e89008427 0x9d413c8c9305ed 0x268c30c88428c6f)) (q (w 0x13bc43f851b0416 0xbc42d8a9509ce 0x1d9a36dc80d10fa 0x221428c88771aa6) (w 0x139c277887f07be 0x1b6c44185ab152a 0x216c3db8873023e 0x18621efc87d005e))) (q (q (w 0x82c4d188430586 0x134c52184ef10fe 0x21f43db8879023e 0xf7c1a6834f101a) (w 0xbc42d81351052 0xe546264619827e 0x3a430484790c8a 0xad40db8a6101c2)) (q (w 0x1d360f886d88db7 0x221433c83b91ab5 0x28ac16188770e9a 0x1ab443f86db1086) (w 0x139c27584ef0d5e 0x220c2d584d31486 0xf7c1a7834d0c32 0x21cc43c8135023e)))) (q (q (q (w 0xbc414885b0f6e 0x330a09ac13f10fa 0x16942c386fb075e 0x924057413f83e2) (w 0x51c6e5801487bf 0xd1c1ea461985a2 0x1d9e16889148db7 0xd23fcc5ad1455)) (q (w 0x3845b7489180ca 0x117c2318100919f 0x2aa47418c80922b 0x3124c7c683068e) (w 0x17e43b2879b088a 0x149413f857f088b 0xbdc47a84870d6e 0x18f431d86890d16))) (q (q (w 0x1e6e27783471902 0x31424c8c6831741 0xc0a4d1c5a70762 0xc0e1a385a5126a) (w 0x21412d889f09bd 0x640a3815502b2 0x28c53d889f83b6 0x1b6c429881d0fb2)) (q (w 0x220441c802f10d6 0xc844a64135826a 0x37da4f6c84113b7 0x70c4164a218532) (w 0x10d435b4a2b83a2 0x3846324a43886e 0x2a7e152826e94cf 0x3ac13f802515dd)))))) (q (q (q (q (q (w 0x1c1c38586ff0dee 0x2a9e52180cd0202 0x1acc385827f0ded 0x2a9c23d863b122a) (w 0xc8449d49159486 0x2a9e4ed88089277 0x1adc4e6857f05ed 0xd1c2778c971c3a)) (q (w 0xc844a38994958b 0x251c21c8810932b 0x10e64ac884312d2 0x213c1908947143d) (w 0x25a60748ca292b3 0xd9450fc0bd0a4d 0x9fc4614aef8312 0x387435b81890762))) (q (q (w 0x13bc3cd8ac511ea 0x1e6e1a38a4315d2 0xe2a461c0e105b9 0xe2e1b2852704f2) (w 0x334a47ac4f3132d 0xaec23d8479072e 0x245417c49978c86 0x1e6c665491585ee)) (q (w 0x24523cdc34709de 0x28f248acaef11ea 0x2ba448a879b06f2 0x16a44f74915868e) (w 0x294e2ce8a52958b 0x2102318c3210c61 0x216c3188e371936 0x18c07688548c63)))) (q (q (q (w 0x11e43e889970712 0x190c15e820b0146 0x1ebc42284d3122a 0x326c076c11f1012) (w 0x1fc0e88a9e922b 0x21fc1058811153f 0x176c0518c5509de 0x1edc43c811f0226)) (q (w 0x2c5e2698683101a 0x38dc07683211229 0x26545da40ed8c62 0x3b41a38de30f36) (w 0x4d40178b170c62 0x263c19f895881db 0xbc076886710fa 0x58c55140ed826a))) (q (q (w 0xd841b182750172 0x1e6e16382e68c63 0x4ce4a3813305d5 0x342a48ac8530642) (w 0xd1c19f88a30c62 0x231408f89150c63 0xbc43581350fae 0xed2076c0ed1102)) (q (w 0x9d420241358eb2 0xd841b18aeb0172 0x26560298d26880b 0xbaa09ac1351561) (w 0x2c5e19089471b16 0xd0c1ae8a1f14a9 0x106420287791a02 0x1a9c07486850d0e))))) (q (q (q (q (w 0x2af46358ab5195e 0x29fc15a88c314ba 0x134c46888a90fc6 0x1a6432248c3910e) (w 0x1b8452ecbef0a8a 0x28f401280eb0e06 0x265c472845f149a 0x1e5c2d580cb0416)) (q (w 0xba448b81db11de 0x1f8c08f88230146 0x2c5c41f82c31152 0xa4461646e190b2) (w 0x1a1434384191a02 0x2ad467f8caf0d4e 0x2c5c41f86e118d6 0x134c46888a90fc6))) (q (q (w 0x23ac46e88c310b2 0x3b4443802f10e2 0x228c0668404805f 0xd6462740ed8046) (w 0x13ac73b86b4880b 0x105c69546e18d16 0x225450c87f09187 0x1ad24cbc37d06f2)) (q (w 0x4b258bc68b09d6 0x2d412087071756 0xae40718b8f0ed6 0xb6c1708cfb056e) (w 0x1aca599c347030e 0x6bc5d3438b8716 0x39c0db804f00aa 0x30ac5c74b6f803e)))) (q (q (q (w 0x1c642e481bf0d66 0x158456386d5147e 0xb8450c8231004e 0xadc15c84cf09ae) (w 0xb743418aaf0c86 0x231444e87d701ce 0xbc19f8e370ffe 0x255434a87c29743)) (q (w 0x284c48c8249112e 0x2ccc2ed81ad04ce 0xb24656891d0462 0xd9c40c8237051e) (w 0x22f471f8187131e 0x1fec46b87cf112a 0x2462118c02f1742 0x1d8a11bc7cd0556))) (q (q (w 0x34f4096498f836e 0x2e8613e85829667 0x3145bb877719e1 0x1fbc0738b2a9757) (w 0xfda5edc02f1102 0xfde0738b9b1c22 0x368425783bd0979 0x2d142e485b10b7a)) (q (w 0x106444187630aee 0x21fc22e83890ac2 0x33ac5cd8a6908fe 0x21cc43c81130bb6) (w 0x21f4269868301ce 0x12f60d688810fde 0x1a540a48ae1066d 0x21f425e8bda97c3)))))))) (q (q (q (q (q (q (w 0x2f3a118c02f0462 0x39243f644bd83ba 0x2f96743880297b7 0x27ba603c2890c19) (w 0x7ec0ce4c0b8b5a 0x30b623c85810c86 0x253261ecc8b1821 0x3a1c5414c4f8656)) (q (w 0x105457786b31c42 0x20cc3174c518a4e 0x19f459284050b36 0x31441a388410592) (w 0x1ebc3d88825065a 0x39e42ed8683108a 0x61c29384410dc2 0x23d41c544058fd6))) (q (q (w 0x212456288548717 0xa9431785c30b7e 0x149c5da8441080a 0x311c08985db18e2) (w 0x1fac0c3868309a6 0x177c62e8baa880b 0x245c40085ab158a 0x1acc57788f50b92)) (q (w 0x1a0c26981130586 0x1fdc3f887a30fd2 0x176c556862a8dc3 0x149a556c4d30226) (w 0x17c45564bb5882a 0xa3c0c386830d66 0x1b4c20286e1196a 0x2eaa370c02f0462)))) (q (q (q (w 0x2b142ee822d016e 0x105448b88010b56 0xb041ad83590a4e 0x1a0c2698c470226) (w 0x1fc43d187e90fda 0xd241a583470fee 0x40c6f38448955b 0x2e3c06287090eee)) (q (w 0x2b161a4834b068e 0xc3c33d867d11c5 0x314447f886c98a3 0x7942d285ab0586) (w 0x380c112822d01de 0x149c20a8ac5009e 0xd645d18c711c22 0x61c1a38c470226))) (q (q (w 0x1a7a562c4d30d06 0x177434f4c518bbe 0x231c628894f18ab 0x2b12632c4d30d06) (w 0x4b2562c18717ae 0x177405b8a3f0ba2 0x231c2938c650bbe 0x20ec71e8e110ba3)) (q (w 0x134c08982c1122e 0x20ac41888270d06 0xd241a58347158a 0x8b2562c18717ae) (w 0x2ab2632c0550b5e 0x1b4c20286e1158a 0x2f92370c02f0462 0x245c4008d350bbe))))) (q (q (q (q (w 0x2a543598aef0be2 0x134c08985db0586 0x2ab63f887a30d06 0xe2e35a84350715) (w 0x61c5eb868309a6 0x3442556c219155a 0xf241e583c7185a 0x40c224812d1462)) (q (w 0x295438487230ede 0xd2c1a38b8f0de2 0x384460e81870692 0x16042cd82848793) (w 0x190c0ce81fb0af2 0x1d741cd83b308f2 0x1c2c39e8d110e4a 0x4b407281030e0e))) (q (q (w 0xf2405b8db1025e 0x1d8c2e385cb0b9a 0x176c1a4834b068e 0x11044638e11183a) (w 0x40e0c38527082a 0x1abc08184d30ba1 0x39e471e8c1d1c22 0x86462381131746)) (q (w 0x61c1a4834b068e 0x61c5eb84d30d06 0x1b84556834717b6 0xbc11886d3080a) (w 0x11b408a84988207 0xa162f5862e83f7 0x2f321e4c1df1cfd 0x195c49243cb81ca)))) (q (q (q (w 0xec6f84405922e 0x1aa41ab81028ba3 0x1b86380847e8207 0x2dda380c1a70205) (w 0x149c2e48291082a 0x1acc65a8aef183a 0x1a0c0c386b51662 0xe2c0c38bd709a6)) (q (w 0x351c6fa8b6c8717 0xea2391c2c9161e 0x33943e847258062 0xc2459281151066) (w 0xd1c42082c90cfa 0xe2c05185db0f62 0x2cc44048c7110a2 0x134c3418103035a))) (q (q (w 0x1c043f581870f5e 0xd5c354802f0462 0xcb439188088e7b 0x40c0d683471082) (w 0x1aa401782310e02 0x61c1c5873d06ae 0x134c38087eb0f5e 0xd5c118802f0d06)) (q (w 0x188c17a41038d52 0x188e0e689b68717 0x1f641ab889f179d 0xb92380c2190146) (w 0x1c0440e47238656 0xbc081823110a6 0x2952380c3570d52 0x26e441c473d8306)))))) (q (q (q (q (q (w 0xd5c11888530e02 0x1e42081c1030d52 0x8c60e781db0392 0x34e2380c67b149d) (w 0xdfc2c0489f88be 0x170c4ab49b786f6 0x11e2518c3bf12af 0x11041f14a4f872a)) (q (w 0x236046818c955b 0x170c45f8175015d 0x5d4102823a82eb 0xb82562c5c3117e) (w 0x13740af4b2588ee 0x4b25edc00d179b 0x59c7374be586b6 0x3b2616cc4306c6))) (q (q (w 0x1a4c00a4c9382c6 0x136c26e86198c32 0xcdc34a8618992f 0x325c64dcdad010a) (w 0x76c3d08cad828e 0x2b1a661c0a314f6 0x1541154ccb804e 0x334634a8c9e999f)) (q (w 0x33960a38c9702b1 0x56403f81470fa1 0x158a675c0a302be 0x1e72678c37906fe) (w 0x28c53d81db195a 0x1de2656c2c3103e 0x300c6004cfb90ba 0x30360be8c0c9803)))) (q (q (q (w 0x20ca685c1671545 0x211c695c155028a 0x2db43e8825100fe 0x33ac26d84dd192e) (w 0x35163d888090146 0x330e1618cc31041 0x354e6d680850c31 0x76c4168d5b992e)) (q (w 0x37d440580a314f6 0x65c1144d6d8586 0x310c52a86f50326 0x356c11846f59856) (w 0x131a6adc80714f6 0x356c11884db08de 0x374a6b7c80714f6 0x3226b8c437086a))) (q (q (w 0x35c44604d7380ba 0x540068b0a9ae3 0x1cf60be873c9617 0x2d826bbc5db0c49) (w 0x124e16084930236 0x2db2628c4d718a1 0xe46964d8189ba 0x36066c08cea9a5b)) (q (w 0x362e0af807f0f21 0x286a35acc2d0d69 0x39243f54c2d89ba 0x2e144a382309b4f) (w 0x37d45878d80970b 0xc6c5c288091b63 0x2e1610c82c91b4e 0x369e5c3807f1799))))) (q (q (w 0x2eb65d78bad182d 0x160c0fb8bbd08f9 0xb8432082b70572 0x22925dec45f05ba) (w 0x240a6dac7f11aaa 0xd841b184f704f2 0x240e3418a950d66 0x240c1b08279169d)) (w 0x1a0c35981030a2a 0x1207 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14942159955973048942596),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(20,77380661420835825108852808),(22,125358017388681),(23,1144037463540572278),(43,9740061028098951421956),(44,9740205143287027277828),(45,193140408490553001469529890820),(51,574474001664461018863875989637),(53,128108541304969),(56,756688309946753156),(57,121501739647029),(58,900812294115631236),(59,531472589483319315),(67,108312365498509),(70,10625756957861667389464),(77,14942214005766452543494),(81,1335453),(85,1582206226354241226135316910358532),(86,55617339742085306919870537),(87,95668115996806),(98,15089787958356128956422),(105,207994783005572701383093846022),(106,819750801170038951),(107,382836206641291283),(118,1315850145779235573523702049059669615573114886),(127,10256632915856673923090),(128,10256777031044749778962),(129,1008876143438897217),(130,792707207401046069),(137,67077457846357),(140,631420150498008126055739801686),(141,117658147291287),(142,117659959255191),(153,1008907483748835424),(154,118479084213250051027828758),(159,549710667369599468961834393641),(160,1031434826123780229),(176,207993875831552096154192756740),(186,60755311621173496046141574),(199,237708063957665923211175526406),(202,540385680723699096694475761831415703068676),(210,9224480048819228442774),(211,1482789),(212,968375087236792473),(234,55617340003333672759754888),(251,10846928735012546469922),(252,10847144907794660253730),(253,9076798002144061350035),(254,17282012676569867097854626468628463622),(255,70124191579785292424700040),(261,118208037331091),(264,819750800968704162),(265,129754520223907),(266,1035927981732987047),(267,1035927981531652258),(280,99516876472360),(282,3837377660033761067016),(283,9224434986983156326534),(288,53332622581777),(295,129207985635491),(297,106115087179830),(300,3726467505962992566307),(321,923331392703660166),(322,1153049063325302960),(333,106115154256006),(335,106114751643782),(339,1062955625938657425),(344,1153061707910537414),(351,14905212434527920865298),(378,34088551759894),(382,257510268550921167363929022489),(385,21103888012457994960991766700489900038),(386,828762948428431510),(390,101167352037526),(409,17114341552),(412,1392794),(424,35667112162822140841091113),(438,14647039066893768007684),(441,140200686059696),(442,17181450424),(443,89070240825411),(448,887298196832829572),(449,109412279795844),(450,950348591616016516),(451,1022406185653944452),(453,18740379566573784135835670),(454,3837377684775725506565),(457,3837377684774920298501),(460,207996898847158477818741964804),(461,11953940561512800755716),(462,11953940565911115702276),(467,125358017413317),(468,112163609419908),(469,125357748953220),(470,125358017388676),(473,179226167279687),(474,179227241021511),(475,179227241136199),(477,14362935495),(478,15436677319),(479,15436792007),(484,1031411185482776709),(485,382828510462550021),(490,4353724369459785146409),(491,974901),(495,94018848555142),(499,1035933474257084469),(501,8560302670631463493768),(507,1182071540368334500109677942478795286432129030),(508,14942340130748496445506),(509,3837206520499544596516),(510,923326993851793540),(513,120956816408709),(514,15571132597),(515,986377388634980484),(516,1058434982672908420),(518,128657491853447),(521,53332622811168),(528,1153052362061488304),(535,7121204394461896376373),(540,864784047455862836),(541,252561531298705554139634515972),(542,8560226109437932511365),(543,118209782292633),(546,151102985252886795056965713345359145844742),(548,1513254010118275088),(549,1513262256791060496),(564,9076843046385531412643),(568,75566940541931965434445970),(583,269896318663066720822047588356),(584,1053962173263577112),(585,5071211536933376671645037311049880),(587,999917878962077846),(590,74355727132375418844422291),(606,1031429879932190872),(608,1148553160883396786),(611,999920078253867165),(620,262472305979671137239970709570),(624,15034196124),(625,50583239622676),(626,1107986675685179542),(636,12913153249393756520478),(637,12913288357932669026334),(638,866596112242180292797012377630),(648,1144037465621479582),(649,1144036915530088606),(651,1035927431171686502),(652,4685786329110905841208892808740919),(653,67103352950424095817187383),(662,8781713156156256149680),(664,8781713156156256133296),(665,1148538863540740230),(673,8375637058860205514820),(680,9408947492308324499622),(685,454896551404675113),(687,105558821044277),(696,9076798002144061104275),(709,128106528039079),(713,1071984270166769830),(715,963875879145414709),(744,212949262803023434589264822288),(762,572010484829167638),(764,1648378493627318318),(765,1648386740300103726),(772,3837377677628765667349),(773,631423777496863933121885970598),(774,1144045712696983726),(779,1153061708111675568),(780,119860458922131),(782,118210453495961),(785,1062977070777671843),(792,2576158202530131149176991895453702),(795,4686004453566807679023),(850,59380272431164),(858,172883715516334500701347825142579956219910),(859,69826371108926),(860,46733808001044),(866,140754603065566),(867,7674638261116592070796),(874,14351864145614343290884),(875,14352044320389790793794),(876,4353927054535982620710),(877,4686004455216075153449),(878,31435797966661147397750805),(879,14647012050793696116740),(880,144295011522056772753195773999783205969944),(881,14794766178158820032578),(882,14610172612439680614406),(883,1144037465620988061),(884,1049448671051579432),(887,3252489),(888,14351918195407746891782),(889,423386199433338905),(890,95042183096264828350643820300995372570170472970387462),(891,14794640053176776130566),(892,1148538865957134493),(893,4058752127205888016406),(894,10219793473103403728900),(895,3219733),(896,1040432681274720425),(898,3350805),(900,3252503),(902,3350807),(903,1925351),(906,3318049),(907,1062939682617262214),(909,3219749),(910,3252517),(913,7084369478954398318744),(914,112163609419917),(916,3219755),(921,2498849),(923,12282405017),(924,3187055),(925,3219773),(926,118477608307068424572575750),(930,3350845),(932,12953493673),(934,35667370430758769628995625),(935,89070240825351),(937,3219821),(938,8781695141208057897161),(941,3252551),(942,3285319),(943,95668116103315),(945,32947139744651717431099458),(946,33551602663466231138893870),(947,1126035161941237907),(948,436879402505281544),(949,14499438098204019703812),(950,12349513891),(954,3318097),(956,14499618272979467206722),(957,3285357),(958,1107986675685204131),(960,105563585749045),(962,89070240825423),(963,127558718431365),(965,117659959263351),(966,112711754399901),(967,900808995714924616),(968,756693807639068712),(971,1144003375592931454),(973,101167217803411),(974,1026909785281298532),(975,89070912028804),(976,1035916984536039526),(980,963859390498111574),(990,89070240825428),(992,126456052408487),(993,137450900152477),(996,1040432131183337622),(998,1126000522693836934),(1000,810737003167514676),(1017,729666712316706840),(1020,2048751176628414411501050836221958),(1032,864780198695960640),(1035,128657491853468),(1046,819744202422255670),(1049,11879563398),(1059,8043591160838724321420),(1062,828762948428349584),(1071,905319193217540233),(1074,74355690216364324613652614),(1082,148380726074083323128878091581093799051268),(1085,869292046271357062),(1093,6309498122223804792964),(1095,609137229680181815514833797252),(1096,7416473913328426647685),(1097,128657491853396),(1099,119860459036756),(1101,986377389238960260),(1103,4353895523839959015497),(1105,531458844581601302),(1107,1026913084486623269),(1109,810740296265998376),(1111,14631403667),(1119,97318121750662),(1121,468429892825489444),(1123,572010485097603104),(1125,1126000522693754897),(1127,50583239565331),(1129,4990007617582793537179848369430674),(1145,423386197889835030),(1146,572010485164548127),(1147,4058752127206357917737),(1148,8523224525002375504008),(1149,7379512873936181411912),(1150,900820541996081253),(1151,1876149),(1152,23575861470592067547824134),(1153,2576158199205585145240610425602054),(1154,15089733908562725355524),(1155,97311141642300),(1156,15772393628),(1157,2150158270771006118228631549427716),(1158,680108419080183858),(1159,32989040254996),(1160,125909182521537),(1161,126458199982199),(1162,1008899235531980852),(1163,15369412786),(1164,1062946280089821329),(1165,1153045214564941969),(1166,436884902144081945),(1167,8449532113851935424645),(1168,126457260343401),(1169,127558718603428),(1170,127558718603445),(1171,8560320664682497744916),(1172,90713736257586),(1173,463904850171019305),(1174,2097345),(1175,11409809565),(1176,110511455936657),(1177,10537296012),(1178,38387748668284466287271977),(1179,1125997774787289235),(1180,35667370430758769427669033),(1181,1031423832416919705),(1182,12349513892),(1183,1004372544080232558),(1184,572010485164728352),(1185,9076870067985375895718),(1186,463901001410486308),(1187,12349513875),(1188,9408947490659057287334),(1189,945853788618645527),(1190,1507509),(1191,2150158270771006118235229424582662),(1192,833265447134036008),(1193,1049449226176331828),(1194,95668115996756),(1195,8302007721203017785480),(1196,92919000891444),(1197,1044928033423917192),(1198,7121204412059384750216),(1199,8449514106052442112136),(1200,8523364146487569604777),(1201,982950083301467676342885695494),(1202,125906430795912),(1203,47834460618772),(1204,454910295165779973),(1205,819750800968704165),(1206,828755250437603461),(1207,30240126828564),(1208,574469467638996418572978274436),(1209,2576168112700570624422408457125954),(1210,56631627382820),(1211,8412580045369423429668),(1212,2023578),(1213,100617462030489),(1214,1153061709118619879),(1215,69823915515782244624121992),(1216,9408668240540568117401),(1217,1044936280767799432),(1218,1482915),(1219,16778715311),(1220,1062977070912282820),(1221,70126146975197199200444552),(1222,193137991266166129909121024006),(1223,2211045117290069552543043246432293),(1224,69826907758642),(1225,97867072192659),(1226,12961453738228705761251635348446978052),(1227,10201096245),(1228,792723704907964525),(1229,572024229395619902),(1230,1026919682362122292),(1231,292766963275538441),(1232,53332018757652),(1233,35667112131296943449382950),(1234,140203706269911),(1235,1153061709118447831),(1236,1013431976714641561),(1237,12953510057),(1238,122056462278806),(1239,7416419876731041923208),(1240,283744370790965256),(1241,29620711947609596695445539),(1242,11602029752402043787644045980056605914803732529156),(1243,531485236149411907),(1244,1482921),(1245,8523395679382683590806),(1246,127558718357668),(1247,127558718357673),(1248,121509793628330),(1249,16778674339),(1250,16778674351),(1251,1148555359436939479),(1252,6174507059),(1253,8634089657922625970262),(1254,69825297104947),(1255,382843355748802580),(1256,382843355748802585),(1257,468414498119122961),(1258,531476438915391510),(1259,59380540940324),(1260,499958389490360388),(1261,12148088985),(1262,140204243271902),(1263,8523710524),(1264,1053966022695256104),(1265,1744450650320982405170890815881220),(1266,2089153),(1267,8523364151435908800665),(1268,9445881510651823202480),(1269,129208187396292),(1270,819748051182075956),(1271,3837377681477190885412),(1272,828755251309977733),(1273,207993875130454222513822023684),(1274,70126147164348933305843845),(1275,140203706269879),(1276,311984466277931287501548421126),(1277,941309501624598596),(1278,14698340509),(1279,382838957232390169),(1280,3800358072196287201288),(1281,3800484172986323378212),(1282,486445941139144740),(1283,64874877435911),(1284,1040457422434017446),(1285,59380138156092),(1286,414377898519330841),(1287,8560320698774203957381),(1288,328785314464317460),(1289,1062962223813787805),(1290,9445795929614049476777),(1291,12953518129),(1292,382851052867067929),(1293,14765629597),(1294,8707903660214080315556),(1295,436899744678412305),(1296,96218610172044),(1297,9261328500421825994916),(1298,2576158204948905274243567503949862),(1299,328785314934104084),(1300,1148544911861424294),(1301,819748051988135990),(1302,454911396825079828),(1303,3837377677627759034388),(1304,69521536635569527590297736),(1305,515036254428967580543150792740),(1306,1148549307223376006),(1307,7969961829224420925593),(1308,9261238420732495978649),(1309,486445391383535689),(1310,50583374045252),(1311,14610298737421724516418),(1312,17047142519),(1313,8523472958),(1314,16845807780),(1315,129757876101284),(1316,255045572327589054522597621764),(1317,125909249663177),(1318,50583374045204),(1319,454914145604223053),(1320,1062962223411134621),(1321,531485236082286662),(1322,14462598659850004201478),(1323,4353895527688249614374),(1324,391847256133091353),(1325,752158315597078536),(1326,292185285069271356831969910819),(1327,414377898519330836),(1328,454893802491289620),(1329,1582191373794443236556237485244420),(1330,67626139820052),(1331,46733808017427),(1332,53332018872340),(1333,633895425966095133300089233584),(1334,999919527893639302),(1335,135802035544228),(1336,382835107532316680),(1337,1062946280425365637),(1338,3837359656632313847816),(1339,531454996156563478),(1340,15905554492),(1341,1482916),(1342,15053020595190753755202),(1343,1144019866924589109),(1344,77380661420849020254945414),(1345,33551713343930673396203569),(1346,797228950245154852),(1347,1148544913740734662),(1348,247711724743057416),(1349,680108420758126662),(1350,713079154663467799570886598672),(1351,3252549),(1352,292183169190877664491053064261),(1353,14765236369),(1354,69826907979838),(1355,531478088451285062),(1356,50581561843732),(1357,14765236371),(1358,4685803660271455836545386384670838),(1359,129753714761861),(1360,1017911383462019235),(1361,237708063293524588112805756934),(1362,140203236565190),(1363,92919202783284),(1364,8523579452),(1365,17181450409),(1366,7969898772232433369169),(1367,414377898989232153),(1368,531472590490353686),(1369,67626139820100),(1370,50583239688252),(1371,4353679326865300561939),(1372,129208187396260),(1373,17114218650),(1374,32989040255012),(1375,109962438172777),(1376,7674638261116055158917),(1377,17114259626),(1378,60755311661705892692476038),(1379,14647012061241271173124),(1380,8560284664479895593158),(1381,1153052361323290800),(1382,828762947018973320),(1383,463904850170945558),(1384,905320292393558156),(1385,14832099388),(1386,16779141298),(1387,123708548112408),(1388,2576128491667288936085706539925510),(1389,12148162693),(1390,14832853170),(1391,1843393),(1392,120408536825988),(1393,140203504943297),(1394,140754603131115),(1395,140753461944465),(1396,4161200135),(1397,531458844581601318),(1398,14362787959),(1399,436899745752399889),(1400,67103352950441143751065734),(1401,1148555360443678945),(1402,463904850171043881),(1403,130307162087642),(1404,237708971168539468246924066822),(1405,118757524570247),(1406,10671595660),(1407,35666521781434042695475239),(1408,1925298),(1409,311984466314865308045613858822),(1410,382838957232504857),(1411,118759605084183),(1412,8523395679932774949014),(1413,1053962173263970376),(1414,1153061708850094311),(1415,1925303),(1416,12349530247),(1417,193137990638882247014325813254),(1418,129204026114188),(1419,572022030372397118),(1420,382838957366747161),(1421,3837386668332527419400),(1422,83015275585544),(1423,8191327264457341984921),(1424,1008896487021674629),(1425,100617260425342),(1426,3431477241615481217060),(1427,100616656674969),(1428,3984965149811403948052),(1429,436895896656183316),(1430,31435797858561011438919716),(1431,1040432130579177622),(1432,8523710556),(1433,3579091706258489786385),(1434,35737685082132),(1435,535983887169003593),(1436,3984965149813551734820),(1437,3837377677628564643910),(1438,12953395353),(1439,64877494984711),(1440,47152018080079915230937104),(1441,1013431976714698945),(1442,1112518865702125732),(1443,4787215710103102958645855959416982),(1444,3286111874179291240596150509764612),(1445,140203572158695),(1446,12949965645805820968966),(1448,792727003912708241),(1449,1026943871617933408),(1450,1148547113166889158),(1451,8560320698774136848516),(1452,3763523139640452431888),(1453,1582191373794258791633498526580740),(1454,633902378359595103555808583705),(1455,122602056810528),(1456,16778698906),(1457,9408879927316784357544),(1458,999917878961684551),(1459,9445881513402145833161),(1460,1008905832870510725),(1461,1053962173263904832),(1462,1053962173263806516),(1463,14124629614399364303871559000643411974),(1464,3837107435809445978117),(1465,12961311734124079252163651856108781572),(1466,436871705521192977),(1467,2576128492272046993798200480104454),(1468,3726625148992582090772),(1469,463926291654434857),(1470,30830265051100522454581254),(1471,123616244075262640916799494),(1472,463926292661215268),(1473,729669461095850068),(1474,1013410532814127128),(1475,1053962173263822902),(1476,1008892082800304153),(1477,262470492148165809933201719312),(1478,486445391383273513),(1479,119688341966159519812812806),(1480,4990047236500343923828957760905298),(1481,1677885447),(1482,4989925902353725485285291006828552),(1483,6198813157480253694084),(1484,1062976521022054601),(1485,53332421550100),(1486,1053962173263708200),(1487,12349513861),(1488,35667370430758769427734575),(1489,69827176611919),(1490,572024230804463647),(1491,136127071398036826470888273034426607255556),(1492,572010485097603098),(1493,1416241615949024671113285869504796097314422790),(1494,17614197983535865760860709009420877840),(1495,427877700808679444),(1496,292768063391211537),(1497,14462679751585358856222),(1498,490945691871977504),(1499,5704802324),(1500,105784551419031454325391380),(1501,10883876259756947587076),(1502,88308131904519441779598925596907715143698695413989382),(1503,900805694293991495),(1504,973052910733325468065098907668),(1505,3837233542096906035205),(1506,490942942623146004),(1507,6510207008),(1508,32947065962167475334619174),(1509,75566940325728392431321220),(1510,123708816728204),(1511,864790645533081752),(1512,101553347930352102320373776),(1513,436899747496984607),(1514,12953510069),(1515,2147688455),(1516,4353900032386247475235),(1517,8634089656269533184133),(1518,3837251552646923583513),(1519,257511175503540295367609491477),(1520,120407060430980),(1521,468400752277372933),(1522,2398360489895548600328),(1523,292756517445337105),(1524,283744370790965268),(1525,292185285143130405016711774231),(1526,106115154485412),(1527,486445941138989091),(1528,3984965149811403989012),(1529,118479416146543790589607942),(1530,100067638698036),(1531,436884902009765913),(1532,1153045214564942025),(1533,51682885672982),(1534,8818295833249102749794),(1535,8707854109071898083485),(1536,727940178934492593807220350984),(1537,468400752277348360),(1538,292768064666329113),(1539,1144045712696983723),(1540,3837377657284981891077),(1541,3726656680789190975524),(1542,119686534126683053747281926),(1543,247607957051727731906119254020),(1544,19607695129203419520865495694713159684),(1545,140750441865397),(1546,564532698138107373520033136656),(1547,17614096571487847502423012084151386128),(1548,1062976521022021796),(1549,100063477383175),(1550,6174711875),(1551,819754649997312054),(1552,31433584114150981452881941),(1553,2393581841383643347899954636202005),(1554,6510313551),(1555,3837283095438648746009),(1556,1157550457016320096),(1557,292766963879583761),(1558,15101173917),(1559,50583642480708),(1560,220690126978818056),(1561,752698978318211617057430175752),(1562,1819489437118480400),(1563,7969930299079227113481),(1564,454914145604149308),(1565,982954919004692093313122091012),(1566,534943488494844467983945707837240998150148),(1567,1338772745269375909803418336673796),(1568,14765236357),(1569,571992890830872617),(1570,257510570782376071020819980296),(1571,69825498619964),(1572,869268401066344501),(1573,262469585527588075253608267780),(1574,2048768509300306193827614299308036),(1575,864791196161343640),(1576,67076987985997),(1577,328785314866995220),(1578,67077390770268),(1579,486447590608248900),(1580,33551602663466231138893873),(1581,5922721126019523259307649279262724),(1582,499956736397221924),(1583,4501537032622934736915),(1584,53332488216599),(1585,7084369478953727197336),(1586,328789163828871193),(1587,831925025987217026776547139600),(1588,15504023733),(1589,67076719550524),(1590,1035937875927687239),(1591,120960037986461),(1592,572010484829167641),(1593,4501537039771236974642),(1594,15369437365),(1595,67076316897340),(1596,3984965149814021595204),(1597,3984951634066867298345),(1598,609136625549358428175966994597),(1599,572024230268117079),(1600,572024229194113079),(1601,69825297129527),(1602,3837386668332997222408),(1603,140203504967863),(1604,140204578537635),(1605,14499438109751106387972),(1606,1764762774112797123438590556241924),(1607,140754602959063),(1608,15504023721),(1609,10779444394223497818306167185896813492424358928390),(1610,3837377684774584754217),(1611,123709890470035),(1612,135252279746710),(1613,990889785093734547),(1614,571992890495377430),(1615,16778502291),(1616,2048163),(1617,454892702778163205),(1618,8707854107422362206348),(1619,212947450041573385342862540804),(1620,2109625640120602663034315274764292),(1621,160627567726412864958653021312499385942020),(1622,125359426543716),(1623,436884902009823263),(1624,14757629459343813525508),(1625,3726625139097782788121),(1626,436884902143983641),(1627,2028429149014349121198275170451460),(1628,35667370430758769427931209),(1629,71335183677961895713243301),(1630,205521622862499596563317391364),(1631,423386197889835033),(1632,572022031244836955),(1633,126458938171494),(1634,2576170576490284032236265043787782),(1635,31435650401695414199042065),(1636,982954919263072627079889969158),(1637,119988433544700833395154950),(1638,531476438915391558),(1639,3837251556495415623705),(1640,14698127507),(1641,163423802475811881415342080004),(1642,1067461420562292834),(1643,999917878962077875),(1644,118208037306515),(1645,7248568412),(1646,1053968771273293926),(1647,1053965472738410592),(1648,10256632915856673923093),(1649,116004986986516),(1650,15100780691),(1651,6161744005855139651654),(1652,126455314186407),(1653,120958359937076),(1654,119988322837214792702394374),(1655,21103644591356310488466182758950109190),(1656,59380608049219),(1657,486445941139406916),(1658,3984965149811873849380),(1659,106179065827373837923690248959914928029700),(1660,125357748199465),(1661,118783676869411190451306550),(1662,2150175607069896720337866078683142),(1663,436884902009708561),(1664,144295842289536806560234485352461299482630),(1665,14462634679850527547410),(1666,119687567288492211101597762),(1667,119688157624837165476757564),(1668,6510305340),(1669,237713202408908119448632819718),(1670,17614096561584326929975633642000613382),(1671,973056536625205464232729034756),(1672,118780098020886115820675078),(1673,973046562987099060803037364230),(1674,4353895519991534002198),(1675,3800421139085892444185),(1676,148379895306585960579731324446134734209028),(1677,531472589483565078),(1678,1582191373794627758048966672064521),(1679,53332622876704),(1680,436900846606229529),(1681,1053962173935091798),(1682,292170473846228521325665894420),(1683,1582191373794258791636246970105860),(1684,14462814860124271362078),(1685,97317316296838),(1686,29017097570010325697363977),(1687,2555846082063747991168796903096350),(1688,9445746397715669582025),(1689,270245118056128547),(1690,1153052362330136745),(1691,3726625148993857298457),(1692,4353895523839958990921),(1693,35667370430758767548620841),(1694,53332622319625),(1695,140754603163879),(1696,1148555359906701527),(1697,972888032779903121),(1698,123707139096628),(1699,112711284588701),(1700,1031430429688012966),(1701,129208120172745),(1702,982954919004746136508650536964),(1703,91882088771732427979923472),(1704,3837377668281373466660),(1705,120960910074003),(1706,1040432131183288473),(1707,4353900032388126613551),(1708,119687235224564391571881990),(1709,1013429775073869864),(1710,572022030170857527),(1711,77380661366798129219289256),(1712,3984965149813551693844),(1713,7181475900),(1714,454892702174224403),(1715,59379802611732),(1716,3984965149813551734804),(1717,106115020038291),(1718,1013409983864479798),(1719,1013431974097125416),(1720,117656267997263),(1721,7674638252319962136709),(1722,1153061708850012379),(1723,1153052362061512813),(1724,70125113957525223174865049),(1725,12953493657),(1726,454916894383218748),(1727,7084364974254185283648),(1728,8634089656271076827188),(1729,6789226070776260771984),(1730,1153061709118619823),(1731,864791745782644800),(1732,1747441190741540880),(1733,8117324086240580091944),(1734,70126146975193350909526149),(1735,8449514110450958409861),(1736,572024229798092847),(1737,8449545644995675234437),(1738,8560118009301033877637),(1739,1044936279962296453),(1740,8560118009301034123397),(1741,1107986675685253289),(1742,74355727132375419045748880),(1743,140754603131118),(1744,69826908110942),(1745,864774695432921112),(1746,864790094702682136),(1747,70730462464173760880615478),(1748,2150185509078721673959301611405318),(1749,119688157602319167339905084),(1750,120956816351372),(1751,436900845800652817),(1752,8301859090869100191796),(1753,999917328065290387),(1754,6752310064626946039832),(1755,74357535088955371766227094),(1757,454910297112125460),(1758,1040457421293019305),(1759,1112518865903722660),(1760,936842741811388549),(1761,436895897461628953),(1762,1144042962843959422),(1763,2555821323262962247516906628186118),(1764,9371774751292563423358),(1765,137454725513370),(1766,1144035262504083582),(1767,12148048019),(1768,6107603004),(1770,135252212498582),(1771,130857454854279),(1772,1062977070777917636),(1773,117655663714311),(1774,463901001746030614),(1775,783712657228300422),(1776,4685936917165052977193),(1778,119988322805682997972582406),(1780,55531847393340),(1781,609136625549169268745078964393),(1782,119988322859732790503743494),(1783,9371972910221762240575),(1785,137453651771549),(1786,14698299549),(1788,486444290798067732),(1790,13540261456164526620678),(1791,1482885),(1793,436871705521209361),(1794,12349513765),(1795,224854423347252),(1796,262470492037476332793594617908),(1797,6789217030038277103708),(1798,572024230804963375),(1799,55617265910073566033616981),(1800,50583239335955),(1801,3837377677625947004933),(1802,414377900465627161),(1803,220693975605084177),(1804,38387195193896963911598121),(1805,3837359656632314044433),(1806,4686004472810408943686),(1807,140754602025055),(1808,6641512467009475428400),(1809,391847256133115929),(1811,8486529193584326156325),(1812,864791188107345973),(1814,12953501750),(1815,54429986775078),(1816,4353823461296977666073),(1817,125355600715860),(1820,121508920295477),(1823,105558753910837),(1824,16778698922),(1825,144294678971646624732332548403913621176343),(1827,531454995149824019),(1828,12282405033),(1830,11074248858),(1831,11074248851),(1832,14610109554898071912464),(1833,69822255308815611099938950),(1834,65427452108860),(1835,13540207406371123019780),(1836,1053967671761666148),(1838,9445881518900173824215),(1839,1062975421309026437),(1840,2576168112700459921436119235354674),(1842,109964384510084),(1843,17114046611),(1845,9224277360995728564358),(1847,15952318138319020976258692068065607686),(1848,963840147165290563),(1853,9224480048819295674536),(1855,1031414485225668742),(1858,828755250437603473),(1861,824251650810232968),(1862,3837386685926861209608),(1865,55616823449457014810411142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc2e48e4313a9 0x243c6498abc969f 0xbe2649cc9d06c6 0x45c0574c9d9916) (w 0xae416e41178086 0x20b26e9c0e11b73 0x327c6508de39882 0x37c603482389bcf)) (q (w 0x35260fc2c1183d 0x19ec23440d5850e 0x11a63398550850f 0x32622a8c6731619) (w 0x19dc6ea4b0d8cee 0x37ee33a8e5c9bef 0x7ea3e4c2c90f91 0xf5c57541fb8cfa))) (q (q (w 0x228e1eb88a295d7 0x1f0a52bc66d14ad 0xfc5be47c38592 0x227e336889e96fb) (w 0xdba700c315128d 0xf5c53b4e258d9a 0x19e2dd806694ef 0x36726f5c64d1bd5)) (q (w 0xb444c94d9d8636 0x38ae0088e929327 0x38721a8c67106a1 0x16843a64e1d8cd2) (w 0xf2600383c88b43 0x2a023a6c0a31b99 0xdfc6264a818cee 0x2be62188af8989b)))) (q (q (q (w 0x268a1eac3d707a9 0x19a449a49a38cda 0x111621b8444926b 0x2dba28cc66b0a31) (w 0x30945d54b6f8072 0x367633b8d9c9757 0x2ce22d0c66f0b41 0x35b44054b398b52)) (q (w 0x4fe337813e9b9b 0x342a076c2d901d9 0x342e1b183610172 0xbe225bc461096d) (w 0x5a60b58169139a 0x58c5d2863d05f1 0x336608a8cd882d7 0x2f2a71acc9f0f41))) (q (q (w 0x2df271bc00d002e 0x2ac40968055009e 0x38f62ef85629c77 0x390e01f803d0b09) (w 0x206a722cd2d0459 0x22da725c80f15b2 0xb9a72dc5a30b3a 0x37d42484e5d83c2)) (q (w 0x2652731c2c9161e 0x13740064995809a 0x1abc2c04e6989b6 0x39ce1d8889f1cdb) (w 0xfaa73ac10b1359 0x39de2de80650746 0x1bc21f87011461 0xd9a518c4a70636))))) (q (q (q (q (w 0x39161a4834b1c8a 0xba273cc0330701 0x17b45ff4e7d8cae 0x11942444e81889e) (w 0xc240778be49d07 0x346e68d8a5897cb 0x37b46f280dd19d9 0x346e07c8d1a9d0f)) (q (w 0x3034743c33f1d0d 0x3a3e37a86449d13 0x3a46378876f0895 0xd9407b82910526) (w 0xcc40ae4e93825a 0x106c2598a829d2b 0x15da541c9df1552 0x36242924e978bd2))) (q (q (w 0x18643d04d898826 0x13bc65f4e998146 0x3a6e2b08c5c997f 0xcaa74ec4d70ec5) (w 0x17243b14e9f839e 0x13fe27f888e9d43 0xbe40fa81f314c5 0x28c6f141f585ee)) (q (w 0x398a751c80b1536 0x1cdc752c7e71436 0x20ba753c3471d46 0x16ac2d488b91aaa) (w 0x29426aac2c90b3a 0x1c01987cd1d2a 0x21474080b10756 0x177c2ee8e6319de)))) (q (q (q (w 0x1a846e887e70bb6 0x1e8c3f887f70d06 0x33be675880894a3 0x21d4415843f1131) (w 0x2e041c981b70366 0x28e40d24e958a82 0x19f421f84a3021e 0x390c1de8e951166)) (q (w 0x3a566aa85790a82 0x25ca596c1b71659 0x2ece5d187791766 0x36d441583791929) (w 0x145474a8bb306fe 0x1a0c5d182c91aaa 0xe345de4c958cbe 0x29f45a7890501d2))) (q (q (w 0x39cc3228889056e 0x117c6e98ba30a82 0x2ef632f84811bb6 0x313432282d70acd) (w 0x117c1c78a2d01d2 0xed407f848a945b 0x22243bc87590e0e 0x117c6ed8bbd145a)) (q (w 0x33bc6e98c950902 0x2aa45d18c51099e 0xd1c3418d6313be 0x197c6aa83490696) (w 0x2b207fcea714a2 0x236c2a083b11cda 0xc6c21f870111aa 0x355416481fd106a)))))) (q (q (q (q (q (w 0x1f3c44a88b1109e 0x3a9c32f80ff0ff6 0x82c5158d4681ff 0x1a544138869170e) (w 0x379c5968a2d0d26 0x299c6e8880b09ae 0x16a41c786831552 0x219c42088630f66)) (q (w 0x197c07f87ed10c2 0x33ba07fcea7068e 0x3a9c07f81fd867e 0x37d450d8e5881ff) (w 0x21b440f82c9161e 0x3fe1a380ff1457 0x3a046d683a10fe5 0x1f9c73180a3010a))) (q (q (w 0x3a8a516c3470fda 0x28b4528c3470e6e 0x2c945964bbd81fe 0x286c5ce4b25836e) (w 0x2c944038df51437 0xb245188aa9161e 0x56c0a28512992b 0x2e74328808513ce)) (q (w 0x1c3c6fa8e6b1352 0x16ac41e87ad100e 0x28c46778c950b3a 0xd1c75186a90592) (w 0xb245188e3293cf 0x6dc0698b2c992b 0xb2464a8a31106a 0x1f3c44a8867109e)))) (q (q (q (w 0x3fc516834713ce 0x28ac5de81fd177a 0x40c3fd40d3868e 0x197c3548357005e) (w 0x1f9c26e8e6281ff 0x3fc06983470fda 0x2e146a241fd8e6e 0x7f4554833f13cf)) (q (w 0x7f607f80d30992 0x2e1a515c33f0d45 0x202c26d84dd1602 0x28c61618a2d868e) (w 0x1a0c5188a2b1081 0x34c264834703fa 0x2a4c4aa40d381fe 0x3a920fec7c3130e))) (q (q (w 0x28ae3f38e6309ba 0x28c600780070fe5 0x240a515ca2b01fd 0x2e16341865f0d6a) (w 0x1cdc5154bbd867e 0x2aa24f3c0ff13ce 0x28ae2d5833f164a 0x2e9414a87330319)) (q (w 0xd841b182790172 0x1a0c19f818d8d66 0x14544f38a2b0cbe 0x342a399c0d301fe) (w 0x2ef44f34c9584f2 0x145439987db1192 0x3582399c0d301fe 0xe3c2d48b3905b2))))) (q (q (q (q (w 0x2ef64a687ea93cf 0x864195865f0db6 0x1d9236dc7ed06ae 0x131a5d9cbb3012a) (w 0x26e43f54d0b8992 0x197c28a86310fd2 0x1fb436d87f70f46 0x35b4420463181fe)) (q (w 0x39ba36dc80b1456 0x197c621836302d6 0x2dea515cae91486 0x310e32f830306f6) (w 0x1d94389808d06c9 0x13d427b86e318b2 0x133c617408d9486 0x1acc0468bb289ef))) (q (q (w 0x1a746784bb38cbe 0x276427b8bb3183a 0x1acc6288a95071e 0x57a5d9c65f0d06) (w 0x1c3c3c7807f1cd2 0x204c45c80a319ca 0x1a7c26489a8985f 0x1acc628808d0bba)) (q (w 0x30bc54a84e70d06 0x290c5748c431766 0x145432f85ab1456 0x1c3c4e589a898b3) (w 0x330c28c8c591036 0x2a5427382191a8a 0xf545d98c2f094e 0x28ac5218ae91886)))) (q (q (q (w 0x272e28a865f0b56 0x146434e8a3d1131 0x272c1bc88a519e2 0x139c5d98c2f094e) (w 0x310c28a8a2b152a 0x197c2d58a4315d2 0x1b6e31880ff0db6 0xd5c4818e2913d9)) (q (w 0x209c3d988630cbe 0x34c39986db0c62 0x1acc64a83609207 0x197c5748a43152a) (w 0x1b824e5c5150d06 0x2e0427b869d183a 0x2092370c38f1476 0x276c42449ed9ade))) (q (q (w 0x7940d6895a9457 0xebc1c4858512ea 0x170c037895707d6 0x1b844f68a2b094e) (w 0x314419f85410be6 0x260a370c6830cbe 0x256e03785c30642 0x137428c870f1a45)) (q (w 0x33bc42b808d09b6 0x27644ad88451012 0x170c03783eb0712 0x2ecc61789ed094e) (w 0x1acc62884e70dc2 0x197c28a8a43152a 0x2364e5833f0d06 0x136c26e870f16d9))))))) (q (q (q (q (q (q (w 0x256c4048cef10ae 0x33946c543eb867e 0x201c38780a313c2 0x16a461783eb107a) (w 0x3fc4e5808d0b3a 0x34c39986db0c62 0xee4428408d9206 0x137472c43eb90ae)) (q (w 0x1e7403f815f09b6 0x207c051870f19ca 0x228418188ed01fe 0x1f6c464873310da) (w 0x2152181c08d0cbe 0x20044e5833f13b6 0x23443683031076 0x23606980ff0e66))) (q (q (w 0x28c6728dff0f79 0x1a0c35a8e3f109e 0x22f4069851506ae 0x197c07f88190f9e) (w 0x197c0c64303811a 0x34c07f8515031b 0x2562069c6830606 0x1fec1ab80d31c7e)) (q (w 0x2360468303106a 0xff2069c39f1d2d 0x3a0404283a51b5a 0x1e940518e6309ba) (w 0x2343f383470fda 0x3fc28a8b8501fe 0x3692181c7f70f46 0xc0c28cc35711fe)))) (q (q (q (w 0x1a44324303811a 0x16fc0e989651b7e 0x277c2ed831b1622 0x141c0a846318592) (w 0x102c484833d1352 0x1f0400982cf0146 0x163410b860d077e 0x18a44ab895f0516)) (q (w 0x129c22a806f1446 0xa940e985eb0b7e 0x9bc03f83a88027 0x26f4009880b1a8e) (w 0x18c42f581d3054a 0xd1c04685bf0d52 0x632009c0ff0606 0x3fc28a818d8d06))) (q (q (w 0x2e72009c0130432 0x15bc2f485e309fe 0xc3c3c8854f033e 0x20dc087867d0416) (w 0x39dc2de84a7100e 0x197c5d142178592 0x163627389a889ff 0xc0c07f8b4f0d62)) (q (w 0x197c5d1834b068e 0xdec2c68ccc8c63 0x197c18180ff0c62 0x85e10b88268c63) (w 0x206c0518ce50f51 0x223c1cf8dd88db7 0x172435884e70932 0x161224cc5db0b8e))))) (q (q (q (q (w 0xdec1bf88a50b4a 0xc3c0f284990ec6 0xb24087867d153a 0x126632f8ba30aaa) (w 0x202c051820b1059 0x129c34186db0932 0x277c3188217068e 0x2aa426484cf09ae)) (q (w 0x39dc2de86830026 0xd1c18180ff011a 0x23447f8cee842f 0x2a5210bc21715a6) (w 0x197c55484c90b1a 0x1acc75089de8933 0x3fc28a86b50f76 0x1a0c32f808d0aaa))) (q (q (w 0x13fc55484d7099e 0x85c24c44ff8d06 0x3a0210bc0ff0606 0x2c3c6fa8b9d18de) (w 0x13241a388270592 0x14544038aa9031a 0xe020c6c01301fe 0x15b419c81df028e)) (q (w 0x2bc32782490ade 0x39d454980a30f9a 0x204c5a786b109ce 0xc0c04688890f8a) (w 0x197c5d1834b068e 0x2eec60044998bb6 0xd9c7228d2d036a 0x374c1a4834b068e)))) (q (q (q (w 0x2e3c4b18cec8b1b 0x39cc15b858d0526 0x14543b185cb0c8a 0x2e8c046855501fe) (w 0x12046ed845f1ba6 0x3a422c6c5af0cbe 0xdec1bc83cd13a6 0x3fc28a85af0b1a)) (q (w 0x376c5d183490696 0x99a2c6c65f0902 0x2a8c0d680b107be 0xd241a583671c8a) (w 0x2e3c4b182e087bf 0x20cc1ef82930436 0x16c445c85831cea 0x374c28a84990b36))) (q (q (w 0x1f142408ddb0bb6 0x139c07f83031026 0xd1c1a58b4f0d62 0x1d8c2e58645056e) (w 0x2342aa858d1112 0x218432f845f1746 0x1b6a10dc3470b1a 0x2ba1efc81b1882)) (q (w 0x14d41de845b0f92 0x1142518e75163e 0xb24087867d061e 0x17c4419852c8933) (w 0x176c27385070d62 0x2f2c1d288168a5b 0x11ac6ec870f041a 0x2bc424c83bd0ca2)))))) (q (q (q (q (q (w 0x176c29681fb163e 0x19f418780450946 0xcd2106c2c9021e 0x16c42c58ce91472) (w 0x43c33e830f041a 0x1a0c16483df0946 0x82c6f1420d8cbe 0x83440588690146)) (q (w 0x133c26b89df0436 0x23407f8aa90992 0x85c34180130606 0x33ba009c347031a) (w 0x2aa400984c914a2 0x4e0c684ff0606 0x1c920c6ccbb0add 0x9bc4de820d884e))) (q (q (w 0x16fc2f581d3054a 0xb245f242179156 0x86419683471082 0x2ee210dc357023e) (w 0x2eb43c184d7149a 0x14545f38baf0dee 0x197c3418ba30206 0x1fc57e83c8874b)) (q (w 0x28c67287d107bf 0x23fc081833f1012 0x3a4c27c44998cbe 0x1dfc225808b0306) (w 0x1acc4ec87790ee2 0x197c3418ba3152a 0x3a4432388ca8897 0xd2c1a4821b1082)))) (q (q (q (w 0x13dc1e9844b068e 0x40c28a838f00aa 0x21143d787b11746 0x21546288219133a) (w 0x197c3418499067e 0x36442f983a48437 0x197c34186b3152a 0x1fc695826e8897)) (q (w 0x1ec40818ce50fa2 0x37d227fc65f0146 0x162e263852d8cb2 0x17b434f8b6d0992) (w 0x139c27f85db0bca 0x13fe341865f152a 0x20cc3e881110609 0x17b450983a1053a))) (q (q (w 0x37d45b684dd1d02 0xd1c42082c9161e 0xcb432f810309fe 0x1ec41ab811f0432) (w 0x1f3442041118146 0x215c14782ab1406 0x1a4c128870f108e 0x33ac26d84dd16da)) (q (w 0x4440d681e300fe 0x1ec4051821b1092 0x40c19f88551012 0x44624c865f0432) (w 0xcc0f1cce50fa1 0x2db426e8e811a8e 0x21041648b0f1bea 0x28c32f86b3068e))))) (q (q (q (q (w 0x78e53981e28437 0x2102182c0a3054a 0x131c2738c8113fa 0x1a7c5b684c90a5a) (w 0xc142ed85e50bda 0x22ac19f88090d06 0x446088865f0206 0x1c03f81db0e2d)) (q (w 0x17cc56c8d22860b 0x89c661849f0526 0xa340f2820f05fe 0xcac03d8c5d015e) (w 0xba44a6826b035a 0xb0c1ab86470662 0x17c454a84e70432 0x51432f86830d66))) (q (q (w 0x13fe549888a851b 0x9ac03d87cd189d 0xff4204828d09fe 0x8641ab8833070a) (w 0x51418283770706 0x159a146c0a3028e 0x27646268a3f1876 0xa4c116440989ee)) (q (w 0x31743d48ad9009e 0xf8c2ee85610942 0x11dc3c78b3108aa 0x1042048389071e) (w 0x2e8c081811f051a 0x39406f86b3152a 0x31442d583770706 0x4440a283050f3a)))) (q (q (q (w 0x1a0c24c81470146 0x51c182874f0cbe 0x5640518111028a 0x163612d82e88a5b) (w 0x52434a815d0676 0x14b608882c30a5a 0xeaa146c1490519 0x10346eb8e810b6e)) (q (w 0x3144387828d0c63 0xc143ce87a10b56 0x40c0a48145028e 0x1a0c35985f10146) (w 0x16dc3c7428d8cbe 0x191c0d6858f16f2 0x1ad61c1833b04ce 0x16640bd82ff0655))) (q (q (w 0xb8e161864705c6 0xcac1088a6f0b31 0x222c12d82e30f9a 0x28c1c383830492) (w 0x24bc419425b80f6 0xe1c0ad825b0d6a 0x100c10c80a30586 0x1e743d0870f0c62)) (q (w 0x96e6a984030146 0x330c1c180450b31 0x1954325846f070a 0xa34201825b098e) (w 0x17c42968b930896 0x47c54a86b309ce 0x126432f810306ae 0x96e34180a30222)))))))) (q (q (q (q (q (q (q (w 0x2934646869d17dd 0x46a146c5ab176e 0x11541f1830f0942 0x3194113878f03ca) (w 0x1ec0d6864700e2 0x13fc1358267066a 0x86408f83811066 0x5640a38383028a)) (q (w 0x6b44ba42e38146 0x19ec1c48bcf0f42 0x114206830f1d02 0x16ac58782e30086) (w 0x51c182879d105a 0xd646fa8159028a 0xd5c08f825b068e 0xb0c24c865f0206))) (q (q (w 0x96e10c80a30222 0xba2171c2c31935 0xbfe16182e30462 0x2464128840d1115) (w 0x1e446a382a504ce 0x5140a383050462 0x44412d82ff0292 0x7ac3d0425b8146)) (q (w 0xf940d885b7044e 0x13c3c78b4908aa 0x25e45ca804900aa 0xd241ac835b145a) (w 0x44416181030696 0x384c1c184c91c22 0x197c24c879d0b56 0x5545cb83e285ff)))) (q (q (q (w 0x2f7c147862b0a5e 0x31743c783a508aa 0x17c42048561071e 0x177417f8a950d66) (w 0x1e742d58e1318a2 0x47c1d6874f0706 0x325c26e80a30932 0x8647088c1d0206)) (q (w 0x1a0c5d184c91662 0x1fc0aa42ff8cbe 0x116c51942ff85fe 0x9ac137888b035a) (w 0x28b4587840d1066 0x325c26e84db06b2 0x2c72201c65f0206 0x1ea41f184970092))) (q (q (w 0xd7c3158ad90a5e 0x11545ef828f0526 0xe3c62e878f074a 0x139c2f884090ac2) (w 0x17742018a950d66 0x1e742d58e1318a2 0xc141d6874f0706 0x2e8c17f8153028a)) (q (w 0xb0c24c86831662 0x325c26e80a30222 0x13247088c1d0206 0x8c453d42ff8cbe) (w 0xbfc32f8103192e 0x29ea12dc11104b6 0x2cc4264815f04c6 0x96e12d85db0222))))) (q (q (q (q (w 0x372a131c9850f3d 0x37fc08842ff8d26 0x205c34a8b608807 0x102608882c305fe) (w 0x112e161858d0671 0xd6c094828d0ba1 0x384c1a3834b0692 0x442146cbe70b56)) (q (w 0x34642b144c78896 0x14b627b8c4d0ace 0x19145c781970dbd 0x8b41138475009e) (w 0x384c2968359051a 0x197c3418c510b56 0x202c4a58ace851b 0x14bc23681fb1042))) (q (q (w 0x14c43158e4b0b6e 0xe945ef828f0526 0x1acc27385f118ba 0x15842ab828d152a) (w 0x204c264869f0bba 0x14b41c4838f085a 0x100c13180cb098e 0xb0c0818409089e)) (q (w 0x1e9c40788150222 0x16ac709868318a2 0xe9632f8499103e 0x392c27384a103f5) (w 0xd6414985dd152a 0x794410822713ae 0x2534195830f0f92 0x197c1ab83350c8e)))) (q (q (q (w 0x16ac10c87a70586 0x92413381ad04e2 0x20cc457807d015e 0x1ac24b430f801e) (w 0x392c29785b70192 0x17c462e8acb0c52 0xa3454a86b309ce 0x132434f85dd0aae)) (q (w 0x2bc40b80b1085a 0x9ac0d6824904a2 0x204c22a830f04de 0x14b44198389071e) (w 0x32c06c814b029e 0xe942018263001e 0x40c08f85ab1c26 0x1e9c40788150222))) (q (q (w 0x1a0c24c881f18a2 0x442035c65f04b6 0x205a146c8071372 0x1e404180af029a) (w 0x1ac1464083800e 0x974174406b84b6 0x1a5408882c30676 0x9762f285ed102e)) (q (w 0x4440a7840304c5 0x17942f6881704ba 0xba2035c25b00d6 0xc4c5624111838a) (w 0x96e03680c8838b 0x2e9c1cd86b90339 0x305c6b185cb0b9a 0x88410f8a8f18ee)))))) (q (q (q (q (q (w 0x24045c783cb144e 0x2f5c1a4834b0d06 0x277c1b3812f016a 0x9760358aa909ae) (w 0x974131c6831745 0x3134747428d8cbe 0xd2c1a3865f0b56 0xc3c47f8cac861f)) (q (w 0x159a19dc2d30246 0x38ec27c43a5989a 0x172c2e486b10b06 0x87c11183a50bc2) (w 0x1e2419d812d0442 0x240437b86f10f06 0x2f5c1a4834b0a2a 0x133c34180e501be))) (q (q (w 0x2aa4239847709ae 0x40c1b3828d13be 0x356a146c06b0cbe 0xb0c61588071bea) (w 0x1a0c5d1828c8677 0x197c081806b0676 0x16bc001839a851b 0x49407986f5057e)) (q (w 0x3034547834b068e 0x841cd42bf8692 0x2a3c15f8a110256 0xafe1a48b93181a) (w 0x191415f88ff1075 0x1ac45dc845f12ce 0x358c2e585c90f06 0x2e4c60b86f70136)))) (q (q (q (w 0xd241a582d30a2a 0x133c4ef86830676 0xa340358aa909ae 0x89219dc65f0206) (w 0x1b7c32281970326 0xc3c2f083f50b96 0x2c3c50d41938cbe 0x65e40388271bea)) (q (w 0x303439e87530325 0x1f6a0c9c35d0692 0xf411588ff0b56 0x49c23981970326) (w 0xb4c19d80df01ca 0x13244ef868306ba 0x1ac55484d7099e 0x2e8c1618347051a))) (q (q (w 0x377a0c9c65f0d06 0x112c124880b0f6a 0xbac13782670626 0xc4c4054225839e) (w 0xa9411282eb1232 0x26e40c94225839e 0x202405181e28327 0xd9c12e828f01ce)) (q (w 0x176c0c982630206 0x78e035865f13be 0x27fa146c0e719dd 0x86c404430f9996) (w 0x117c4b38645061e 0x17243c186b11772 0x305c60686f70b96 0x60c1468bb71726))))) (q (q (q (q (w 0x98c081851503c6 0x1a0c0c983490696 0x2aa426b84cf0992 0x78e035865f13be) (w 0x197c131828d04b9 0x64c0358aa90992 0xc3c15f88248437 0x2ee422f89670c8a)) (q (w 0x172c2e487830d62 0x303437b809b1ac6 0x14545db8b93182e 0x277c34182630206) (w 0x2aa426b84cf0cbe 0x60c1a5834900d6 0x13240f1821b051a 0x64e0c9806b1552))) (q (q (w 0xdc53984ff04cd 0x86414789010462 0x1d3c2d5852c83c7 0x1fc60a879106ee) (w 0x51c0f1821311fe 0x11dc0af8159028a 0x305c5a080df01ca 0x135c2ed82790b92)) (q (w 0x277c35984c9099e 0xa3c13186831552 0xd8c0be83610172 0x78e035865f0326) (w 0x9e42e4828d182d 0x1acc26484cf09ae 0x98c3418aa913be 0xd8c0be83610172)))) (q (q (q (w 0x78c035865f0326 0x1f341188c6280d7 0x20fc3d686911cce 0xa4c1b34193900e) (w 0x47c05889b90326 0x1c8a0c9c06b06ae 0x27e417689010432 0xd5c08f836717ae)) (q (w 0x64e0c982c300d6 0xb0c48b8e4910d9 0x86e36589a683c7 0xc4c67d425d8d22) (w 0x73c0f182eb1ac6 0x374410c82950e5e 0x135c1ca8ab4851b 0x78e0f1828d057f))) (q (q (w 0x239a0cbc2c3032d 0x23844778c29191e 0xe94146c2c3122e 0x11dc0cb82210446) (w 0x87c12c41978992 0x91414682950ac2 0x28fc19a87350dbe 0x1a9c340868507f2)) (q (w 0x2ad435189c9183a 0x78c6e882c3032e 0x2ad41ca828c832f 0x4b468f819709ae) (w 0x37c035836717f6 0xd140b6817101ca 0x22e0c980910116 0x307434284190dc5))))))) (q (q (q (q (q (q (w 0x374435186a7156a 0x27240ce890a832f 0x385c1b3419d9ba2 0x87e123825883c7) (w 0x22e0458be90325 0x64e34384cf096d 0x37446b182bf129d 0x22c13b83668447)) (q (w 0x18cc0cc82fa8117 0x9166168dc48333 0x23ac41182511bea 0x23ac122882284b3) (w 0x91634886930d2a 0xafe44c87d3129d 0xc3e5c4821b1035 0x333a19dc1e105d1))) (q (q (w 0x30b408c43f58b5e 0x1f5c111828c8233 0xcd41288119113a 0x91419b81451bea) (w 0x60c0be830f0586 0xa360358187048a 0x12043798ddb1b8d 0xd0c3328dd1051a)) (q (w 0x60c0be806b05da 0x2f6a146c08b030e 0x37d464f874f00f6 0x1f5c65082510f9a) (w 0xcd401b87a70f66 0x46443544038586 0x86c5e68d228813 0x102459187cd00f6)))) (q (q (q (w 0xcdc0a2833504a2 0x112e12282c31bea 0x2bdc59080c31231 0x6424cc15f03b6) (w 0x2c8c3e6807b0896 0x51465082510812 0xcd419b8df5193e 0xc3c204c2c3048a)) (q (w 0xc3e0c3806b048a 0x112e4358da71059 0x278472c85ab1791 0x2f2441c44b789ba) (w 0x2ad425b88e716a6 0x245c0af84c90d4e 0x1f34586807b0626 0x3284128844b1646))) (q (q (w 0x91419a8df5193e 0x180457944b78586 0x2c346fb831319d2 0x2e244058677098f) (w 0xc3c240811b096e 0xa3420189f904fa 0xd740c1817d023e 0x61c1228335066e)) (q (w 0x964161806b0116 0x22c0c38245066a 0xcaa045c2c300d6 0x76c59082eb00be) (w 0x4643ec8019015e 0xd5c65082510492 0x37d408f82ed066a 0xb0c19b8145193e))))) (q (q (q (q (w 0x66434386448233 0x1e0c36f8c8b09f6 0x66637b86e514aa 0x2c40578c2d0819) (w 0x4a41bd80e50332 0x2fec06b8ddb0916 0x5146fa814300d6 0x3e422f8481066e)) (q (w 0x46412482510ce2 0xcd41ad8343068a 0x126208cc2c30116 0x1f6400c80af00fe) (w 0xcd465082490232 0xcdc0a28c9f1bea 0xe8440b41198586 0x2bc01a8813029a))) (q (q (w 0x4b4058804900a2 0x20c5fd80d70332 0x1e7c003801b03b6 0xd0c0a1835b00d6) (w 0x32843d3880f068a 0x206c07c845f0f16 0xcd412882490436 0xb0c19b82ed103a)) (q (w 0x4b206bc08b0232 0x13ec27b81990042 0x2c437b878317f6 0x3c065814b015e) (w 0x1e2c22f80f901ae 0x2074124821b1036 0xd1408c880f0f4e 0xd6c03582ed0686)))) (q (q (q (w 0xb0c0458335066e 0x6c421d848a8043 0x2e54113838f0246 0x384472c85ab0796) (w 0x278460e8a3d149a 0x57c2bc84c909ba 0xc4c0f28ce9122e 0x198c08d8b0d1bee)) (q (w 0x100c204848108be 0x2c8c33b87cd00f6 0x47c65082510896 0x37d419a833700d6) (w 0x22d206bcc9f0586 0x12402a80350742 0xc4c41c8b53172a 0x1ec48b81db05d6))) (q (q (w 0x2bc33b801919be 0x21ac65082510492 0x327c0a280d70fb2 0xb0c19a83371bea) (w 0x86c08d84c681af 0x35c405881d0cee 0xd6c1ac811f0042 0xb0c0458335066e)) (q (w 0xb0c035833504b2 0xba2010c06b048a 0xbb406bc94d1d3e 0x4661618357023e) (w 0x57a08dc5ed0609 0x1f341fe807b09be 0x37d428a882d1646 0x5361618ca1193e)))))) (q (q (q (q (q (w 0x37d40a6811b0019 0xcd41288337028a 0x8408c806b0586 0x184430d826e8233) (w 0x347c27386c90d86 0xd6c3cf81db0106 0x9241288ca1066e 0xeaa0a6c2c3066a)) (q (w 0x1844224842d0782 0x139c22086c90d86 0x3143bb8d1f0a4e 0x2bc207807d0162) (w 0x52c0a788af122e 0xd6c0a68009001e 0x13843d3833709a6 0x46412480210a2a))) (q (q (w 0xd0c161808b066a 0x124556414d868a 0x122c096852718da 0x117c07c8a3d0712) (w 0x19cc40d84ab077e 0x47c0a6865d0cea 0x134c28a808b06b6 0x9ba0a6c1190042)) (q (w 0x692041c1db0106 0x20c3cf80d9044a 0x1b0c30086110c36 0x19dc68f84e713ee) (w 0x944124814d1016 0x841ad81191942 0xb0c0458335066e 0x1e5c08d8dc48043)))) (q (q (q (w 0x9446fa8c9f028a 0xcd401088231942 0x86161806b066e 0x21456d89330f2d) (w 0x1a544118dc50146 0x1ac01086910d26 0x198c66640218586 0x22c12e88c08117)) (q (w 0x1ac4688433086a 0x5360c38bc68233 0x860108119118a 0x343208cc8bf04b5) (w 0x1a8c55a80bd0d0a 0x134c2938bf71ba2 0x142451a4199830e 0x89636586c30d82))) (q (q (w 0x10cc122cccd1181 0x113c26e853884b3 0x2114111885484b7 0xafa146c84b0f5e) (w 0x370c43542bf9182 0x342c5b6430f9082 0x96c32585ff032e 0x202436186c50f06)) (q (w 0x3e45fd84e709f6 0x1a4436589a710a2 0xd1458c8dd11096 0x65e28a802100d6) (w 0x1b2c7408d75170d 0x242c43685c7168a 0x9c1c485610bb6 0x27fc4e786a1035a))))) (q (q (q (q (w 0x132426784d71016 0x2a6431e82b70572 0x21743d980e705ba 0x840cb884110c6) (w 0x21140cc8852832f 0xd1458c884b0f5e 0x840cb830f0686 0x17fc6fa800c832f)) (q (w 0x1b0c362825b0c9a 0x214407c8bfb09ce 0x1f4434886cb134e 0x202442080a31cce) (w 0x6660cb833f0042 0x9bc45581ad1289 0x180430d885714e6 0x1fc36186c90c22))) (q (q (w 0xe2461b88488743 0x3e451e8d17025a 0x214425583bf10ae 0xe8408f86750ce6) (w 0x347c29384e70882 0x1f440cc885309a6 0x210434880a31cce 0xd641ad833f1012)) (q (w 0x242a0cbc021032e 0xb246d841999ba2 0x65c01083a19012 0x10260b28be88807) (w 0x962225c4811bb5 0xfd40df4499886a 0xd541cd827d04ee 0x1b543a3871f0ea2)))) (q (q (q (w 0x9c2b0876b000a 0x2e4c4cb89cf0d42 0xae426b89ff0812 0xb7454c863d056e) (w 0x65c176806b023e 0x16201833f01ce 0x114c2f68dc11231 0x2db415587d107eb)) (q (w 0x1f340518149028e 0x2b0c19b8809161e 0x843d881970592 0x6b42ed82368807) (w 0x18f440e89ff0d42 0x1f6419f80e705ba 0x65c20184b79b86 0x3712002c691000a))) (q (q (w 0x242c2e38e811bea 0x27fc4e780270712 0xacc15b82b91046 0x2c1426484cf09ae) (w 0x22a446887e31532 0x23ac073835714fe 0x65e42c806b1b86 0x1603580050042)) (q (w 0x2f2a010c0151c6d 0x118423d440395b6 0x862068020898f 0xd8c0c3821b0031) (w 0x146508adb0f52 0x2e2227cc2c3193e 0x1440d83630436 0x1448e421b89f2))))))))) (q (q (q (q (q (q (q (q (w 0x86e348821a89f3 0x2d3227fc00506c5 0xbd421984fb04ea 0x376c07c8d1b0de6) (w 0x12b429b44fb8902 0x3734435452f97f2 0x5f40c1818709f6 0x198c1b183611ba2)) (q (w 0x86e10d800500d6 0x2b0c64f824d0805 0x2c8c16086770d22 0x207a201c2c100d6) (w 0xa441118531922e 0x5f40c18e49100e 0x1e9c40a836306c2 0xb040028403101e))) (q (q (w 0x163664f8bca8807 0x240210dc4030435 0xd8c1b0817d0306 0x132429c4403800a) (w 0x139c0908441149a 0xec444f848b07a2 0xb8a2e6c45f0cda 0x21a2171c147192e)) (q (w 0x21ba30dc8511632 0x3852318c8571c46 0x346c29b88410992 0x117c1d8808b09ce) (w 0x212471188608d6b 0x244c30d86310d6a 0x18c6002811f095a 0x1ad64048b191015)))) (q (q (q (w 0x21044308d3710d9 0x37440be818309f6 0x2a94576836306c2 0x9741dd861b0c62) (w 0x1454002806b0d96 0x214c58c830e8c37 0x13ec12e8850861f 0x145403586651632)) (q (w 0x60c0be8dd106c2 0x2e1a12ec00506c6 0x2fe474086170a02 0x2abc4e784c90712) (w 0xa3c12e884101ce 0x1422a86cb06c2 0x13e4187425d8d6a 0xc3c12e861a861f))) (q (q (w 0x3bc586425d8436 0x160c2f889f6861f 0x2844688854903d6 0x295410c832d061e) (w 0x212c1ab811f0806 0x168c33088450f5e 0x141b1818302fa 0x1a8c74e86a083d7)) (q (w 0x374431c85410a8e 0x214428281ea861f 0x355c20180550b9a 0x168c1b18361061e) (w 0x211442488570cc2 0x1b2c002884b0f5e 0x1b94743890083d7 0x35042ff80208807))))) (q (q (q (q (w 0x127c32c865108d6 0x113c2018271022e 0x2abc264891b0a72 0x141436583bd0cee) (w 0x141b1818306c2 0x13ee3488a80822f 0x13ea2e6c6cb006e 0x246c2e681170f96)) (q (w 0x14143658aaf0992 0x13ee1bc89d0822f 0x13ec1b1817d022d 0xe4467b4117800a) (w 0x27440be81831aae 0x168c32082b706c6 0x22644598b0506c2 0x45c47187d31182))) (q (q (w 0x8208bc3d7000a 0x2c141598691190e 0x14dc29e8501089e 0x1b2c33b8aaf0992) (w 0x47c08b8481095a 0x139c44f411783d6 0x11542828d3083d7 0x18406444fb8d96)) (q (w 0x1f3464f87d100f6 0x1ec440486810146 0x16f46ab828c80c3 0x1a842ed862f0b36) (w 0x60c147830f00c2 0x19841b1836102fa 0x14425884510ae 0x8940d6899880c3)))) (q (q (q (w 0x18f434889ff0d42 0x19dc40d87d5160a 0x60e0028361051e 0x1a840138561196d) (w 0xadc15c89ff139e 0x2abc26b8b050c7a 0xf5c1e081830896 0x22620c1c4fb01ce)) (q (w 0x13ec0c1837912ce 0x1154365806101ce 0x1a345b64061822e 0x14144e38dfb04b6) (w 0x2fea08bc6010d96 0x14dc090818389ce 0xe3c51e84c912ce 0xeec4288aa510aa))) (q (q (w 0x1b2c08f8117095a 0x45e00283631092 0x45c22a890713d1 0x45e36580051012) (w 0x207c3ee8691046d 0x6b42b085db148e 0x18f44ff89cf0d42 0x18408b80e7160a)) (q (w 0x12da030c25d0436 0x18427c88530d22 0xf92030c21b04ba 0x36dc1de406d80da) (w 0x36140574117893e 0x2b6c6e787968437 0x208c16181cf0146 0x65c030806b044b)))))) (q (q (q (q (q (w 0x37220cbc06100d6 0xcac16180a315b6 0x1ac4118357023e 0x23ba11bc19700c2) (w 0x5f41488223122e 0x1f8c1b183611856 0x65c41f88a911a2 0xb04030806b000a)) (q (w 0xa447444223846e 0x88c42c836109fe 0x1f8c0028197107e 0x1ac03088a911a2) (w 0x17c0e8803480c3 0x140426d858a80bf 0x88e66d8564832f 0xa8c539842500bd))) (q (q (w 0x2db40a2807f015e 0xcdc3e8824904a2 0x1ec464f83351bea 0x2c8c2c642378146) (w 0x47c4dc82e50656 0x2b6c051806b06ae 0x19dc06b425b8586 0xd5c08f82c304b6)) (q (w 0x17542288b6c84b7 0xa8c48c8ac116a2 0x5ea12ec1d100fe 0x5141598665121a) (w 0x2bc11b88410a12 0x744510825d0f9a 0x1ec473387d100fe 0x9446c0425d8146)))) (q (q (q (w 0x30441598197066a 0xe8442086651762 0x1f4400d825d1156 0x212c00281971cce) (w 0x96c03080a3108a 0x36641ee84ae832f 0xa3c273851b093e 0x348442881e501de)) (q (w 0x296417b82f91c42 0xb2419388410cca 0x1f44159864d0cb2 0xd5c08f8c9f046e) (w 0x65c42980a3000a 0x1543b4423784b6 0x1dc452a84110892 0xa4465e8c3d08f2))) (q (q (w 0x38845d883cb0a4e 0x1ebc08f88410cca 0x61c26988451096 0xfd45b6425d800a) (w 0x327c6fa88330fa2 0x2b0c3e18b0f109a 0xcb412e82c9130e 0x65c42982371156)) (q (w 0x47c12d87b10146 0x10320cbc06106ae 0x124a11bc4dd09b6 0x2ec4608425b92fa) (w 0xcfc0cb425d800a 0x31842e8419780c2 0x13b42ee8778851b 0xe5436f86f117de))))) (q (q (q (q (w 0x11e43b987710ede 0x88402a860918ce 0xa442698e111a42 0x132c23b83a48443) (w 0x298c1c542a389a2 0xe2e5d883650522 0x5f41af8d2705f9 0x97415e82bb0716)) (q (w 0x2ec440f85ab1c26 0x47c195880718ea 0x203c030800506ae 0x26e44058665102a) (w 0x269c12d425d9012 0x47c65086770d96 0x3643cf425b9c92 0x180430881a50106))) (q (q (w 0xa3c27389f70d86 0x2e2440e83651a42 0x2d846508e4904b6 0x97433b8987161e) (w 0x65c3c080051012 0x20e348806106ae 0x3664a68e9f14f5 0xb0c1718adb0f2d)) (q (w 0xd5c06c41978146 0x1dc463340d9823e 0x2fbc63d863b1a22 0x22a43f18d670d3e) (w 0x16ac269806b0106 0x884146812c84b7 0x17742ef8bad19fa 0x3844690829104b6)))) (q (q (q (w 0x16ac7098cb51762 0x23fc4778e49107e 0x65c475818709a6 0x1f8c00280d905da) (w 0x1ac04188a911a2 0x16041806b1046 0x216206cc1bb1a99 0x1841ab800514fe)) (q (w 0x341a002c06b0106 0x8ea030ca3f0d0e 0x824514406b838e 0x65e2f2800c8107) (w 0x88632c86551541 0x96e1bd837d0915 0x17ea12ec3451809 0x26c2146c4371bfa))) (q (q (w 0x168c2c242e382ca 0xc1a17ec6630762 0x90a0cfc19f0346 0x7341c241a38b7e) (w 0x81c305437d83c2 0x19cc3008598840f 0x3a415189ee8717 0xe3c2d48a2f01c2)) (q (w 0xe8606786448547 0x38aa142c5bf0509 0x3f45be43a58402 0x10ea1e5c489090e) (w 0x117c5fd848701f6 0x3ec1da848a87bb 0x13d451f890b0eb6 0x521eec45f07ba))))))) (q (q (q (q (q (q (w 0x25221fac5ef0bce 0x112e2dc843b8ce6 0x9ae128887b04d5 0x34b2228cdf5115d) (w 0x19dc183449382ca 0x13461a38c92896f 0x1232181c3030ff5 0x2a0c1b044ed89de)) (q (w 0x1a0c32f8a950d66 0x13e63428c5489eb 0x1bca27fc73b0681 0x5dc19b451b89de) (w 0x22122c5c21b0d86 0x16362f886010b42 0x333a2e6c6ab0c89 0x344c3ac45d58b4e))) (q (q (w 0x5c45be83b5009e 0x29640f481f103da 0x117c24586f305f6 0x514141460981f2) (w 0x576042815d0662 0x2ac2198c6011b3d 0x2142305c3b501f6 0x1ec2308c3d70cc6)) (q (w 0x186e3dc8617867e 0xbec17b816d0201 0x312c6d48e3c8203 0xe4c318c46708ca) (w 0x1341e843938c8a 0x253c52a84430ed6 0x42424d46559c36 0x37ac380410988da)))) (q (q (q (w 0x109c1d646ab8b72 0x152c50e43ad8062 0x12d625a8644884f 0x56403f81471021) (w 0x38e435ac0a302be 0x283434e8b288d73 0x191236dc0e713fe 0x374c0cc447388e6)) (q (w 0x1b8606e8db88333 0xbec14080fb0ca9 0x19042a485471c5e 0xbf454b858709e2) (w 0x198c0f883b11346 0x7c42e844f18b5e 0xe3c29645d196b2 0xbc25e465598a2))) (q (q (w 0x1bd628a88870cbe 0x13c29380bd0459 0x5fc68f4717830a 0x1c8e2698bab16ee) (w 0x3174359827707f5 0x14b42b087170e46 0x384c62884f90caa 0x384437a88830b56)) (q (w 0x197c341802f0fde 0x1edc43c8873110e 0x145435c88430432 0x2f421fdc87d09a6) (w 0x1b7c5cd8773024e 0x89c11681e71216 0x34ba0f3c7171c22 0x149c0938b9b149a))))) (q (q (q (q (w 0xd040ce46f58a3e 0x1bd422487710e76 0x79c13982750452 0x134c38b8e11012a) (w 0x1dd40bf8bd0812b 0x67639687350de2 0x79e293817f0de9 0x2e6c378812717a5)) (q (w 0x79c2248b8b0ede 0x2540ce8297045a 0x14b42ab85610e2e 0x25626985ab1c22) (w 0x1fbc04a84bd1105 0x8643db887910e6 0x1aa435c884310fa 0x16f4202409587f6))) (q (q (w 0x1960328b68833b 0x79e35c89851085 0x62c114836d0e21 0x149c0b380b91a4e) (w 0x163431484410a3e 0x9ce147887910e6 0xebc1dc8a9710fd 0x7a444285931216)) (q (w 0x9cc1138a0303ca 0x380442d86650b1a 0x2044065852d0ac2 0x1edc43c887303ce) (w 0x19408f83fb09a6 0x220c2d585150bb6 0x1ae44218877033a 0xdb43ca41e790fa)))) (q (q (q (w 0x317411485fb016a 0x11e2139c1f11406 0x9cc0d885611952 0x2042139c5a103e2) (w 0x19dc70082eb033e 0x9cc442419f862a 0x67c42d81e70b6e 0x67444185ab00ca)) (q (w 0x14543db8095023e 0x1ae4421887d09a6 0x19643b83fb0d52 0x28ba04ac19d1105) (w 0x134c1cb81b90dba 0x1920cfc5ab10fa 0x2542ee819f0bbe 0x19643b86b91086))) (q (q (w 0x25635c88ff1085 0x67e269811f0ff1 0x384c34c8e110ca9 0x220c0cf87ef1afa) (w 0x21cc03285af012a 0x134c35c87b710f2 0xe54704406590fa 0x1a1434384790d4e)) (q (w 0x21e443981130c76 0x21f426980650d72 0x19447f888280cb 0x442032c6b91086) (w 0x3646f64095858a 0x178c2f4800c8223 0x1a543498cdc833f 0x3b2139ca4b03cf)))))) (q (q (q (q (q (w 0x37c46ce42c5995e 0xdb618d82cb0402 0x1cdc401800511b5 0x4c46d43fb910a) (w 0x163666188e8880b 0x2dda1fdcbd507f5 0x1f7c36688f109f2 0x176c5984655914a)) (q (w 0x44c46d46b98992 0xb0c0f38ad48deb 0xac06441e78802 0x1a1c266869e8057) (w 0x1c8e47f88ec8e23 0x13c05e8c450d65 0x1c8c2ee8655088a 0x148420a84eb09e6))) (q (q (w 0x20f445287df0a4e 0x1b344788683063a 0x200c56f88e9125a 0x21bc4a68665063e) (w 0x13fc52a465587f6 0x1f7c32a818502fe 0x2aa41ab82d3119a 0x23a449686cd11e2)) (q (w 0x253418f880315be 0x242c0928bb48cab 0x3c415d8be30456 0xbdc27585c904f2) (w 0x7b470686b305ea 0x22943ef8655069a 0x1a0c18e883d119a 0x23a449686cd11e2)))) (q (q (q (w 0x199418f880315be 0x7b61fd886f129a 0x2082139c64f04e5 0x18a42268cdd0292) (w 0x9cc19a8337180e 0x166c2d5892111da 0xda418e883d03da 0x253449686cd03ce)) (q (w 0x145a0f3c5db0586 0x13244108a7b1536 0x2b7c47486f503ce 0x24b436688f10d06) (w 0x51408d8cdc83cf 0xcdc6fa87a104a2 0x23c43488e67066a 0xfec43786650206))) (q (q (w 0x221441080a30a2a 0x163446d82c303ce 0x2145f08e9883cf 0x24a20f6c7e100fe) (w 0x8040354273856a 0xfee0318d8c80d7 0x90a28bc0d9147d 0xb82191c06f0646)) (q (w 0x163607489cf004e 0x38d232ac0b307a1 0x7b40af46f58146 0x215c391c82100e6) (w 0x236c401800503ce 0x2bf41e486f48e4b 0x1cce348882103da 0xb6c31e8b250d45))))) (q (q (q (q (w 0xf9c2d588db0ea7 0x389c476885706ae 0x1cce41e873303ce 0x1bd42648a7914e5) (w 0xf9c0f682a502be 0x215c348882106ae 0x23c20f6c73303ce 0x1c9408f81ed080a)) (q (w 0x79c42b835707ce 0x79c42b88db0e46 0x7b6039895483cf 0x3c00c8c7112a9) (w 0x37dc3f28011000e 0x114052809d014e 0x1ed433e87d50086 0x1e9418c802e87cf))) (q (q (w 0x10c0228df707ce 0xf9e3da8b110cba 0x20443de861b0025 0x3c3d28319062a) (w 0x37dc3f28011000e 0x10165888043008a 0x44003800f0f3d 0x204400289548cbb)) (q (w 0x2740088007001e 0x1bd620280a7014a 0x1541e884411685 0x1b445fc47238762) (w 0x1f5420287230f8a 0x2c4418b87ad0b4a 0x27f4289867b03ce 0x19f402180451bee)))) (q (q (q (w 0x2941f387b50dea 0xc443d8835703da 0x29404e80a70dea 0x3c3cf87b51622) (w 0x37520f6c011000e 0x4a1f3c043008a 0x7b41f34013800a 0x3643ee41ed8f6a)) (q (w 0x101647f87dc87cf 0x1c3de84d30031 0x26fa289c011001e 0x10457d46f58b7e) (w 0x13bc36687968e47 0x44003800f0de6 0x1c9600287b903da 0x272436f873f0681))) (q (q (w 0x1efc01b87338576 0x7c43d6476983da 0x19cc17281e7063a 0x1da417d8b5d0c9a) (w 0x37c07280f90e4a 0x39c3d880050f72 0x1bcc2778797149a 0x1c00781ed0cca)) (q (w 0x1c00780190022 0x443918a310a26 0x1da62d887dc8e4b 0x25523b8c0e31945) (w 0x29c052809d0e4a 0x349c55f82288e4b 0x9409387ad07c6 0x11ec18e81ad0712)))))))) (q (q (q (q (q (w 0x384417282e908f2 0x126c3de865908ba 0x1efc3e586e70cea 0x5fc0c280a50082) (w 0x61c3dc851f0882 0x125c27385210f3e 0x7b428980470086 0x4400c87231462)) (q (w 0x3852093c007001e 0x3c24d87bd08ba 0x11c00880070086 0xf8c33a86e687c7) (w 0x125c3cf81270f62 0x11c02187250faa 0x28c4003800f014a 0x49e28980110e46))) (q (q (w 0x27427786f312a9 0x1f540f680a7014a 0x194402186470936 0x1a443cb43e3808e) (w 0x1c8c518812707c6 0x44003800f0032 0x275c0138562824f 0x144e0c28b3287c7)) (q (w 0x12ae09384810955 0x7c0c880d9037d 0x2a34506812b16de 0x1efc5818c470682) (w 0x1d0438986e5030e 0x9f437887190dee 0x5fc3e58185006e 0x28c43de84d31c22)))) (q (q (q (w 0x44003800f0032 0x7b433282f905f6 0x1f2c0da8b5a8e27 0x8f2391c1ed0f7e) (w 0x17044934725855a 0xecc3d687dd0b0a 0x1b943b08de501b2 0xdc3f2834d018a)) (q (w 0x6b40f687bf0f96 0x1b3455547738782 0xca450b822a8eeb 0x1dde0f682ed0f5a) (w 0x1f843728a0907cd 0x1dd43f28773069a 0x1efc3e580370eee 0xb4c25587d5008a))) (q (q (w 0xf9e0f6866512de 0xdc6f287250f59 0x6b402280410f7e 0x28243f047738b36) (w 0xab419447758fba 0x1e5c366837106de 0xf9c3b986e5069a 0xdc003800f05e6)) (q (w 0xb4c07882ed0f96 0x7b40088a3112de 0x1042e1872487cf 0x2bac39187ad008a) (w 0x6b43de84af07ce 0x6140f6812712de 0x640c387b902fe 0x4940908007001e))))) (q (q (w 0xf9e0088a310e26 0x10418e82ad135d 0x28243ee4723808a 0x7c45ad87e11c26) (w 0x1143df87cb0452 0x16943ba472583da 0x2f023b9c0450b56 0xecc2c2863f0a8e)) (w 0x9dc0628a550ec2 0xdc49581f10456 0x1dd60f687bf0f96 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(6,128657491853445),(9,69824693149756),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(16,9224480051020600803506),(20,77380661420835825108852808),(21,7674638258917031903365),(22,125358017388681),(23,1144037463540572278),(43,9740061028098951421956),(44,9740205143287027277828),(45,193140408490553001469529890820),(47,882798445429096581),(48,119687567288483964630089788),(50,864777446627999785),(51,69823436044571310682349701),(53,70126146975197199670255779),(54,70125372288515545213771921),(56,756688309946753156),(57,121501739647029),(58,900812294115631236),(59,531472589483319315),(65,1148544911861538985),(67,108312365498509),(69,51682885673030),(70,125352848924696),(74,12148088995),(77,14942214005766452543494),(81,1335453),(85,1582206226354241226135316910358532),(86,55617339742085306919870537),(87,95668115996806),(98,15089787958356128956422),(105,1044961021390299300),(106,100067035119783),(107,864791196161425560),(108,119989614136321549866778630),(118,160626238498441842470970558828871288004614),(127,123153825669144),(128,688330328327437770552456183826),(129,1008876143438897217),(130,792707207401046069),(132,9076770979995400216723),(136,982954919004800188500741865478),(137,67077457846357),(139,74357535124988017411506326),(140,62871558972273556500611206),(141,923337440017752197),(142,117659959255191),(147,15034155143),(153,1008907483748835424),(154,118479084213250051027828758),(159,67103352950386161659338793),(160,1031434826123780229),(166,53331616079897),(174,1130524466507653254),(176,207993875831552096154192756740),(180,4686004453566807531547),(181,4686004453566807547935),(186,60755311621173496046141574),(193,122601385664534),(198,8707908163813707972808),(199,237708063957665923211175526406),(201,51683154108442),(202,540385680723699096694475761831415703068676),(203,130306759295109),(204,17613995142108063862293942750299602948),(206,15369576629),(207,130307497607301),(209,8449437544858776797320),(210,9224480048819228442774),(211,1482789),(212,968375087236792473),(226,60755274759210546018631814),(234,55617340003333672759754888),(241,2398346963153747869713),(243,1884262),(245,1004359347591618633),(246,1105974),(250,19608202219155280939571775580621897732),(251,10846928735012546469922),(252,10847144907794660253730),(253,999917878961954963),(254,1126020865403887700),(255,70124191579785292424700040),(259,77078097838972648086167721),(261,118208037331091),(262,13423386765),(264,819750800968704162),(265,129754520223907),(266,1035927981732987047),(267,8449509604644857815080),(269,77380661420849016429740166),(271,737844303674773939675023573027),(272,116009618145443),(273,486445941139406884),(274,139650124816510),(280,99516876472360),(282,3837377660033761067016),(283,1053966022695166087),(288,53332622581777),(290,7895737939986469216326),(295,129207985635491),(297,106115087179830),(300,963835197752254543),(301,64877025058838),(302,292766964819157017),(305,8523792463),(309,8707921654816749748358),(313,90713736273973),(321,923331392703660166),(322,1153047412648313001),(323,1044962120432017571),(326,38085258972452033805811718),(333,106115154256006),(335,106114751643782),(337,250093207523070283724399869958),(339,1062955625938657425),(344,1153061707910537414),(351,529870376669163829950157144080),(354,1315876009232983848362147609654514664524128262),(369,34636696854536),(378,34088551759894),(382,463924643527991334),(383,15772041370),(385,83571407069208),(386,1062949028466237573),(390,101167352037526),(391,3800475182281756524604),(401,70125113998057619821199513),(408,140754603131111),(409,17114341552),(412,1392794),(413,125906229543045),(424,3800484190580187258921),(438,77075773301490041740353689),(441,140200686059696),(442,17181450424),(443,89070240825411),(446,8449559144797226287238),(448,887298196832829572),(449,109412279795844),(450,950348591616016516),(451,1022406185653944452),(453,1148544913740710054),(454,3837377684775725506565),(457,11145265872911853645257592385191572159207764672518),(460,207996898847158477818741964804),(461,11953940561512800755716),(462,11953940565911115702276),(464,4501537032622733172755),(466,6789226070776596381832),(467,125358017413317),(468,112163609419908),(469,125357748953220),(470,15302434957),(473,179226167279687),(474,179227241021511),(475,179227241136199),(477,14362935495),(478,15436677319),(479,15436792007),(484,125904685727877),(485,2393576901411878191349221695012880),(490,292768064330965033),(491,974901),(494,95043462222458291947203576251559880482925205348466692),(495,15369216133),(497,3984965150914137309189),(499,8264825966385831493665),(501,7416487432919978786868),(506,130307497607315),(507,1182071540368334500109677942478795286432129030),(508,14942340130748496445506),(509,70126146975193350909665413),(510,923326993851793540),(513,12961311758884995953257530230516613126),(514,12147810404),(515,986377388634980484),(516,34636696854548),(518,128657491853447),(521,53332622811168),(528,1153052362061488304),(531,1062976521021759652),(535,7121204394461896376373),(540,864784047455862836),(541,1148545463832297638),(542,8560226109437932511365),(543,118209782292633),(546,18445188629502782599727253331441336326),(548,1513254010118275088),(549,1148544913740472486),(552,112162132697235),(564,1148547113099509926),(568,75566940541931965434445970),(569,36876591371251481760382997),(583,269896318663066720822047588356),(584,1053962173263577112),(585,29017097646578666389569545),(587,999917878962077846),(588,117655663714383),(590,74355727132375418844422291),(597,123155503964247),(602,4501537032623471943730),(603,1148519072331612326),(606,1031429879932190872),(608,1148553160883396786),(611,50583642480660),(616,2576158197089522239056140493561862),(620,262472305979671137239970709570),(624,15034196124),(625,50583239622676),(626,1107986675685179542),(630,4686004472810408820758),(632,2089328375840758014932640925556742),(634,4685932398172464201788),(635,6107603012),(636,7181475932),(637,140202833797321),(638,866596112242180292797012377630),(639,216058330325044),(648,1144037465621479582),(649,436900842579345425),(651,17614319690372888063741562890643193862),(652,1031407881914130456),(653,4685909891720541560857),(662,141574247866755143292279379746247659274244),(663,9445746397716005175448),(664,99517748969572),(665,1148538863540740230),(673,8375637058860205514820),(680,140754603040999),(685,454896551404675113),(687,105558821044277),(696,9076798002144061104275),(709,77380661420849017771917446),(710,46733271146501),(713,1071984270166769830),(715,963875879145414709),(720,495452590638030889),(742,38387748704319311962431538),(744,14290783158438320202267231978667524112),(746,3800358068347996520473),(762,572010484829167638),(764,1648378493627318318),(765,1648386740300103726),(772,19607877717934596599143690807701348358),(773,807172572689274221733289058323),(774,1144045712696983726),(776,14362771575),(779,98965106729021),(780,119860458922131),(781,105565196967997),(782,118210453495961),(785,1062977070777671843),(792,144297005587189144928536317850731700862980),(795,4686004453566807679023),(810,3837283095438648680465),(814,1278087),(850,59380272431164),(853,1040432681274704041),(858,120959165243456),(859,69826371108926),(860,15906611327),(866,140754603065566),(867,7674638261116592070796),(874,14351864145614343290884),(875,14352044320389790793794),(876,4353927054535982620710),(877,3837377677626752401433),(878,31435797966661147397750805),(879,14647012050793696116740),(880,32988905807891),(881,14794766178158820032578),(882,14610172612439680614406),(883,1144037465620988061),(884,1049448671051579432),(887,3252489),(888,14351918195407746891782),(889,423386199433338905),(890,15369535657),(891,14794640053176776130566),(892,1148538865957134493),(893,4058752127205888016406),(894,10219793473103403728900),(895,3219733),(896,1040432681274720425),(898,3350805),(900,3252503),(902,3350807),(903,1925351),(904,7248552027),(905,8264825966385630027798),(906,3318049),(907,31435650392684366317953041),(909,3219749),(910,3252517),(913,905329640121639047),(914,292676235143783988302142198842014317019144),(916,3219755),(921,1866145110965981839096828026470404),(923,12282405017),(924,3187055),(925,3219773),(926,118477608307068424572575750),(930,3350845),(932,12953493673),(934,139652741963902),(935,89070240825351),(937,31435797935122205104218148),(938,8781695141208057897161),(941,3252551),(942,3285319),(943,95668116103315),(945,32947139744651717431099458),(946,33551602663466231138893870),(947,1126035161941237907),(948,128108607889508),(949,14499438098204019703812),(950,12349513891),(952,454892702778204165),(953,968384429863804969),(954,101029772906666286729583728097581827372935106141487112),(956,14499618272979467206722),(957,3285357),(958,1107986675685204131),(960,105563585749045),(962,89070240825423),(963,127558718431365),(966,112711754399901),(967,900808995714924616),(971,1144003375592931454),(973,101167217803411),(974,1026909785281298532),(975,89070912028804),(980,963859390498111574),(990,89070240825428),(992,126456052408487),(996,127005875363990),(998,1126000522693836934),(1000,810737003167514676),(1017,729666712316706840),(1020,2048751176628414411501050836221958),(1032,864780198695960640),(1035,128657491853468),(1046,819744202422255670),(1049,11879563398),(1059,8043591160838724321420),(1071,905319193217540233),(1082,148380726074083323128878091581093799051268),(1085,869292046271357062),(1093,6309498122223804792964),(1096,7416473913328426647685),(1097,128657491853396),(1099,119860459036756),(1101,986377389238960260),(1103,463922444504834121),(1105,34088551882774),(1107,1026913084486623269),(1109,810740296265998376),(1111,14631403667),(1121,468429892825489444),(1123,572010485097603104),(1127,50583239565331),(1129,4990007617582793537179848369430674),(1145,423386197889835030),(1146,572010485164548127),(1147,4058752127206357917737),(1148,8523224525002375504008),(1149,7379512873936181411912),(1150,900820541996081253),(1151,1876149),(1152,23575861470592067547824134),(1154,15089733908562725355524),(1155,97311141642300),(1157,2150158270771006118228631549427716),(1159,32989040254996),(1160,125909182521537),(1162,1008899235531980852),(1163,15369412786),(1164,1062946280089821329),(1166,436884902144081945),(1167,8449532113851935424645),(1168,126457260343401),(1169,127558718603428),(1170,127558718603445),(1173,463904850171019305),(1174,2097345),(1176,110511455936657),(1178,4685936913316762279977),(1179,1125997774787289235),(1180,35667370430758769427669033),(1181,1031423832416919705),(1182,12349513892),(1183,1004372544080232558),(1184,572010485164728352),(1185,9076870067985375895718),(1187,12349513875),(1190,1507509),(1191,2150158270771006118235229424582662),(1192,833265447134036008),(1193,1049449226176331828),(1194,95668115996756),(1196,92919000891444),(1197,110513066680473),(1198,7121204412059384750216),(1199,8449514106052442112136),(1200,8523364146487569604777),(1202,125906430795912),(1203,47834460618772),(1204,454910295165779973),(1205,819750800968704165),(1206,828755250437603461),(1207,30240126828564),(1208,574469467638996418572978274436),(1209,2576168112700570624422408457125954),(1210,56631627382820),(1211,8412580045369423429668),(1212,2023578),(1213,100617462030489),(1215,69823915515782244624121992),(1216,9408668240540568117401),(1217,1044936280767799432),(1218,1482915),(1219,16778715311),(1220,1062977070912282820),(1221,70126146975197199200444552),(1222,193137991266166129909121024006),(1223,2211045117290069552543043246432293),(1224,69826907758642),(1225,10537320595),(1226,1582208708279871308746537518120969),(1227,10201096245),(1229,572024229395619902),(1231,292766963275538441),(1232,53332018757652),(1234,140203706269911),(1237,12953510057),(1238,122056462278806),(1241,29620711947609596695445539),(1242,11602029752402043787644045980056605914803732529156),(1243,531485236149411907),(1244,1482921),(1245,8523395679382683590806),(1246,127558718357668),(1248,121509793628330),(1249,16778674339),(1250,16778674351),(1251,1148555359436939479),(1252,6174507059),(1254,69825297104947),(1257,468414498119122961),(1258,531476438915391510),(1259,59380540940324),(1260,499958389490360388),(1261,12148088985),(1262,140204243271902),(1263,8523710524),(1265,1744450650320982405170890815881220),(1266,2089153),(1267,3984951630217771196469),(1268,9445881510651823202480),(1269,129208187396292),(1272,828755251309977733),(1273,207993875130454222513822023684),(1274,70126147164348933305843845),(1275,140203706269879),(1277,941309501624598596),(1278,14698340509),(1279,382838957232390169),(1280,3800358072196287201288),(1281,3800484172986323378212),(1282,486445941139144740),(1283,64874877435911),(1284,1040457422434017446),(1285,59380138156092),(1286,414377898519330841),(1287,8560320698774203957381),(1288,328785314464317460),(1289,1062962223813787805),(1290,9445795929614049476777),(1292,382851052867067929),(1295,436899744678412305),(1296,96218610172044),(1298,2576158204948905274243567503949862),(1299,328785314934104084),(1304,89070643503128),(1307,7969961829224420925593),(1309,486445391383535689),(1310,50583374045252),(1311,14610298737421724516418),(1312,17047142519),(1314,16845807780),(1315,129757876101284),(1316,255045572327589054522597621764),(1317,125909249663177),(1318,50583374045204),(1319,454914145604223053),(1321,531485236082286662),(1322,14462598659850004201478),(1323,463926292795432998),(1325,752158315597078536),(1326,292185285069271356831969910819),(1327,414377898519330836),(1328,454893802491289620),(1329,1582191373794443236556237485244420),(1330,67626139820052),(1331,46733808017427),(1332,53332018872340),(1333,633895425966095133300089233584),(1334,999919527893639302),(1336,382835107532316680),(1337,1062946280425365637),(1338,3837359656632313847816),(1339,30240126844950),(1341,1482916),(1342,15053020595190753755202),(1343,1144019866924589109),(1346,797228950245154852),(1347,1148544913740734662),(1348,247711724743057416),(1349,680108420758126662),(1352,292183169190877664491053064261),(1353,14765236369),(1354,69826907979838),(1355,531478088451285062),(1359,129753714761861),(1362,140203236565190),(1363,92919202783284),(1364,8523579452),(1368,531472590490353686),(1369,67626139820100),(1370,50583239688252),(1371,4353679326865300561939),(1372,129208187396260),(1373,17114218650),(1374,32989040255012),(1375,109962438172777),(1376,7674638261116055158917),(1377,17114259626),(1379,14647012061241271173124),(1380,8560284664479895593158),(1381,1153052361323290800),(1382,828762947018973320),(1383,463904850170945558),(1384,905320292393558156),(1387,123708548112408),(1388,2576128491667288936085706539925510),(1389,12148162693),(1390,14832853170),(1391,1843393),(1392,120408536825988),(1393,140203504943297),(1394,140754603131115),(1395,140753461944465),(1396,4161200135),(1397,34088551882790),(1399,436899745752399889),(1402,463904850171043881),(1404,29017208250474767954673670),(1406,10671595660),(1407,35666521781434042695475239),(1408,1925298),(1410,382838957232504857),(1411,118759605084183),(1412,8523395679932774949014),(1413,1053962173263970376),(1414,140200082071702),(1415,1925303),(1417,193137990638882247014325813254),(1418,129204026114188),(1419,572022030372397118),(1420,382838957366747161),(1421,3837386668332527419400),(1423,8191327264457341984921),(1424,1008896487021674629),(1427,100616656674969),(1428,3984965149811403948052),(1429,436895896656183316),(1430,3837377668281373466665),(1431,1040432130579177622),(1432,8523710556),(1434,35737685082132),(1435,535983887169003593),(1436,486444290798067748),(1437,3837377677628564643910),(1438,12953395353),(1439,64877494984711),(1443,4787215710103102958645855959416982),(1445,140203572158695),(1449,1026943871617933408),(1450,1148547113166889158),(1451,8560320698774136848516),(1455,122602056810528),(1456,16778698906),(1457,9408879927316784357544),(1458,999917878961684551),(1459,9445881513402145833161),(1461,1053962173263904832),(1462,1053962173263806516),(1463,1724197950976484900374946167070729),(1464,3837107435809445978117),(1465,12961311734124079252163651856108781572),(1466,436871705521192977),(1467,2576128492272046993798200480104454),(1469,463926291654434857),(1470,3763460089245669244944),(1471,123616244075262640916799494),(1472,463926292661215268),(1473,729669461095850068),(1475,1053962173263822902),(1477,262470492148165809933201719312),(1478,486445391383273513),(1479,119688341966159519812812806),(1480,4990047236500343923828957760905298),(1481,1677885447),(1484,1062976521022054601),(1485,53332421550100),(1486,1053962173263708200),(1487,12349513861),(1488,35667370430758769427734575),(1490,572024230804463647),(1492,572010485097603098),(1493,172881056634402425068398018199786461724678),(1496,292768063391211537),(1502,101165270728728),(1503,900805694293991495),(1505,3837233542096906035205),(1506,490942942623146004),(1507,6510207008),(1509,75566940325728392431321220),(1515,2147688455),(1516,4353900032386247475235),(1518,3837251552646923583513),(1521,468400752277372933),(1525,292185285143130405016711774231),(1526,106115154485412),(1527,486445941138989091),(1528,3984965149811403989012),(1529,118479416146543790589607942),(1530,100067638698036),(1534,8818295833249102749794),(1535,8707854109071898083485),(1537,468400752277348360),(1540,3837377657284981891077),(1541,3726656680789190975524),(1542,119686534126683053747281926),(1543,247607957051727731906119254020),(1544,19607695129203419520865495694713159684),(1545,140750441865397),(1546,564532698138107373520033136656),(1548,1062976521022021796),(1549,100063477383175),(1550,6174711875),(1551,99517815881782),(1552,31433584114150981452881941),(1553,2393581841383643347899954636202005),(1554,6510313551),(1555,3837283095438648746009),(1557,292766963879583761),(1560,220690126978818056),(1561,752698978318211617057430175752),(1562,1819489437118480400),(1564,454914145604149308),(1567,1338772745269375909803418336673796),(1568,14765236357),(1570,257510570782376071020819980296),(1571,69825498619964),(1572,869268401066344501),(1574,250093812170447533423001124868),(1576,67076987985997),(1577,328785314866995220),(1579,486447590608248900),(1581,5922721126019523259307649279262724),(1582,499956736397221924),(1583,4501537032622934736915),(1584,53332488216599),(1586,328789163828871193),(1588,15504023733),(1589,67076719550524),(1592,572010484829167641),(1593,4501537039771236974642),(1594,15369437365),(1596,3984965149814021595204),(1598,609136625549358428175966994597),(1599,572024230268117079),(1600,572024229194113079),(1601,69825297129527),(1602,3837386668332997222408),(1604,140204578537635),(1605,14499438109751106387972),(1608,15504023721),(1612,135252279746710),(1614,973056536625236998775969464324),(1615,16778502291),(1616,2048163),(1618,8707854107422362206348),(1619,212947450041573385342862540804),(1621,160627567726412864958653021312499385942020),(1623,436884902009823263),(1624,14757629459343813525508),(1625,3726625139097782788121),(1626,436884902143983641),(1628,35667370430758769427931209),(1630,205521622862499596563317391364),(1631,4685909891718998056985),(1632,572022031244836955),(1634,2576170576490284032236265043787782),(1635,31435650401695414199042065),(1636,982954919263072627079889969158),(1638,531476438915391558),(1640,14698127507),(1641,163423802475811881415342080004),(1642,1067461420562292834),(1643,999917878962077875),(1644,118209782194323),(1647,1053965472738410592),(1648,10256632915856673923093),(1649,116004986986516),(1651,6161744005855139651654),(1653,120958359937076),(1655,14765424692),(1656,59380608049219),(1657,486445941139406916),(1658,3984965149811873849380),(1659,106179065827373837923690248959914928029700),(1660,125357748199465),(1663,436884902009708561),(1664,144295842289536806560234485352461299482630),(1665,14462634679850527547410),(1666,119687567288492211101597762),(1667,119688157624837165476757564),(1668,6510305340),(1671,973056536625205464232729034756),(1672,118780098020886115820675078),(1674,4353895519991534002198),(1675,3800421139085892444185),(1678,1582191373794627758048966672064521),(1679,53332622876704),(1681,1053962173935091798),(1682,292170473846228521325665894420),(1683,1582191373794258791636246970105860),(1684,14462814860124271362078),(1689,270245118056128547),(1690,1153052362330136745),(1692,4353895523839958990921),(1693,35667370430758767548620841),(1694,53332622319625),(1695,140754603163879),(1697,972888032779903121),(1699,112711284588701),(1700,1031430429688012966),(1701,129208120172745),(1703,91882088771732427979923472),(1704,3837377668281373466660),(1705,120960910074003),(1707,4353900032388126613551),(1708,119687235224564391571881990),(1710,572022030170857527),(1711,77380661366798129219289256),(1713,7181475900),(1714,454892702174224403),(1715,59379802611732),(1716,3984965149813551734804),(1717,106115020038291),(1720,117656267997263),(1721,7674638252319962136709),(1723,1153052362061512813),(1724,70125113957525223174865049),(1725,12953493657),(1726,454916894383218748),(1727,7084364974254185283648),(1729,6789226070776260771984),(1731,864791745782644800),(1732,14315110302044345597968),(1735,8449514110450958409861),(1736,572024229798092847),(1737,8449545644995675234437),(1738,8560118009301033877637),(1739,1044936279962296453),(1741,1107986675685253289),(1742,9408663734191557648528),(1743,140754603131118),(1744,69826908110942),(1745,864774695432921112),(1749,119688157602319167339905084),(1750,120956816351372),(1751,436900845800652817),(1753,999917328065290387),(1757,454910297112125460),(1758,1040457421293019305),(1759,1112518865903722660),(1760,936842741811388549),(1762,1144042962843959422),(1768,6107603004),(1769,46733271146515),(1773,117655663714311),(1774,463901001746030614),(1776,4685936917165052977193),(1778,119988322805682997972582406),(1780,55531847393340),(1783,9371972910221762240575),(1785,137453651771549),(1786,14698299549),(1788,486444290798067732),(1792,100617461899411),(1793,436871705521209361),(1794,12349513765),(1795,224854423347252),(1797,6789217030038277103708),(1798,572024230804963375),(1799,55617265910073566033616981),(1800,50583239335955),(1801,3837377677625947004933),(1802,414377900465627161),(1804,38387195193896963911598121),(1806,572010484829167686),(1807,140754602025055),(1810,17114341560),(1812,864791188107345973),(1814,12953501750),(1816,4353823461296977666073),(1817,125355600715860),(1820,121508920295477),(1822,468429893161033796),(1823,105558753910837),(1824,16778698922),(1825,531481937547378695),(1827,531454995149824019),(1830,11074248858),(1831,11074248851),(1832,14610109554898071912464),(1833,69822255308815611099938950),(1834,65427452108860),(1835,13540207406371123019780),(1836,1053967671761666148),(1837,125357748199527),(1838,1031425481885761669),(1839,1062975421309026437),(1840,2576168112700459921436119235354674),(1842,109964384510084),(1843,17114046611),(1845,9224277360995728564358),(1848,963840147165290563),(1852,887299847174111366),(1853,9224480048819295674536),(1854,15235195044),(1855,1031414485225668742),(1857,531476439183843350),(1858,828755250437603473),(1859,119988322859732790839287814),(1861,824251650810232968),(1862,3837386685926861209608),(1869,33551713352943919494979625)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x304453182770455 0x1f7470981b11a4e 0x1c943ba87e11412 0x2e6c39187ad0ee6) (w 0x1efc3e583c10f7a 0x12ac3ea8665008a 0x61c3dc817f030a 0x3c4003800f0032)) (q (w 0x1c4c092812103da 0xf9c3d880111462 0x2c6a1f3c127095e 0x349c611471380aa) (w 0xf942de87dc8e47 0x19140728389189a 0x1f2c01b847b08f2 0x1c9670880470082))) (q (q (w 0x1f7449586af0b41 0x7b42e185bd0f5a 0x25d40ce87dc8ee7 0xf941c482e9035a) (w 0x127c0f3864d0ee6 0x1054392845d1376 0x10c3418b3109d6 0x7b433280470082)) (q (w 0x67622084e709a6 0x1c5c60881710e45 0x6b418e859b0f5a 0xe2417482e507ca) (w 0x117423d847901ca 0x1e5c33a849f0cb2 0x38442738441033a 0x10c2698d1f0a4e)))) (q (q (q (w 0x11c02087bf0f96 0x12bc1f384ab0faa 0x1ef400287b9024e 0x6451881ed0cca) (w 0x6760088007001e 0x11c0218ce3093d 0x1c00787970cea 0x347a172c7d50022)) (q (w 0xb9607382e509ce 0x7d435782f30b05 0x26ec1f281e70b36 0x2dc22e863f0712) (w 0x149c70a847f0882 0x1043df87cb0086 0x139c07381ed008e 0x7c1728d1f09a6))) (q (q (w 0x39c538812912de 0x1ef4257819d0f62 0x1c007801907ce 0x19940088a31024e) (w 0x7e25587d503da 0xad431e834118d5 0x39436f873f000a 0xdc0f682bd0576)) (q (w 0x28c400c87bd0f7e 0x7c0088007001e 0x6745348954833b 0x29404e801f0c86) (w 0x1c0078019014e 0x214206401f8022 0x6760af81590292 0x7d6022804112b9))))) (q (q (q (q (w 0x89c11480b500b1 0xdc37786df03d2 0x8a2172c1ed0f7e 0x4e21f3c227016a) (w 0x10402187b1063e 0xb7416282da882b 0x1f2c01b82b5067e 0x3c00388110f7e)) (q (w 0xb160f686650022 0x6416281a70f61 0x69e003800f0022 0x11ec23c802519a5) (w 0xdc32182bb057a 0x1eb2255c1ed0f7e 0x334391cd2713b6 0x1ec40f687bf0f96))) (q (q (w 0x29a423187228e4b 0x7b43df87cb0e4a 0xe5c20247238f62 0x302c3ee440588fe) (w 0x276c47f87c50f5a 0x49c51e87d5094a 0x1ec43de84d3003e 0x1c0078019058a)) (q (w 0x10120d3c1a70022 0x69c6308723004a 0x1ec425582f905ee 0x7c08f8aef058a) (w 0x6440887bd09a6 0x19940088007001e 0x2d7c24f41a783da 0x1f5422e835b0cea)))) (q (q (q (w 0x28f423c8ab5058b 0x1ef426980470086 0x44003800f0032 0x25bc20287b08e47) (w 0x134c0f68027004a 0x1c00780190f7a 0x293416244058022 0x11c0218a6909c6)) (q (w 0x3c00c87bd09a6 0xed2162c011000e 0x1d6c3c985fb0b42 0x242c51f877900ee) (w 0x1f1425287d509d2 0x13e42d587f914ba 0x14843d687dd0822 0x12ac4ed88ff0a4e))) (q (q (w 0xdc30d833f06b6 0x47c09387bf0f96 0x10141a1810309a6 0x1c8c00c82c508ea) (w 0x7c332802f034e 0x1c3de881103da 0x287a03bc011001e 0x1064680894f06ba)) (q (w 0x31ac6e886a70d0a 0xd0c1a2872300ee 0xdc408802f034e 0x7b433287bf0f96) (w 0x643de84d3003e 0x1de0088007001e 0x28fc0fa8de50f59 0xb6c3428419035a)))))) (q (q (q (q (q (w 0x31ac55a8dd10d4e 0xad43df87cb006e 0x6426981ed119e 0x1ef400f8077082a) (w 0x40e008800f000e 0xf041cd85ab05c9 0x7a408084810952 0x37944b780e91216)) (q (w 0x1b5c51f870b0ea2 0x1efc3e580370dc6 0x233c15a811f024e 0x6426981ed0cca) (w 0x1ef400f8077082a 0x69e008800f000e 0x1b340d686e7168d 0x11d449687d51656))) (q (q (w 0x172c322845d08be 0x1a143ee869f0bb6 0xad4023804309f2 0x1ef426981ed0cca) (w 0x1dc20a80a50032 0x44003801f0f3e 0x10320fac389001e 0x1e5c0ac814915c6)) (q (w 0x106428f8b3109ce 0xd5c039840f0822 0x105400c87bd09a6 0x1c00780110f3e) (w 0x45a162c077003e 0xcd42b686750cb2 0x1a4c12884690faa 0x10343cb84e709d2)))) (q (q (q (w 0x2143ee8ba90326 0x57c29f85570286 0x11842ed864502b2 0x69c25886870e22) (w 0x10c1c481f5058a 0x1cc15a8047008a 0x199459e87ad06ae 0x105400c87bd03da)) (q (w 0x1c00780110f3e 0xdc208bc077003e 0x127c13085110d76 0x176419a864d0aea) (w 0x1f7434982510a9a 0x52404282a3081a 0x57c3e28e650bb6 0xb64252869f02b2))) (q (q (w 0x11fc3ea845d0c76 0x10c08b8a3d08f2 0x49c02387cb006e 0x1ef4269835700e6) (w 0x105408180a50032 0x1c00f879f00ee 0x164a00fc00f0022 0xf9203bc7e10bfa)) (q (w 0x40e023804108aa 0x40c3e28d1700ed 0x1de0f68047008a 0x345c1c787690fc1) (w 0x1ccc304410383da 0x45e0f687bf006e 0x1f1408b85c30f59 0x3941c480770206))))) (q (q (q (q (w 0x8dc7088a3d149a 0x1e7c20a8a310992 0xd5c0088007001e 0x7b4332801f05a6) (w 0x1204297801e80ef 0x4451886f309ce 0x105403b86d103da 0x2b5a03bc01f05a6)) (q (w 0x387c2c34103800a 0x79c1d8889f03e2 0x7b402386cb154a 0x7b433281030f8a) (w 0x7c09c83210f5a 0x143d280410086 0x1c00787971022 0xb0c2a141178022))) (q (q (w 0xe3c1a887e10716 0x11c02281170fba 0xc843d681030f8a 0x104021801f0272) (w 0x204400287a503da 0x1c007879700ee 0x23fc04641178022 0x2afc08b8127800a)) (q (w 0x10c08181390642 0x143d2801f0082 0x3c00380771022 0x2b7c00f40418022) (w 0x35743f240778f72 0x128c24b84e70a0a 0x1f5403b80050f4a 0x199402380430082)))) (q (q (q (w 0x2744aa801f03da 0xd8a020c0a7014a 0x133c263410382c6 0x161c3ca85fa822f) (w 0x168c55882f3032a 0x2c6456b87c50762 0x3c1b183430f7a 0x7c3df8011000e)) (q (w 0x199416d802300ee 0x1043d882b505ba 0x2be41e8414383da 0x59c07683430926) (w 0x1f1444f83b10b46 0x1f2c01b8b1915ae 0x1dc00f85150f7e 0xad416e866505b6))) (q (q (w 0x25540f680410f62 0x29c052809d0286 0x1dc1ab80410c36 0x11a40f386a90b8e) (w 0x1e92022c047008a 0x1ef424b8b190946 0x185c02287d50a0a 0x440038043001e)) (q (w 0x1043d8801f008e 0x1342003c07703da 0xdc00387e50c36 0x1043d887bf0f96) (w 0x1dc1ab81ed0cca 0x1c11b819c800f 0x2aea003c01f0cba 0x15e433f400f8586))))))) (q (q (q (q (q (q (w 0x7e2d881e68023 0xef201bc8f903cd 0x15e430640418af2 0x1162bc83be8087) (w 0x79a023c54b03cd 0x163c0f340778c02 0x2962ca81e6813b 0x79a053c59103cd)) (q (w 0x16640f341438b26 0x64e2bc87c082cf 0x79a0cac5b703cd 0x19ec0f3419d8b66) (w 0x7b62bc85c4834f 0x79a0fac5bb03cd 0x16e40f342378b6a 0xa8e33c81e684c3))) (q (q (w 0x79a162c67303cd 0x154c0f342098412 0xd4630381e685cb 0x79a1c5c60303cd) (w 0x80c0f3439b8772 0x83e10781e68407 0x79a1dcca0903cd 0x15e449043bd93d2)) (q (w 0x10165aa81e6877f 0x79a206cc1903cd 0x2e440f344119732 0x117655281e6882b) (w 0x79a234cd3f03cd 0x352c0f3447f948e 0x131e4c481e68957 0x79a158c2b103cd)))) (q (q (q (w 0x32440f344d18eaa 0x14be63481e689d3 0x79a2a1c70f03cd 0x25840f3454b9abe) (w 0x163e58481e68aa7 0x852033c06703cd 0x2cbc0f342158af2 0xa1e14381e68b23)) (q (w 0x79a2c9c9c703cd 0x2a1c0f3459596c6 0x16c65b381e68b33 0x79a2a8c55103cd) (w 0x34d40f345b39ca6 0x16de5a581e68b6b 0x79a2dcc94303cd 0x31f40f345bb8f92))) (q (q (w 0x6962bc81a48b8b 0x39ea2e3c97f03cd 0x36f40f345798af2 0x17f638081e68b97) (w 0x79a041c08303cd 0x112c0f3443b8876 0x180635581e68897 0x79a213c42703cd)) (q (w 0xcc40f34207840e 0xcc6469849a83cf 0x1b62e1845900d9 0x2f2a301c0050f79) (w 0x1c4168c1f0cee 0x13cc5d285208c0f 0x185e716885a8c1b 0x2ba30dc03b13c5))))) (q (q (q (q (w 0x1e3413782491b82 0x10a403f8145053e 0x2f6232ec007083e 0x1c05746738766) (w 0x19e600387cc815f 0x20ca14fc007053d 0x1c082467b800e 0xa6e003829a820b)) (q (w 0x21ea1fec00707f9 0x1c1c2467f800e 0x1aae0038970870b 0xe1a203c007080d) (w 0x1c1c04387800e 0x1aee003888a8703 0x226a373c00715c1 0x1c5e546f3800e))) (q (q (w 0xa0e00382828e03 0x29b22d9c0070b65 0x1c299470f800e 0x1c8e0038e6a8a67) (w 0x5d2392c0071cfd 0x1c0e24175800e 0x4660038118838b 0x10ba10dc0070435)) (q (w 0x1c73c442f800e 0xdf6003837c8e67 0x9aa2c5c0070b15 0x1c0ae426b800e) (w 0x1e0038c4882bb 0x8d413b80b50155 0xbec57a816d1406 0x2ae0f882b507ae)))) (q (q (q (w 0x313211ac05114e9 0x3b23a8ca6701d2 0x42c05740ed8206 0x2ba3aac96d0207) (w 0xc6c2fe47698492 0x1dce33b8d9e8bfb 0x4ca11bc237098d 0x9840a14133863a)) (q (w 0x1dde03b86be8eeb 0x1dfe18a82c11cb9 0xdf6236837d05d1 0x56a3c4c00511ad) (w 0x19fc14f8257028a 0x7c023843a82b7 0x10ee2a7838684af 0x18023c5c2810bf5))) (q (q (w 0xeea18bc317055a 0xc6c04185b300de 0x16ce2e08a0e8107 0x112e17282030895) (w 0x9b2300c34709e9 0x1272136c2510bce 0x170c6bc449d859a 0x1e360838b0c8bcf)) (q (w 0x643c68abd10d5 0xcfc0d681c303a2 0xd5c3c487ff005e 0x25b400c479187ae) (w 0x623d0c0a31cce 0x794733823900c6 0x28c3d080ef05f6 0x1ffc01782b5103a)))))) (q (q (q (q (q (w 0xf5c3c883570f12 0x79452b88de8f43 0xb2425b81a90bfa 0x179c45a87a110d6) (w 0x1ffc01782a50f22 0x17f61eb83570f12 0xd0c0668e570bf5 0x2bac17d85831ac6)) (q (w 0x2af416e80230366 0xcfc1eb859d0a82 0x2c8400c4791856a 0x1ffc017881d1cce) (w 0x1e4422583d706ae 0x22743eb81e50466 0xf5c1ab802f0d52 0x239c2fe831b10d6))) (q (q (w 0x2ba119c7890ffe 0x2bf4510861f1582 0x18c03f8a73047a 0x20740518e670032) (w 0xd5c01782a50466 0x8ce3c487ff07ae 0x2af416e80ed05f1 0x8ca076c2b507ae)) (q (w 0x17f418d886b04e6 0x1e243ff833f11ce 0x168c74688de8467 0x8841c24273916a) (w 0x104139849b0212 0x18c03781370262 0x8ec12b823d0092 0x1e243ff802f054a)))) (q (q (q (w 0x26f41c483d706ae 0x74c2df85eb1b7e 0x21c13441098466 0x1a400c80a3049a) (w 0xebc4fd408780c6 0x64c03b845d0c52 0x21c4b2831b04ce 0x1e243ff802f054a)) (q (w 0x26f41c485eb06ae 0x8cc0e981090b7e 0xc6c3c6408787ae 0x4dc0c98266826f) (w 0xa9445a808709d2 0xd5c3c487ff005e 0x8cc2f581d307ae 0x399c00c40878212))) (q (q (w 0xe8c40e80a30213 0x1ffc01780870443 0x26f41eb83570f12 0x21e11981d30b7e) (w 0x88445a85a309d1 0x74c2df89bd010e 0xd5c1eb802f0466 0x1ffc48a87890ffe)) (q (w 0x41446b40878f12 0x4cc42988810542 0xdca043c0871102 0x62099c2a9063e) (w 0x284c0aa81db028e 0x88605185ed010a 0x28c03f84510031 0x57c0a484de8467))))) (q (q (q (q (w 0xb0c110823302aa 0x207446b800710a6 0x1ffc00288810552 0x107c064422191ae) (w 0xaac03d813119be 0x69458785791bea 0x19dc34885330cf2 0xba098c2c9010e)) (q (w 0x1a098c1310536 0x235c475802f01fe 0x4c20d2c221023e 0x2bf439241318cc2) (w 0x28c733801900fe 0x156c55e88e7035a 0x21ac4f28881067e 0x88440e81a50262))) (q (q (w 0x4c604388390cc2 0x640a2811b19bd 0x399c5b08df51602 0x8ce16186910146) (w 0x214c6bd8661005e 0xbe110881d0262 0x214c1eb89e50349 0x422098c2211af6)) (q (w 0x16bc45a81098282 0x28c043883916a6 0x4260518108834b 0xeec10583df0031) (w 0x66051845d0212 0x6447381b70ea5 0x21c41c833f034a 0x6411988528033)))) (q (q (q (w 0x220408f80ff11d6 0x207446b802f0262 0x19fc13240198442 0x21e18f8b9e805f) (w 0x25d450083c516f5 0x42628b876281ff 0x4c622184d50a4d 0x2f1c6ac84d51a09)) (q (w 0x10cc21b8580834b 0x19ec284853a8443 0x115425385bd0c5e 0x882119c6cb0bd6) (w 0x22f2139c3d70b4a 0xcfc00942f9800a 0xa94037895e86e7 0x21e44f288d088a3))) (q (q (w 0x6422887f7029a 0x22f427d8498829b 0x5361eb88d1029a 0x53217cc2f910f1) (w 0x168c0f288ad04c6 0x10cc1eb82210b12 0x5361398831086e 0x534464859d0441)) (q (w 0xf5c358414d87ae 0x53431c8435086e 0xcfc4f288788443 0x874376805684e7) (w 0x374c1e880230ed6 0xb6c2c382dd160a 0xf5c45685a3117a 0x1f1c21b84330862)))))))) (q (q (q (q (q (q (q (w 0x1524320888d011e 0x53411088d104e6 0x244417c87f6843b 0x884468821d0466) (w 0x5360a685411192 0x22f210ec4d30a3d 0x10d4218851f09a6 0x5360a680190443)) (q (w 0x10cc218859f1675 0x9ce2d78c268467 0x98c46886910b25 0x309217cc14d07ae) (w 0xbe400c845189a6 0xbe61eb88bd0932 0xf3227dc5a91675 0x145e1c484330862))) (q (q (w 0x296151839b0149 0x5c00a800d0f09 0x164e36780188b13 0x622cfc6d10031) (w 0x1b2c00c45298a52 0x137626e80188bfb 0x62227c44f0031 0x140400c45058a0a)) (q (w 0x140e28180188a03 0x62284c5090031 0x14ac00c45078a0e 0x115622a80188a57) (w 0x6222bc4570031 0x129c00c445b88b6 0x12862508018894f 0x62251c4a30031)))) (q (q (q (w 0x14f400c44db89b6 0x14de29b80188a7b 0x6229cc5390031 0x14ec00c45358a6a) (w 0x138628a84e08033 0x137a288c5150a21 0x145425744df8a2a 0x12a628a84a8895f)) (q (w 0x46228ac5150da5 0x19a42764119813e 0x14ee3368d3889db 0x30fa0b4c66b02d1) (w 0x169c389461f807a 0x5960b2816a8b4f 0x17420b5c357085d 0xd5c003442f8866))) (q (q (w 0xf2e33883ca8ba3 0x14f2056c6670159 0x22c4604669894e 0x22a33fc4a10ce3) (w 0x13ea365c4350866 0x1fda367c4330862 0x18ba368c879000a 0x1b2c45e46d388aa)) (q (w 0x1bb613188d08d97 0x1e12389c65f04c5 0x1c4c4684725839a 0x10cc21882728e27) (w 0x8842fe86ec84e7 0x1fdc18a81a88ea7 0x164c1608879000a 0x199446882bf10c6))))) (q (q (q (q (w 0x8843a9865f0cc6 0x25c04782f91096 0xfcc1f883ed0132 0x87422b4753917a) (w 0x434057885f07d2 0x22f421a84310b1e 0xfa2086c4a50736 0x141c057885f08ae)) (q (w 0x434110821d894a 0xee402384d10516 0x1e6a086c19d0736 0x43433841d783ae) (w 0x43645e84350866 0x22f4002859510f1 0x1fdc36582bf0432 0x25c1f683f1021a))) (q (q (w 0x1c4c1f9808f0132 0x98e33282628517 0x11b41c280670b11 0x1014282849508d6) (w 0x884250826311a2 0xee42a9820310c6 0x1b2c15f82a30736 0xfb404c8097011e)) (q (w 0x21e40ce83f307e2 0x22f408687f7000a 0x1c92033c28b1062 0x7c2b9410d83c2) (w 0x14141c48571021a 0xb1424c83cd0946 0x9cc11088d10fee 0x10cc218866504c6)))) (q (q (q (w 0xbe442588bd008e 0x22b427488310b5e 0x2fb436841e180ce 0x212c45e8b570efe) (w 0x16bc28b426385f2 0x19c45684e91062 0x196c34787128517 0x15b42f4858908de)) (q (w 0x98c086828b13d6 0x218c0d382c1003e 0x19c17c884b03c2 0x1b3c45e4067808e) (w 0xe6c25083e0821b 0x22f421a825903c3 0x9661108455032a 0x234415f839b0561))) (q (q (w 0x25c047865f0cc6 0xfcc1f883ed0132 0x14f2131c1950ea6 0x35c436788ad0942) (w 0x189403b88d10d06 0x1d4c45e8423084a 0x19c2145c0671192 0x10d421983e90736)) (q (w 0xe9c016867f117a 0x22f421a84330516 0x434456428b80ce 0x88414582b1832a) (w 0x2322145c0671192 0x158a158c0670562 0x1dc2d4838f1aee 0x197c13188d1115a)))))) (q (q (q (q (q (w 0x23243a988bd0c66 0x2322131c2b100ce 0x22b2086c067021a 0xa2c131810d04b2) (w 0x22f42288454821b 0x13ec456410d821a 0x22f42198431021a 0x62033c0671192)) (q (w 0x12843a9810d88aa 0x98e30280ae84b3 0x10dc21985a51a75 0x20c2145c0670cc2) (w 0x335c431813f1276 0x143fb84a3163e 0x8cc60a8041086e 0x25c45e8259115a))) (q (q (w 0x23c04c83ed07e2 0x19c0a6884b07e6 0x10cc6738d488563 0x168c0a6884b086e) (w 0x19c3308233182a 0xfb41f88097117a 0x23e1f9808f0132 0x1fdc43184a3163d)) (q (w 0x23c41882730516 0x22b402082b110f2 0x1bb2047c06704b2 0x19c330808f0a0a) (w 0x22f421a8433048a 0x19e11080670cc2 0x23e26184c50cb5 0x3bc05c8a5b0615)))) (q (q (q (w 0x25e027812b025e 0x161204cc5030a69 0x16e2097c64105e2 0x113c29e414d8412) (w 0x16e033805a8443 0x2922119c06714c5 0x19c43a424580ce 0x9ce0338b7284b3)) (q (w 0x28fa145c0670dc9 0x19c37842b180ce 0x26e033809a85e3 0x1bda17cc06714a9) (w 0x19c062430b80ce 0xf360338a7c818b 0x1b8a1f6c0670ef1 0x19c36b43f180ce))) (q (q (w 0xfe603383f887e7 0x1d8a202c06709b1 0x19c4a7442580ce 0x10ce0338bf28863) (w 0x63a21ac067171d 0x19c680418f80ce 0x11460338cf6886f 0x349a22bc0671979)) (q (w 0x19c683446b80ce 0x130e0338daa8933 0x2c4a262c0671a39 0x19c4c644d980ce) (w 0x140e0338b7e89f7 0x331228bc0671899 0x19c5b7455380ce 0x1626033898e8ae3))))) (q (q (q (q (w 0x24021fbc06707ed 0x19c606458f80ce 0x16e6033873c8b2b 0x242a338c0671329) (w 0x19c296467f80ce 0xc3e033830e8a5b 0x124a365c0671715 0x19c1c9449380ce)) (q (w 0x66603381988727 0x18c21eec06707b9 0x19c278463180ce 0x100e033840289e3) (w 0x1d42055c0670155 0x19c07646cf80ce 0x426033810881db 0x63a030c06700c1))) (q (q (w 0x2b6c3de40678166 0x54c0ed8b148da3 0x186444b82ff0c06 0x1b5e16188930146) (w 0x1b12371c8ff109d 0x17f433d86e58a12 0x1bc616287768ddb 0xb237bc75d0f05)) (q (w 0x78429e83e91592 0x11540ca84a10736 0x125c107821c805b 0x129c08783b90736) (w 0x6860d08732841f 0x33fc1a4834b0805 0xc0c48e818706ce 0x20643918866843b)))) (q (q (q (w 0x100e44a84f5068e 0x125e34986951125 0x22c4525887d0806 0x86471980470b5e) (w 0x14bc42744038b4a 0x1c4a391c33f0e27 0x22543918403043a 0x38cc2d2887d0f9e)) (q (w 0x16942a1421d8432 0x2bc49888188807 0x241c314838b0132 0x176c25384031126) (w 0x1c8c55484c913be 0x292c10e845510fa 0x38cc02385af1162 0x2662cd85a50432))) (q (q (w 0x196c19e846f0341 0x69c1648695011e 0x15b404c834710ce 0x1c8c4ef85db0ade) (w 0x100c449887d0b36 0x11c2d788b11496 0x23e2d282191c66 0x30ac21a8e870e25)) (q (w 0x1c8c047830309ea 0x225410c85a51c66 0x1b5a047c87d0f9e 0xe0204cc4dd09b6) (w 0x214620842d1b5a 0x37d4449844f0bda 0x37d444984dd0146 0xd1c43382c91032))))))) (q (q (q (q (q (q (w 0x172421241a190fa 0x1e542fc421d8836 0x57c0a38b82867b 0xc121c5c0a302b2) (w 0x5320cbc11b032e 0x34416e414d834e 0x3642ac82b90c8a 0x17a444940d187ae)) (q (w 0x100e152862c860b 0x1b0a237c6910cf1 0x1b4a32dc6750a0a 0x179444946798b86) (w 0x11541f446d38bda 0x35e1ab80d68daf 0x2b6c12a89370f79 0x1c4e05182c305d2))) (q (q (w 0x1c8e56d8e670f79 0x1c963de81471031 0x1cf653d81c903b6 0x1d4640c80990715) (w 0xe2c40c4753811a 0x1d8e264838a8ebb 0x1fec0c385211032 0x2a541a38867062a)) (q (w 0x219a3bbc87d0cbe 0x23743bb83091902 0xcdc4bc86810d22 0x21f427382c302f2) (w 0x144425c875c8eef 0x1dfe33d862a8ef3 0x24b43bb800f0ef1 0x197c54a400f8e7a)))) (q (q (q (w 0x237447f87528eef 0x21f416183370d22 0x3e39e892d001e 0x1a4465087231031) (w 0x2b2c44947238586 0xb0c6f9838b0e26 0x2c3c02188190c8e 0x12040088647130e)) (q (w 0x131411440118e46 0x2b3c4958d9102de 0x38cc41a81f11bc2 0x6b40ee81cf011a) (w 0x219c1a3868314f6 0x225400888d50cfa 0x1b42008c72311ba 0x127c328846d1386))) (q (q (w 0x235409780ef075e 0x219c49a892b159e 0xd5c047865f0586 0x1284020408f906a) (w 0x2ddc46a81fb1b66 0x275c5d885df15b2 0x7243de88d9011a 0x29ec0d681db03ba)) (q (w 0x1ddc35985f3011e 0x364432f87cf112a 0x2352047c683106a 0xe2c2648cd91282) (w 0x2340d08819030e 0x76c0ee81c90f7a 0xd1c4338b0f06ae 0x26e40478a7b0343))))) (q (q (q (q (w 0x1c8c46e8011001e 0x351c6fa8892801f 0xb0c71981cf1032 0x46007852f0a86) (w 0x1c5c65a829116ed 0x148453d81ad0342 0x26e441a8099030e 0x132434f84f90bbe)) (q (w 0x1a0c3e788950716 0x236404680111032 0x3c39188dd0a5e 0x3c496887c801f) (w 0x466b587bc801f 0x2852047c0770b69 0xa9411d4099854a 0x73c189820904c2))) (q (q (w 0x2b627780ac8343 0x1bc20fdc2c11301 0x1074312446d8a02 0x168c65c449f8ada) (w 0x164408385c6898b 0x213c2ad88668b23 0x279471f45c7801e 0x3c42788dd0b8e)) (q (w 0xa441a183608b8f 0x1c4e6578cff0516 0x1a1420c810905b5 0x1a8c55a86a71392) (w 0x75a391cdd31ba2 0x9417041d78642 0x2764146473d804e 0x16044e9816f04fe)))) (q (q (q (w 0xe3c44f8ab114ae 0x9aa146c3b10a82 0x1154334426b8bca 0x196416383308cd3) (w 0x2e7c3b687968663 0x6e45b84659928e 0x1e5c6688dc48ea7 0x9bc133807f04a2)) (q (w 0x1e5a3bcc0a31426 0x371405181470cba 0x1de232ece4d0292 0x1c3a32ec65d0552) (w 0x10a46e284bb0972 0x9aa25cc74d0cba 0x102c30c879700fe 0x9ae05184b90802))) (q (q (w 0x158c1c683950cfd 0x13e45f7869f0c72 0x6c415d89b28973 0xbda25dc6df0a2e) (w 0x66c0f4824704f6 0xac433f872b0976 0x13e425c85df07f2 0x3c40f4876a8337)) (q (w 0x91e6458c9d05ee 0x2fe06080bf07c9 0xa2c119875b0ce5 0x25ba060c0f901ea) (w 0x208a13dc1b501c6 0x113c1d4426b84d6 0x3544664806087f3 0x12e650285dd05b6)))))) (q (q (q (q (q (w 0x19e09480670255 0x3b225dc2931909 0x13bc120465d868e 0x1d92339c4ef198e) (w 0xcf2387c3d3082e 0x1a2424383b50eb6 0x13bc4cd86b70c76 0x1cae05d851e867b)) (q (w 0x166c19e8d3d0e1d 0x7942f883af0286 0x121c2bf84450a3e 0x273417b827f0c76) (w 0x1adc34488f301fa 0x1a2c57484811ce2 0xcf627786651336 0x19c402b800303f1))) (q (q (w 0x1bac393841707a6 0xbc404d83cb0aa6 0x11142cd851f067a 0x9fc1d7857f0286) (w 0x17c417b848703ca 0x3ec31d868b0d12 0x266c35b89cd01fa 0x19945748e7111e6)) (q (w 0xe65f84ef0902 0x15e31c857d18fd 0x121a07ecbeb1449 0xcf6277863f00ae) (w 0x122207ec0fd05f5 0x20ea177c64305de 0x17242b2801f04c2 0x7e40c8859b0bf2)))) (q (q (q (w 0x11162e485f883f3 0x148428f80bb09b1 0x19c639585208aa7 0x1fa22d9c1d90b65) (w 0x1bae4a887ef063a 0x117c23c8a910795 0x19c45be43cb8ce2 0xbbc70e8e610116)) (q (w 0x13bc332845f09a6 0x1a0c001834d069e 0x19c42ef8baa8e1f 0x1362395c4f91662) (w 0xed429284ed01f2 0x1dbc3b085f30892 0x13bc17880c50862 0xf04387884e8893))) (q (q (w 0x3e474184308ecb 0x147c2e484d90886 0x199459885210ce2 0xd341a7834709de) (w 0xd0435044438006 0x1324677476f8b92 0x21243418c7f0886 0x1d9642287af0eca)) (q (w 0x1de627786651b41 0x25443f7851b001d 0x14544068065129a 0x146e00183470d52) (w 0x119c1e9802508d5 0x144c24482fb0a3a 0x15407c812b025a 0x20d43fd84430b5e))))) (q (q (q (q (w 0x2cfc2408e71069e 0x1994277800305de 0x227c26983ca8a3b 0x199418f831d0a3a) (w 0x1de4001834d09de 0x147a1e5c94d0a36 0x22e0458a3d0786 0xcf42bd857f01f9)) (q (w 0xbbc1a6834f16fa 0x144c246833d89de 0xfb21e1c4ef01f2 0xed43ac873b0ede) (w 0xac228dc2fb0afe 0x15c2e783b50eb6 0x133428d84830c8a 0xd1c19e867109aa))) (q (q (w 0x39c434187650796 0x368400182ef0902 0x203202bc66509de 0x7343f9406580ca) (w 0x19cc22441cd8676 0x200439585ab09aa 0xb0c53d8993039a 0x1bac032831f0fce)) (q (w 0x13b454b80ef05e6 0x2cfc6d083c300ae 0xd3424086651ce2 0xd1c1a787650796) (w 0x1d944a684ef0006 0x2a5c209844880af 0xd1c277833d09b2 0x1c3a0e6c34d069e)))) (q (q (q (w 0x22e27784d30116 0x1e6410c81f90285 0x18fc1d7857f0e4e 0x123404d851d03ca) (w 0x144c1e18a770912 0x17c404587fb01f2 0xd341a784ef1b42 0xad43328c1b0006)) (q (w 0x1d72045c05705da 0x264422184c909a6 0x368417682b51836 0x7e602b866509de) (w 0x73440c87630ce1 0x13bc6d081f90e1e 0x199460d89910006 0x47c02b82ed056a))) (q (q (w 0x1ad440640038116 0x73622a86248117 0x189422a844f0319 0x7e6023801f0bd6) (w 0x50c04e896b1b7d 0xc0fc4143808e 0x7e600185f10b3e 0x7e440687810c01)) (q (w 0x1a2463941f9901e 0x2ce43ca844485df 0xbce33283dd0dbe 0x7a42a285cd05ed) (w 0xbcc4618a4e8677 0x25a407082ef0676 0x298462e881908be 0x7e440f88a70b56))))))))) (q (q (q (q (q (q (q (q (w 0xad43d3880f0cca 0x15f424341f98432 0x24ac35780fd0c7e 0x19940fc85a503e2) (w 0x174440640fd856a 0x199434186b3068e 0x206207ec81901fa 0x1e0432e416b82d6)) (q (w 0x3f4403816b101a 0x203207ec7a7101e 0xc7c1ab859f06ea 0x5ae07e88090006) (w 0x201c49a852f0119 0x20341a3894d0642 0x3f4404811f02d6 0x5ae2cf892c81fb))) (q (q (w 0x1d2440341f9901a 0x35c00181f885df 0x35e07e82c305da 0x34941e280b300b5) (w 0x25bc0958129004e 0x117c50c80e71562 0x9e15a80f90cca 0x16e35084190739)) (q (w 0xd3c1a680271031 0x3e406b88091146 0x14f2013c0fd0fce 0x115425640d788aa) (w 0x292094c5390a6e 0x1c8a052c2e50406 0x34424c41f989a6 0x135435085dd0972)))) (q (q (q (w 0x2152101c6a30b52 0xa9403542f38b7e 0x4c458406b8636 0x81610280ae8677) (w 0x21dc10c82170675 0x367445d81d7167a 0x18c035878f059a 0x166c0ebc96500d2)) (q (w 0x168c2ce88b70636 0xcee0318d94842f 0x1e3c10081c30475 0xcf618d82a50676) (w 0xb9a1bac1d10f1d 0xb9e47d82c10636 0x25b21bac1c306e9 0x25b2087c31b021e))) (q (q (w 0x31ac2fe439d8636 0x139c36486c50d02 0x19dc1ce80ef13aa 0x15042c185f11162) (w 0x85c08788b303ca 0x18c15282390cc2 0x2cf443b833f0636 0x43c04688ba821f)) (q (w 0xcf437485bf023e 0x21dc17388490432 0x3672087c375167a 0x8e6165836d055e) (w 0x43e0878b270f1d 0x752173c2cb1b39 0x1ba40eb41d58532 0x4dc45d808d0aaa))))) (q (q (q (q (w 0x21dc18d811f0432 0x52c6c14137967a 0x43e09b810e83af 0x4de03481071d15) (w 0x75c06d864b0611 0x4dc083831b01b7 0xb3406d4137859a 0x75e13f861e81b7)) (q (w 0x18c03482e70f51 0x165c00988d48533 0x21fc472897b10a2 0x31c6c942e7967a) (w 0xabc0d140c79b1e 0x68e0ec80630636 0xc6c4fa830112d9 0xc6c3aa42af8cae))) (q (q (w 0x36742df82ae8603 0x1ea20d1c1a305ce 0x1df40d182af826e 0x68e17386770636) (w 0x1ea418d82a50675 0xaba166c2cd0596 0x27c03483a51b2e 0xb9c18d82cd1b3a)) (q (w 0x70e0e18238855f 0x75403f805f0601 0x4dc14c87a91036 0xb9c0e182e70636) (w 0x74424e87a880bf 0xabc0e1805f045e 0x17e17386770636 0xc6c0ea89190601)))) (q (q (q (w 0x158c2ed881b054a 0xdc2f382170a82 0x68c470831b054a 0xb9c14c805f0712) (w 0x1e3402f87330702 0x12da01bc2e70636 0xc6c01b82cb0402 0x12a201bc43f05ce)) (q (w 0x120409e813900de 0x366a02fc31b006e 0x47c04688590cee 0x17d442c41378636) (w 0x172a09ec84f0cee 0x12041dd88491a2a 0x81411f41a38cc6 0x1143e881d9018e))) (q (q (w 0x1bc2e085911316 0xdc240831b0346 0x31e085810701de 0x31c0858137015d) (w 0x5d209bc05f109e 0xa34424806d0066 0xc6c04180450b3a 0x198c08587af0902)) (q (w 0x31c046885910aa 0x47c02f884f006e 0x1df43e881370142 0x3bc09e81070636) (w 0x1f4202fc05f006e 0xc6c152806b07f6 0x31e18d8e848143 0x42e03784a70dad)))))) (q (q (q (q (q (w 0xbcc03580db0fa1 0x1ae06385550636 0x41c050c2f30141 0x282035c55500d6) (w 0x2603580090aaa 0x17f2035c3ed1a51 0x47c046885900be 0x142413140a18012)) (q (w 0x367432986c10d86 0x23442c867700be 0x2860508009023e 0x21241d88a8b0271) (w 0x19b406483ad00da 0x20c152845b008a 0x213c22f84810636 0x47c0468859006e))) (q (q (w 0x284034809f0012 0x81c081400980be 0xc6c6ce8657061a 0x8240d380370902) (w 0xc54160830880bf 0xc5416081a880db 0x2861dd81668107 0x462063c5c30215)) (q (w 0x13bc20a40db88b2 0x364158410388be 0x19c430684d88217 0x13ac34588c71c1a) (w 0x4de2fe84688233 0x29209cc5fd0cb5 0x75c26240a583ea 0x1cf4247413d94ae)))) (q (q (q (w 0x354467a82b70572 0xadc699417585b6 0x7da0d1c6e10c3e 0x6a62c0858504fe) (w 0x70e140827906c1 0x4da0eac5fd0779 0x70c2fd41d78d22 0x79436c82088387)) (q (w 0x355c13e836083b3 0xdc20fac5410b06 0x129c6a14201853e 0x81e2cf836e840b) (w 0x2f1210bc5af17b9 0xaf462f422f89ae 0x19942d289388473 0x98e147822a847f))) (q (q (w 0x191407582bb0df9 0x942ab86990472 0x8e4296427988ea 0x15042b1838d0d2e) (w 0xaf455b429989ae 0x740118228855f 0xb2e71e852c803b 0xac2166c63f08c6)) (q (w 0x14ea173c6850d0e 0x177c1e642f389ce 0x232180c4f90d3e 0x13cc0b94309800a) (w 0x3b2186c0f502d2 0x87a19ec35f06ba 0xa2c394876b01b2 0x29dc575816d05f2))))) (q (q (q (q (w 0x18fc318421f856a 0xa942e1862686bf 0xbec1f380c086db 0x1dac64582810362) (w 0x391c1d98759048e 0x19940f885a116f6 0xd3c18642478b56 0x135428b417f82fe)) (q (w 0xb6406e82230aca 0xdbe0f28a76861b 0x15e420805710a1 0xdd646a800310cd) (w 0x21a21cec45507f1 0x7da1d6c6770cea 0xa045d041f784fa 0x118c230867e84fb))) (q (q (w 0x132c23c43c388f2 0x122c0b78d388797 0x187c39384670136 0x160413f8e430352) (w 0xbe20d4c6610762 0x33020c4c1810312 0x243f543dd89d6 0x119407b843087f3)) (q (w 0x3de1d8853b091a 0x1441e880bb0259 0x11540ca81e080a3 0x19c47068baa83c3) (w 0x28c73387d087f7 0x211a0a0c8090282 0x143f544138cf6 0x11e2221c84f087f)))) (q (q (q (w 0x16b41c78e13059a 0x10cc2358d0e8893 0x1caa22cc66b069e 0x134c18084eb1c1a) (w 0x19c417c44658cbe 0x9407542f99c1a 0x2db2233ca4d147a 0x110a23acdf31602)) (q (w 0x2bfc17e4443894e 0xec433286390c76 0x2ee05d86548907 0x12361fe840709bd) (w 0x2352247c9ad015d 0xe1a24cc7fd000a 0x1440044a985ca 0x3400a8382896f))) (q (q (w 0x186440844b9802e 0x1ad405184db09ba 0x4ae07c812a8997 0x16ac67c839b11c1) (w 0x3e4688813489db 0x144e3668468826b 0x31840b4816502e5 0x4120b2c4f3069e)) (q (w 0xc8a0adc07302b6 0x294a0b4c5c103a6 0xd2427a41738cc2 0x3142191c6831b22) (w 0x9e2279c3951566 0x65426842798cca 0x17f428286f089eb 0x201403b89f68a2f))))))) (q (q (q (q (q (q (w 0x12a228dc6610cbe 0x142c2878197193e 0x1ff4327851b0fce 0x198432f88050cc6) (w 0x20020cbc3d70fd6 0x134c72a8b370a32 0x12a42fe87728953 0x1dc0cb84f50fea)) (q (w 0x198c3fe865f100a 0x38920cbc7fb0cc2 0x1fac0cb87ef0622 0x65e32f880507ae) (w 0x7c24fc5e9093d 0x13d618187ee8953 0x142e341893f027d 0x19d4198837d0935))) (q (q (w 0x4fc2738da1100a 0x3bc2d0880105da 0xebc11f864105f6 0x19942d281f10b0e) (w 0x741578ca68663 0x12bc269847b0782 0xcc43d187f10ff6 0x161c2a4863f0902)) (q (w 0x19942d2823f03e2 0xb1e16389168663 0x19c400e86df1ca1 0x1fec269847b0a42) (w 0xcc43fe80fb090a 0x18fc1ab87a30fe2 0xbec0b685870a92 0x8fc320892b03e2)))) (q (q (q (w 0x334a198c6650b4a 0x1fc423d801d055e 0x199431f82d30f46 0x143e2cf837086fb) (w 0x19fc5f1851b851e 0xfb43ac83b301f6 0xf041be84cf09ae 0x190417d87a30fe2)) (q (w 0x704500437d8cca 0x4066847d078a 0xfcc38387190202 0xbec26784d707da) (w 0x14761d8866503e2 0x7428fc2af1955 0x7c41d8851d08f6 0x1fd228ec6650b4a))) (q (q (w 0x1e8c3f8851d06fa 0x151c2a4863f05a6 0x1fec2d2864103e2 0x168411f85870662) (w 0xcc60f885a50cca 0xcc419582d31779 0x56a195c21905da 0x31ac3f38da3067e)) (q (w 0x7415789f28663 0x1fac19887fa86fb 0xcc6195823f0c72 0x86419482071b45) (w 0x27ca28ec7eb05da 0x8fc00e8549061e 0x16946ee82dd019a 0x1fc429dc2b503e2))))) (q (q (q (q (w 0xcac28e87eb0f46 0xa3c2ea432b8662 0x311413b82328663 0x14760918121003a) (w 0x15962ea8be3194d 0x8fc2d0830f11b1 0x15ee2d28665136e 0x15920a8c6f302a1)) (q (w 0x1bec07c85870a36 0x228411f85490fb6 0x19942d281f11c8e 0x74513451b9106) (w 0x6943ad86df0766 0x26c39a8c328afb 0x146c2be8185024a 0x3d42b2835904ee))) (q (q (w 0x161c2a4854701f2 0x391c11f88f70df6 0x19942d088a10fb6 0xcac2bd81f10b4a) (w 0x146e04d8c34824b 0x70407382d900b5 0x241436a87570e32 0x2f451383d3003a)) (q (w 0x289a02dc0550172 0x16c28e851b06ba 0xec0f885a50b4e 0x30c202dc27701ea) (w 0x1dac062804b003a 0x16c1d987590ec2 0xec2b2827701ea 0x18e42a485a503e2)))) (q (q (q (w 0x26dc11f858711ee 0x16943328e470df6 0xcac092855503e2 0x169407c86fa80b7) (w 0x16e195805b03e2 0x16c08f833f0a75 0x1bec01d8665136e 0x10c207ac1f10b4a)) (q (w 0x34243518cff0836 0x2c417841258d42 0x5140e080af0e32 0x207c1138be30492) (w 0x4941ac8337066a 0x1a4407a88550586 0x26dc17683431bde 0x1bec0b6803b0cca))) (q (q (w 0x151c2a4863903e2 0x16842d288f7047e 0xecc098843081eb 0xd4c26c800307ba) (w 0x31418587610e96 0x161c4db805b023e 0x1bec0b6803b0cca 0x151c2d288f703e2)) (q (w 0x220a092c0f5047e 0xb661a688ef13ca 0x1fc57e8769005d 0x207c05189930f3a) (w 0x49405883e7035a 0x7c437d80ef05b2 0x3d444185a511ee 0xe042ba402f8b42)))))) (q (q (q (q (q (w 0x139c124848e81eb 0x279413581259b42 0x1bec0778665054e 0xaa413385a503e2) (w 0x206216cc02f0bd6 0x19416c832b8ba2 0x21c3b680f485b3 0x202407ac31f1ad6)) (q (w 0x8fc29f802f0bd6 0x49442c441b80b6 0x3d420d82a713ca 0x16c33282a904ce) (w 0x14fc0f886fb01de 0xbc2f585a5047e 0x146a017c2d900ca 0x3d611383e704ee))) (q (q (w 0xec07a81ad005d 0x23dc0f886fb02da 0x124131402f8b4a 0x3d627e85248093) (w 0x14c07a86f70765 0x316a029c4bb016e 0x4041d98001078e 0x1c2c38f876101ea)) (q (w 0xc2c04d80c50f06 0x702000c1f100a6 0x6241138be30e36 0xd1c0f8800106ba) (w 0xabc36f40018686 0xd6c5f1871305ba 0x8aa05bc665067a 0x3341e3890f06b2)))) (q (q (q (w 0x1d8407a81010766 0xc2c06287830e16 0x169433280b700a6 0xd1c0b6803b03e2) (w 0x16c08f80010686 0x19942c385a1136e 0x7c437d816d0076 0xbc11f85490c82)) (q (w 0xa2a000c5a511ee 0x2f8c11586df1a7a 0xd741788d8880a7 0x3ec24280530526) (w 0xbc1a1800109e2 0x23dc01d816d0a92 0x1bec4db823f0b0e 0x60f885a50cca))) (q (q (w 0x23ba017c5a511ed 0x7405540538b42 0x3c42740ab836e 0x3d61d88586816f) (w 0x21da07dc8511092 0xc3a092c0730cd2 0x4920e0c37f067e 0x402d81c1125a)) (q (w 0x169411f81f101ea 0x12431741258cca 0x129c22a85bd07d2 0x16c2f581251162) (w 0x16940f880f50002 0x70446e40498cca 0x18e424286b1110e 0x17f46ee823f0b0e))))) (q (q (q (q (w 0x7c42d286650b3e 0x49446c41c18002 0x8fc2a081c10092 0x11542de862e8093) (w 0x243c0da851e824b 0x21fa0e0c2b505b6 0x15240e0833f02d6 0x47c0f88665047e)) (q (w 0x1f4c44c800100b6 0x81a024c0450092 0x81e02d8001063e 0x214447f85a111c1) (w 0x168442a42638092 0x213a153c049040e 0xf842648389147a 0x254c25384550cd2))) (q (q (w 0x15542cf820701f6 0x7c42d28665054e 0x124022800100b6 0x50442c420784c6) (w 0x210c07d802f068e 0x16c0f885a50cca 0x3ee47f82070092 0x434284885f0275)) (q (w 0x1a4407783350492 0x37bc2fe86fb0586 0x215445b8883094e 0x81c07d802f0b42) (w 0xbb4024826301ea 0x16c0f885a50cca 0xd5c53f40498002 0x221c2cf820081eb)))) (q (q (q (w 0x141c0e086b101ea 0x18e42a484e70a0a 0x306c4db823f027e 0x7c42d2866505da) (w 0x1242518481023e 0x3d615a805b0002 0xd1c42c86910271 0x3d40008049005e)) (q (w 0x3ee000859e805f 0x12425186650a15 0x2db2086c05b0002 0x64346868f083e) (w 0x2164282865b0a6e 0x3d402484a3021a 0x210c07d805b0002 0x14c47f80f5005e))) (q (q (w 0x12425186650a16 0x4fa017c05b0002 0xbc282805b0946 0x1612017c0010092) (w 0x8aa024c37b06fe 0x136405980538172 0x2ce1358a7e80b7 0x281c0f880ab14c1)) (q (w 0x2baa055c2b507ae 0x131a07ac27f0502 0x128c29b40fb883a 0x4ac025876a821b) (w 0xaf41da81350eb2 0x3e43048ab10576 0x4d606f8a888257 0xa6209cc45905e9)))))))) (q (q (q (q (q (q (w 0x8b209fc449071e 0x149c0c480590522 0x15841cb83ed0dde 0x33fc6e880610d96) (w 0x13cc6be86a7156a 0x268202cc4d309f2 0x3814030c4d30dba 0x3bc5b2812e8283)) (q (w 0x220a097c92b159e 0x180c3f941c1896e 0x81e00a800d0403 0x1fb20e0c1c111b1) (w 0x216c11fc867000a 0x66c13c8b9a84c7 0x1a8c39b882d0472 0x1d3c1bb811f05a6))) (q (q (w 0x88c0308557072e 0x16ac3de81ad09a6 0x88e0ee879d0462 0x9fe0cd81f1055d) (w 0x29943cb86070b32 0x88c34086870d06 0xe0c1c38061072e 0x1ef4269874f06ee)) (q (w 0x1e7411885ab035a 0x28dc416422383ba 0x88c33186650f52 0xa9e1c1838514f6) (w 0x1ea4331822314f5 0x32c2111c2a7094a 0x32c08f82d307e2 0x13e423d8c1d09e6)))) (q (q (q (w 0x134c22f8479072e 0x374413c8710854f 0x307423d8479054e 0x47c16984d31bb6) (w 0x88c3c742a788be 0x16ac1c7852c8447 0xbc61618b0085b3 0x2ba185c59d0341)) (q (w 0x19242ec824b0dca 0x1bb4315845b15ca 0xcf634685ff0bca 0xeb426280c710c1) (w 0x1ce445185fb0fda 0x163c396817d02c6 0xf5c3548219052a 0x209a0b1c0b90cee))) (q (q (w 0x2ffa0bec82b01da 0x27245c384c9089e 0xb6c1c4880b1be6 0x2e340db8b2d0bb6) (w 0x355c0b1817d07aa 0xcf4721836106c6 0x191c32685410bfa 0x358c33a80450cee)) (q (w 0x58e19f83d70b3a 0x1cf415b81990b8d 0x2cb42ef82db06f2 0x15047218b8d036e) (w 0x5f61eb859d1ac6 0x5142f6867b1425 0x6b46f98337173a 0xcfc4138abd100e))))) (q (q (q (q (w 0xcd40a286ba852b 0xcdc48c8e6714e6 0xad4241839286b3 0x15042ce83d71c86) (w 0x204c40d880b06bb 0x18c470f848686f7 0x167472183b1098a 0x2ff411d43858a82)) (q (w 0x31c2e183270c5a 0xe4e1eb82d308aa 0x17f435e84ad0031 0x5c10343978cea) (w 0x18ac28085ed040f 0xe5e2fe83970d8a 0x345c3835d0f1d 0xd7600b80151a46))) (q (q (w 0x1b1431585010bda 0x30e444943c78bfa 0xdec26484db09ba 0xf1c35e80290a72) (w 0x17f419f8d63072e 0xa633a86770c8e 0xa4309835906f5 0x19d402281ad0726)) (q (w 0xa5415281b306ae 0x191c33b86a902fa 0xcfc6b181630c9a 0x16742a085fd067a) (w 0x1b14280835c86b3 0xe4c014844f06b2 0x1141ab81ad0366 0xa5415281630cea)))) (q (q (q (w 0xcfc6b186a902fa 0xcf432686470cee 0xa62ce85410bfa 0x33c1c281990731) (w 0xeb42ef873d056e 0x25d417082db10ba 0x19dc0148abd13ae 0xcfc6b185411c86)) (q (w 0xa62fe83d70b3a 0x4b41718c2b085d 0x16e41e281a306c6 0x13140fa81730b06) (w 0x1e544f981750386 0x33c56381990ed6 0x177c1bc873d056e 0x275c4ba82e105b6))) (q (q (w 0x358c2a08e43157a 0x58e1eb859d067e 0x5ce3c581f70b05 0xd8c6ab80b91a9d) (w 0x1e54390817306c2 0xae4563876b0e62 0x15042ce83d71c86 0x2e60db81b30376)) (q (w 0x1e8c3d980370f55 0x1fd400288b082e7 0x181428680ae82fb 0x2b9436086c3040e) (w 0x70e0ef87bc8347 0x15a20fac45309bd 0x177c1ca84d70d4a 0x130c6f482e683ef)))))) (q (q (q (q (q (w 0xae63708111052b 0x221a100ca730401 0x9ae46e800504d6 0x16ac12381f10ea5) (w 0x304687872e848f 0x89c01c804b052e 0x12462e822907ce 0x1262d281f10cca)) (q (w 0x306154833304d5 0xf6c00680150d55 0x2b943478c8907b2 0x144c1de854b0842) (w 0xb1403b86cd032a 0x1dc1628d9e852f 0x2064009889f1046 0x128c27388131036))) (q (q (w 0x113c1108539094e 0xb8e27f84328443 0x2c5c2758e0d09f5 0x42450689b48667) (w 0xf5c30683ed05f2 0x17e219ec2b1158e 0x13ec3cc821f03e6 0xbe4338809b0ed6)) (q (w 0x2c5c27583dd0502 0x26e1eb860d067a 0x85c63282750a35 0x140440b41f3888e) (w 0xc7c06087e6842f 0x208c712832b1012 0xcf6154836a843f 0xd661a087450799)))) (q (q (q (w 0x2cc435084d7099e 0x23fc40f435d8d06 0x91a1bdc80f0602 0xfbc27b85e1071e) (w 0x1d043a2877b06f6 0x9c341869d0682 0x1e9c01785f306ba 0xc7c3f3831d100e)) (q (w 0xcf440483111016 0x203c1ab832b043e 0x87409f824686f7 0xd741bd86a31ba2) (w 0x169401780270be6 0xc7c403880b0fce 0x1a0c19e831d0622 0xd5c1958809043e))) (q (q (w 0x9e330880f0f4e 0x1e4c14c8e9b0bf5 0x135c26785c907da 0x19842d2802f043a) (w 0x11ca09fc4cf0026 0xad46e9890f048a 0x201c55386610b1a 0x1f9c40787a7027e)) (q (w 0x135c013880d000a 0x54209fc697099e 0x38046508b9f03f6 0x1a44404831516c2) (w 0x1b0c110821682a3 0x143f385fd15ca 0x19dc34884d30992 0x9c40680131046))))) (q (q (w 0x201a09fc13f1016 0x30e40f8881312b6 0x202c40f80cd05f6 0x54438188ff01d6) (w 0x138c20c83f1004a 0x2ad431e86870d0a 0x198440782d30d46 0x4c41180050fce)) (w 0x3ae09f8027101a 0x4fc07587231011 0x75c80f0f4e 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,495452590369595433),(1,69825498636343),(2,5704785945),(3,106108576858165),(4,6752319071829623316532),(6,128657491853445),(7,17181352020),(8,7121258453055151571028),(9,69824693149756),(10,128657491853459),(11,128657491853475),(12,1153043564894748768),(14,468396903785209861),(15,15638241382),(16,9224480051020600803506),(19,106113341907029),(20,77078134155931315805364277),(21,7674638258917031903365),(22,9445759904665320603744),(23,60480052191273),(27,100616656592982),(32,13423403111),(33,1144045712696524903),(34,14362927207),(35,15369789542),(36,274853821217828904958502928409),(40,3837251568588969656337),(41,3837107435809244585992),(43,7896026217644439642164),(44,17282012708759934896755879349957361670),(45,2109529069008961982502910709399558),(47,9408663729242681507942),(48,3837377684225969913892),(50,105559626350633),(51,237703832053142423362898919430),(53,311992929976338370547667189790),(54,1107986125795041430),(56,756688309946753156),(57,121501739647029),(58,900812294115631236),(59,17114718310),(65,118209782390937),(67,106115020038277),(69,14765523008),(70,125352848924696),(71,1153061708178464870),(74,12148088995),(75,4989928379747691700888614950043665),(76,1153051260939215017),(77,778599035955807758868416209728753886853790152119092822020),(78,9076870068534930620518),(80,74357719574409956944035942),(81,1335453),(82,968384432145981542),(83,9076870068534930358374),(85,257522661737780766182893494296),(86,55617339782617703767531593),(87,11678236816),(89,139646432944181),(91,17180557364),(92,171519927288435408734588848687888036421669),(93,468414498118836241),(95,8560194582591139094669),(96,12953042969),(98,1841997538375368710),(99,905332388095271008),(104,8052418702966253915166232799387654),(105,1044961021390299300),(106,100067035119783),(107,1153042465383063648),(108,119989614136321549866778630),(109,110512261177484),(117,702621472166420540),(118,19949674379627129561587718),(122,61026586763311),(123,1315888263552598450917190089326914755518136326),(125,8707908163812567130214),(126,702645663032860727),(127,3800484182882397790244),(128,688330328327437770552456183826),(129,4990047234985534171455083749498965),(130,96762728022069),(132,2211045117289995720523604235010054),(133,2150185509078647855449013489909766),(134,9445732885817275392096),(135,7379521881134630494280),(136,982954919004800188500741865478),(137,67077457846357),(139,6107602964),(140,2576158202832879230024796780822534),(141,923337440017752197),(142,117659959255191),(146,9445795941158921568352),(147,99514325835841),(148,9445732885817208275040),(149,19608181959034340761665789890079694854),(151,4503229787091758822713750058360873),(152,53331481927712),(153,140200686035097),(154,382836206574133256),(155,140204510593120),(156,21102833208305177705690436478886264836),(158,1315884179831969530346907214614195100960571396),(160,55617265892057517988159556),(161,4827797863493787298636242756108390),(166,1071982617677865062),(168,1148518520763654196),(173,869281045450063925),(174,138003474915485),(176,207993875831552096154192756740),(177,4649043432866125881380),(178,4686004472810744242207),(179,9076870065234516426854),(180,8449514115398760734873),(181,1581152),(185,387339257452363783),(186,257522056647681663110960414726),(190,109961363914817),(191,572010482681241625),(193,122601385664534),(196,14462684238689358585862),(198,8707908163813707972808),(199,29016581061176261829853190),(201,100067035111527),(202,15638012006),(203,100615515463704),(204,2150145890765781392725942449782788),(205,1315885540961315527074406171265710829753909252),(206,128108474212454),(207,130307497607301),(208,100617462030438),(209,633902378359595167881735831617),(210,980480551227206587906200436742),(211,16577388646),(212,1159778962943571528766736403032183491249963012),(224,125357211713636),(225,1031415035249967188),(226,7416415375880193605790),(230,9445804952208547586144),(234,9408776336827094974560),(235,17113596000),(236,55314591999032214910992485),(240,968384433957421152),(241,2398346963153747869713),(243,140754603130982),(245,1004359347591618633),(246,1049464070926041191),(249,1967594299905833838603212238823430),(250,995415378443247713),(251,454910296776474660),(252,3579051192555890188294),(254,1126020865403887700),(255,70124191579785292424700040),(256,584360897514491699811400695873),(257,302087898541575205822409383942),(258,905324690440069216),(259,1053962173263577153),(260,100616656707686),(261,118208037331091),(262,13423386765),(263,574473397164594660909236666464),(264,819750800968704162),(265,129754520223907),(266,819752450236145767),(269,9445881521099733450896),(270,4095668131704727093314),(273,54709870771772868245856328),(274,139650124816510),(279,59929088598036),(280,99516876472360),(281,163424709612943488351884935172),(282,3837359656632313913361),(283,1062975419295539302),(284,4501537032622934777875),(287,100065759207478),(288,53332622581777),(291,2089338279058619450611052665053190),(295,129207985635491),(297,106115087179830),(299,140203101831270),(300,18112881600836621668677578244063543300),(301,64877025058838),(302,292766964819157017),(304,15637749862),(305,105565331324982),(309,17046683673),(310,129207985537164),(313,1338775221149491351533018375421956),(316,148379895205151626618266882062781784432646),(317,247727119315181573),(318,4353900032388126728239),(319,10779734354278851155233505443572446012534843031556),(321,112711351648396),(322,1153047412648313001),(323,1044943977483362406),(325,1783450743219552262),(326,2555875795345253617333169390428166),(330,1783480984286019644),(331,9408744807231657410662),(333,12953510041),(335,12953460894),(337,16577650790),(339,35560520382238844951607293346256166967),(343,531454995149791251),(344,1783483732595408962),(348,250093206822035454981455421446),(351,529870376669163829950157144080),(354,17114783846),(355,15369412755),(357,17282012711235815049118109347317071876),(358,2109620688360445503514210801336324),(364,2048733842747781322038237747789828),(369,314456115116164926995905511430),(370,15235047526),(371,217711557312578),(375,106115020062760),(376,1925301),(377,1004359347591594057),(378,34088551759894),(380,7951019038278024659525579240095750),(382,463924643527991334),(383,15772041370),(384,15053092658833045274690),(385,83571407069208),(386,1067481769916973140),(388,125352849088577),(389,824258248953372773),(390,147019264522554177662047339304984873320452),(391,463925193149530172),(395,106115154387046),(401,571993440922337327),(405,12953288757),(408,6530611312989726621721),(409,21103969179240354066210739760404758534),(412,1392794),(413,8560118009301034016901),(414,1581240),(424,140203773485158),(428,32039854976030800708345908),(431,2150192940043835476612703305383940),(438,1153052362329890985),(439,91812912341014),(441,69824693149749),(442,963870384339034196),(443,89070240825411),(446,160630558854513990077229373878108516687878),(448,108312768168068),(449,109412279795844),(451,124805442584708),(453,14765236308),(454,3837377684775725506565),(461,118210990497894),(462,114912186630240),(464,4501537032622733172755),(466,6789226070776596381832),(467,125358017413317),(468,112163609419908),(469,125357748953220),(473,179226167279687),(474,179227241021511),(475,179227241136199),(476,1031442525658071142),(477,14362935495),(479,109962437927015),(481,2150163224646783453100124716187652),(484,125904685727877),(485,436899197338927172),(486,1837526928123854914),(491,974901),(495,15369216133),(497,3984965150914137309189),(501,7416487432919978786868),(502,1769972933713297474),(504,1806001730732261442),(505,1751958535203815490),(506,130307497607315),(507,144295842330118956928087767470562292736006),(508,6752319071823717629976),(509,1416263397510015100891965212185630043409727494),(510,112710814679172),(513,1153052362061512873),(514,32040076413534074370097218),(515,120407396073604),(516,34636696854548),(518,1062975419631042662),(520,1062975419899781222),(521,8043591157540055138444),(522,4990047234985534171455083548172370),(530,4021867644610805334082),(531,1062975417483559014),(536,262470491963644309505084358662),(537,14462819345579271913478),(538,14610393299268996825094),(539,17614238560733868625210678562731196422),(540,864784047455862836),(541,125909316288644),(542,8560226109437932511365),(543,810731501515186228),(545,8006792250477536354356),(546,1648378493828644910),(548,250091696365773243590698541062),(549,140199075274854),(551,14027432032),(552,10967348041037323117371441203246055428),(554,14027399264),(555,25087498400989216531152900),(557,14026940512),(558,140203102093414),(562,67793203953138271821867253692086075398),(563,83419276146178875927494674),(564,140754603163750),(565,163424709428498568361369796612),(566,9445881521097921052768),(567,140200014749840),(568,75566940541931965434445970),(570,9224290870146752553012),(575,129757741351014),(582,995384587889705057),(584,1053962173263577112),(585,3542058614219740479497),(587,16845996116),(588,117657945423937),(590,9076626847212990832787),(591,9445804950009323208909),(592,119311441666144),(593,119311441272928),(595,119310501748832),(596,9445804948359854268518),(597,129207046316134),(599,119310434631777),(602,4501537032623471943730),(604,128657491853511),(605,31435871632023757810442248),(606,1031429879932190872),(608,1148553160883396786),(611,1062977070777794662),(613,864777448977072192),(616,8781695138458540515430),(621,121510732996704),(622,121509793472608),(623,121510666272865),(624,14832336993),(625,50583239622676),(626,1107986675685179542),(628,15369314406),(630,8412611571668608532521),(633,55531511914573),(634,105563317854232),(635,6107603012),(636,7181475932),(640,140202699612256),(641,15089873537195483340806),(642,140202699579488),(644,140202699120736),(647,12953452640),(648,1144036915529629793),(650,141304291393633),(651,1148555358362189920),(652,1031407881914130456),(653,2361403943107344596998),(660,122610379333728),(661,122610379268192),(662,17282012679046653944604089284296753156),(663,15369412710),(664,99517748969572),(665,140202497990813),(666,999920078052524128),(667,1153043565163249760),(668,1153043565163184224),(670,1153042465383120992),(673,1925222),(680,140754603040870),(681,240188780772613882345525805062),(685,454896551404675113),(687,105558821044277),(696,210465826642909663278395498505),(700,9224480023530461003879),(708,269902968419188930727979065381),(709,9445881521099733614736),(710,46733271146501),(712,8449433037409784758374),(713,141304358510688),(714,14610114065644726198278),(719,17248559200),(720,495452590638030889),(728,9445881513400602271846),(729,1031448572972048517),(730,1153052362329628774),(731,140203572158566),(733,100617059221606),(738,609136625364764877852272533606),(741,1031433178601300070),(744,12952707125),(746,3800358068347996520473),(766,17249067104),(773,807172572689274221733289058323),(774,4686022498754461663263),(776,14362771575),(779,12214337590),(781,212945636025510547506212257796),(782,118210453495961),(785,1062977070777671843),(795,4686004453566807679023),(812,139650326241406),(820,1153042464376037472),(824,53332622934033),(828,9445795925764081000544),(829,1450142),(831,262470491963644302907209203716),(859,69826371108926),(860,15906611327),(866,140754603065566),(867,7674638261116592070796),(871,2048768509300564448245748093591558),(872,815249399961763924),(873,15906586708),(877,3837377677626752401433),(879,14647012050793696116740),(880,32988905807891),(881,15368618036),(883,14698307716),(886,140203705901152),(888,1153061709118423142),(890,15369535657),(892,1148538865957134493),(895,3219733),(896,9224480020230516654212),(898,3350805),(900,3252503),(902,3350807),(904,7248552027),(906,3318049),(907,31435650392684366317953041),(910,3252517),(913,3394583751818794672134),(914,89070844805204),(921,108312969625746),(923,12282405017),(925,3219773),(932,12953493673),(934,139652741963902),(935,89070240825351),(936,815204314749870105),(937,3837377653436489867269),(941,3252551),(942,1802324),(943,95668116103315),(947,1126035161941237907),(948,11476910224),(949,14499438098204019703812),(952,454892702778204165),(954,1071965574308085862),(955,8523595838),(959,1153052362329948318),(960,105563585749045),(963,127558718431365),(965,1648386740300103743),(973,101167217803411),(974,1026909785281298532),(975,89070912028804),(990,89070240825428),(1000,810737003167514676),(1032,864780198695960640),(1035,128657491853468),(1046,819744202422255670),(1071,905319193217540233),(1096,7416473913328426647685),(1097,128657491853396),(1103,463922444504834121),(1105,34088551882774),(1107,1026913084486623269),(1109,810740296265998376),(1111,14631403667),(1123,572010485097603104),(1146,572010485164548127),(1150,900820541996081253),(1151,1876149),(1159,32989040254996),(1163,15369412786),(1167,8449532113851935424645),(1169,127558718603428),(1170,127558718603445),(1173,463904850171019305),(1174,2097345),(1182,12349513892),(1190,1507509),(1192,833265447134036008),(1196,92919000891444),(1203,47834460618772),(1207,30240126828564),(1209,2576168112700570624422408457125954),(1211,8412580045369423429668),(1217,1044936280767799432),(1218,1482915),(1219,16778715311),(1227,10201096245),(1231,292766963275538441),(1232,53332018757652),(1234,140203706269911),(1237,12953510057),(1244,1482921),(1246,127558718357668),(1248,121509793628330),(1250,16778674351),(1252,6174507059),(1259,59380540940324),(1261,12148088985),(1262,140204243271902),(1263,8523710524),(1266,2089153),(1267,3984951630217771196469),(1272,828755251309977733),(1278,14698340509),(1279,382838957232390169),(1282,486445941139144740),(1283,64874877435911),(1285,59380138156092),(1288,328785314464317460),(1289,1062962223813787805),(1292,382851052867067929),(1295,436899744678412305),(1299,328785314934104084),(1309,486445391383535689),(1310,50583374045252),(1312,17047142519),(1314,16845807780),(1317,125909249663177),(1318,50583374045204),(1323,463926292795432998),(1325,752158315597078536),(1327,414377898519330836),(1330,67626139820052),(1331,46733808017427),(1332,53332018872340),(1333,633895425966095133300089233584),(1337,1062946280425365637),(1339,30240126844950),(1341,1482916),(1346,797228950245154852),(1353,14765236369),(1359,129753714761861),(1364,8523579452),(1368,531472590490353686),(1369,67626139820100),(1370,50583239688252),(1372,129208187396260),(1374,32989040255012),(1377,17114259626),(1382,828762947018973320),(1384,905320292393558156),(1389,12148162693),(1390,14832853170),(1394,140754603131115),(1395,140753461944465),(1399,436899745752399889),(1402,463904850171043881),(1406,10671595660),(1408,1925298),(1411,118759605084183),(1413,1053962173263970376),(1415,1925303),(1427,100616656674969),(1428,3984965149811403948052),(1430,3837377668281373466665),(1432,8523710556),(1434,35737685082132),(1436,486444290798067748),(1438,12953395353),(1439,64877494984711),(1451,8560320698774136848516),(1461,1053962173263904832),(1462,1053962173263806516),(1466,436871705521192977),(1472,463926292661215268),(1475,1053962173263822902),(1481,1677885447),(1486,1053962173263708200),(1487,12349513861),(1503,900805694293991495),(1505,3837233542096906035205),(1515,2147688455),(1527,486445941138989091),(1528,3984965149811403989012),(1530,100067638698036),(1537,468400752277348360),(1540,3837377657284981891077),(1543,247607957051727731906119254020),(1545,140750441865397),(1549,100063477383175),(1550,6174711875),(1552,31433584114150981452881941),(1557,292766963879583761),(1561,752698978318211617057430175752),(1564,454914145604149308),(1571,69825498619964),(1576,67076987985997),(1577,328785314866995220),(1579,486447590608248900),(1589,67076719550524),(1592,572010484829167641),(1594,15369437365),(1596,3984965149814021595204),(1599,572024230268117079),(1600,572024229194113079),(1601,69825297129527),(1605,14499438109751106387972),(1612,135252279746710),(1615,16778502291),(1616,2048163),(1618,8707854107422362206348),(1621,160627567726412864958653021312499385942020),(1623,436884902009823263),(1625,3726625139097782788121),(1638,531476438915391558),(1642,1067461420562292834),(1644,118209782194323),(1648,10256632915856673923093),(1653,120958359937076),(1656,59380608049219),(1657,486445941139406916),(1658,3984965149811873849380),(1660,125357748199465),(1665,14462634679850527547410),(1668,6510305340),(1681,1053962173935091798),(1699,112711284588701),(1704,3837377668281373466660),(1705,120960910074003),(1713,7181475900),(1714,454892702174224403),(1715,59379802611732),(1716,3984965149813551734804),(1721,7674638252319962136709),(1725,12953493657),(1726,454916894383218748),(1727,7084364974254185283648),(1731,864791745782644800),(1742,9408663734191557648528),(1751,436900845800652817),(1753,999917328065290387),(1757,454910297112125460),(1760,936842741811388549),(1762,1144042962843959422),(1768,6107603004),(1769,46733271146515),(1773,117655663714311),(1774,463901001746030614),(1778,119988322805682997972582406),(1785,137453651771549),(1786,14698299549),(1788,486444290798067732),(1793,436871705521209361),(1794,12349513765),(1795,224854423347252),(1797,6789217030038277103708),(1798,572024230804963375),(1799,55617265910073566033616981),(1800,50583239335955),(1801,3837377677625947004933),(1804,38387195193896963911598121),(1812,864791188107345973),(1816,4353823461296977666073),(1817,125355600715860),(1820,121508920295477),(1823,105558753910837),(1824,16778698922),(1825,531481937547378695),(1827,531454995149824019),(1831,11074248851),(1836,1053967671761666148),(1837,125357748199527),(1839,1062975421309026437),(1843,17114046611),(1854,15235195044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479550 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66c1658279022d 0x19842a0838d0472 0x45e2d2869d0d32 0x45c41181511015) (w 0x1e9c47f881f0612 0x20244ed8807101e 0x143f380eb067e 0x208a075c027101a)) (q (w 0x19840978347134a 0x45e01785f10b4a 0x139c2828c831045 0x45c4ed8806827f) (w 0x143f384a3027e 0x202a08bc027101a 0x143f381170e6e 0x45e4048027101a))) (q (q (w 0x5bc26b868500d5 0x2ac435386a11ba2 0x203c4098bbf113e 0x203400980eb0cc2) (w 0x1cdc3f3406b804e 0x2024013880d000a 0x207c70289d6827f 0x546075880918ea)) (q (w 0x1a7c26485fd01ad 0x143f384a701d6 0x19fa06bc027101a 0x1a1434d8a65055e) (w 0x204c1ca80d70d0e 0x28ec2b183e317de 0x198440787a70a82 0x14c40f885a501d6)))) (q (q (q (w 0xb0c0a88321100e 0x202c07e88231012 0x1f9c08b881b027e 0x35e013880d000a) (w 0x1e4c017878b1255 0x544063880682a3 0x135c31e868507da 0x1ac35386a11ba2)) (q (w 0x4fc40580fd01ae 0x203c08b881b008a 0x9c40680050fce 0x1cdc40440d781d6) (w 0xc8413f880681fb 0x245c40f859d1c16 0x1a1c6b38479004a 0x3f440581130c76))) (q (q (w 0x202406b84d30586 0x1f9c330880f0f4e 0x3ac013880d000a 0x1ac02280c6804b) (w 0x143f381010902 0x201c38486611416 0xb7407481bf0322 0xb9c06c871d1bca)) (q (w 0x203c6e986a709ae 0x1a8431e82db0f4e 0x9c406833f01d6 0x81403540d7804a) (w 0xb2418d80371b3a 0x379440380d71016 0x135c31e82e705b6 0x208c6e986a70d42))))) (q (q (q (q (w 0x9419f80131416 0x1f9c40787a701d6 0x96013880d000a 0x9e0d782b705b5) (w 0x19e2035c3151599 0x1a7452f40d7854a 0x3ae07389ff17e2 0x3f631e82d50d45)) (q (w 0x3f208bc32b0f01 0xb6c1708d5108ee 0x86440f88a7022e 0x208c2fe81e681fb) (w 0x31ac14d880d0026 0x202c0d3863d022e 0x131a09fc025056a 0x1f9c50c83890bd6))) (q (q (w 0x9400f8643027e 0x4fc08b82da827f 0x7e409b8822827f 0x45c2e8880d0026) (w 0x546012880f0f4e 0x7c09f81ad1245 0x3f601280fd008e 0x208c22a85fd0b61)) (q (w 0x2034340801318d6 0x45c2f585d102a2 0x16ac2d7881f1026 0x14ba07ec02501fa) (w 0x1402c413f804a 0x113c3bf40598b56 0x1a3c40b85090bda 0x1dc23485510d8a)))) (q (q (q (w 0x2b9c40b41518bfa 0x17f4378858b0a02 0x1a442a18077058a 0x1dc16284c08323) (w 0x9418488230586 0x3f4404880d027e 0x65401983aa8337 0x1f4314842d04de)) (q (w 0xce2f682ab08a6 0xcdc19a81770ed1 0x66c40b803313ba 0x1a44161819109c2) (w 0x208c16280770a86 0x94406813f0612 0x204a019c0fd1012 0x4cc14b87e70892))) (q (q (w 0x864012880f0f4e 0x1f9a099c2a909a6 0xe3c2248141063e 0x134c2d5880f0f4e) (w 0x183470384648283 0x208c341865f1552 0xd5c40787a70266 0x2024019814109a6)) (q (w 0x544411413381fa 0xcc099816a8283 0xcc09f881e8067 0xbbc019c0fd1012) (w 0xab41ab81051012 0x1e7a07ec033100e 0xa9419d81cf0f36 0xc8401282610896)))))) (q (q (q (q (q (w 0x3f440680050fce 0x49c4118033100e 0x502019c0fd101a 0x202408b801303f2) (w 0x1e9c07e880d0066 0x5a2012c025101e 0x17ac23f40338542 0x96012881881fb)) (q (w 0x22bc152807d04dd 0x9240a7814b015e 0x1f61688335066e 0x6d41be8c2b0465) (w 0x3b46ee8343035e 0x19844878abd03e2 0x16540f141178b4a 0x3460688174824f))) (q (q (w 0x167422d80770c59 0x167403b41338b36 0x82c15388e4827f 0xb0c1e08adb0446) (w 0x21c452080250146 0x237400288050e6e 0x136c1788dc48283 0x52e012874d09ba)) (q (w 0x19620a0c8ef0282 0x221c1358805063e 0x6e416641418282 0x186269806108f2) (w 0x50445d838f0296 0x89441f88ef0b56 0x23fc46e87e31152 0x52e2d58b2c8283)))) (q (q (q (w 0x1d34264872311b9 0x2cc45487e3004a 0x7fa059c14110b2 0x308453b4141838e) (w 0x53e0d781e912de 0x2ca0a8c43d05d1 0x11540ea416988da 0x20a4002883482ef)) (q (w 0x8c472780248323 0xcfc441419b94f6 0x1960328828835f 0x104a0dac3d717e9) (w 0x20448f41bf8492 0xa940e882648103 0xb0c57e8413038f 0x57c0aa84bf065e))) (q (q (w 0x9f435b41d580fe 0x154c70685f70c72 0x1abc57a41e39836 0x60b2800103c6) (w 0x7e20b2ce391085 0xb443de41e3867e 0x56a0f3c2cf03aa 0xb0c3e881e706ae)) (q (w 0x56e16781d505a2 0x1f443a7837703c5 0x56c40882c30f7a 0x79e16881d5059e) (w 0x1b0c2848a930435 0x193432981e70bfa 0x204419f87230992 0x1f443a7837713ca))))) (q (q (q (q (w 0xb440ea87bd0586 0xdcc40841e7859e 0x1ef40f380b302b6 0xb3c16881d50fa2) (w 0x126443f415b8586 0x79e0be887683ab 0x81c5ce8383018d 0x31e00b800d002a)) (q (w 0x7ee2ce85a51075 0x7fe441830911b1 0x4f40d480f300a1 0x1461d88a570b52) (w 0x3ce42a8d691091 0x397a09ec24b0bb1 0x1a0c63f41a98746 0x85e0428ca4840b))) (q (q (w 0xb0c15185c505d1 0x327c0a887008437 0x113410d864f05ca 0xa8c0128df51cb2) (w 0xc47082c30956 0x54600184ed10da 0x94609812b04a5 0x136c012412b8b3e)) (q (w 0x87e4fe80248437 0x1b9a10bc39f042d 0x11c34a8df30352 0x85c5b580250bd6) (w 0x150c0b285eb004a 0x85e06a85d88353 0x92016c59f0059 0x169409b422182be)))) (q (q (q (w 0x124c25d42238d22 0xa2c14981d706ce 0xd141a180e11bca 0x88c07682dd157a) (w 0x6bc00281e30166 0x1f6c450888303fe 0x2ca070c5d1056a 0x267c09641af8a0a)) (q (w 0x38c08884510b2a 0x9745038b3501ba 0xad419f82db0366 0x78e1eb88a30686) (w 0xf5c0f1825b1131 0x17f401481a283c7 0x1a440588d47026e 0xd8c08882770516))) (q (q (w 0x48444c883706ce 0xb6c0d681e301f2 0x2cd406e8a0704ba 0x47c19f83d70ab6) (w 0x12d42024029856a 0x1a8c35085df0ab2 0x122c15f40dd9ac6 0x2440498e430a2e)) (q (w 0x96401d803f0112 0x6dc1eb85df0aba 0x11bc43041218366 0x17f40bb81330052) (w 0x167409f86ed0a2e 0x101420b85630b52 0x1a1c05981210d4e 0x1a0431c863b0d06))))))) (q (q (q (q (q (q (w 0x1416d877101ba 0xcfc1eb8d630dc2 0x18ac2278b9c8053 0x1dc0478ae50dda) (w 0x1aa42fe80b9058a 0x6dc2ed82b51ac6 0x23e19f863d0d42 0xc8c3bb81270869)) (q (w 0x12c4259808f0166 0xb5c5c9811104b2 0x358c37081b70376 0x18f435089c9056e) (w 0x14430d408f867e 0x167405a8175025a 0x1e542ca844506ce 0x1b84002811108a2))) (q (q (w 0xcfc19182e101c6 0x354c100405187ae 0x1443d582a50146 0x14601285db023e) (w 0x2d601c803d0451 0x14461585ab08a2 0xc8c3bb86b10696 0xcfc17080e30d42)) (q (w 0x150c103405187ae 0x1dc376862b089e 0x14405981630bfa 0x23c20284b10966) (w 0x1a8426485db0bbe 0x190415b82b51392 0x358c002811f0c7a 0xa40124051867e)))) (q (q (q (w 0xa608f899700a2 0xcfc0c38bd70571 0xa600288950052 0x213a028c5fd0165) (w 0x245c046408f8ea2 0x2dc2fe80b3011e 0x224a047c84f0586 0x2c3c6fa81fd02ba)) (q (w 0x1a8c26480250592 0x145404740b98d06 0xd1c076808f816e 0x1f3c1ab80b910ce) (w 0x1b8a05cc6a9112a 0x1aa404740dd867e 0x37405c408f86ae 0x234014808e8173))) (q (q (w 0x46a046c0b911b2 0xcdc3de84df028a 0x1a441618e6715ba 0x94047c0a30716) (w 0x213c04680b30bfa 0xa646c8029016e 0x1a44f883a50f79 0x82402f849d013e)) (q (w 0x2af202fc2c50636 0x260c0d6884f1c7e 0xd5c15282610486 0x234059805f10ce) (w 0x36414a81d680d3 0x1f3c1ab8e3f157a 0x27e04680b3112a 0x17c43380cb12b2))))) (q (q (q (q (w 0x1ef205cc08d0166 0x1a403180b90896 0xdba034c08d0166 0x744487823d019a) (w 0x27c3de8e3f00c6 0xd5c15282610896 0x234059805f10ce 0x23640348321109e)) (q (w 0x27a05cc0290ff6 0xc8442780b90196 0x2cc02f886700d2 0xa43fd88d9011a) (w 0x2cc733802480bf 0x9204fc08d00d3 0x335401a40b98146 0x18c0e8807f14e6))) (q (q (w 0xa9401280a30f7a 0x17c2ce8541013e 0x17e46c80290ff6 0x2dc2fe808f109d) (w 0xb840b082da811f 0x1ef40db801b1c7e 0xd5c73380a3011e 0x23405988950f9e)) (q (w 0x17c41a88d90052 0x1a44059401b804a 0x11fa02fc08d0053 0x6c11381ad0bd2) (w 0x7c07d8628811f 0x27e00d828f0bd6 0x23405981e504ad 0x16bc04f808f0036)))) (q (q (q (w 0x1de03b80b2811f 0x1be4012409f811a 0x37435388930992 0xeec0c685db0bc6) (w 0x27c047845d003e 0x6c023808d0166 0x13a441a408f9162 0xc12047c01b011e)) (q (w 0x27e0ce840d1572 0xfd420885b71125 0x27c0ef81cb0f7a 0x72c3b38732813f) (w 0x17ac07e809f098e 0x11c04680b3058a 0x6c047819d00be 0x2040618a1280bf))) (q (q (w 0x399c44987bd0bde 0x28c6f98b0108de 0x20473381c28103 0x37408b40818146) (w 0x17c00d88950f9e 0xb24348808080bf 0x6c04680b3004a 0x23e0c982688103)) (q (w 0x28c7338a730f79 0x17c41a85eb054a 0x219c00d808d0166 0x17e012884f0102) (w 0x6e02f88ff0035 0x281c17b82750311 0x20941fc884080bf 0x140c4829103f2)))))) (q (q (q (q (q (w 0xb6c2c481728103 0x20401f87af1562 0x604383805f19c2 0x10641b1836107da) (w 0x18f434284e306f2 0x1a8c6848a0b156a 0x109201fc4d3000a 0x2ad420c87af00b2)) (q (w 0x342435186851416 0x209400d84d3183a 0x6c00287eb0012 0x140c50f80c480b3) (w 0x21046578343086e 0xf3401f87af00b2 0x34245058ab50832 0x134c3518685183a))) (q (q (w 0x30740fc40598036 0x281c1aa405f89a6 0x16402f80910126 0x106401f83ed0e8e) (w 0x282c55a89c90d0a 0x307400986a31a12 0xa0a01fc01b09a6 0x31405880af0492)) (q (w 0x35cc12a803480b3 0xff4561842300ba 0x2bc059884119d6 0x9c41a483430ebe) (w 0x5c40428afd00b2 0x149c2908b6d0882 0x1ebc1ad8df51602 0x143f580a302b6)))) (q (q (q (w 0x7d46b940598036 0x554057867b0292 0x214202fc07f15fa 0x94065820b08ce) (w 0x9c402f40818fd6 0x1c1404087d10fd6 0x142698c1d079a 0x94051833f0036)) (q (w 0x35cc057408d807e 0xa3c0598691138a 0x149c1b288f50882 0x2bbc0ad8503018a) (w 0x2340af409180fe 0x1f4403f8afd0122 0xf3438280590102 0x28c3d784d3183a))) (q (q (w 0x6c002833f0fd6 0x9202cc03f004a 0x134c279885507be 0x23601f833f0036) (w 0x1a0c30684ef05f1 0x20442880b30dfe 0x94269820b1cce 0x2152040c7eb0f5e)) (q (w 0x24626984f90792 0x2bf40df805f19d5 0x1c442ed8a9f00fe 0x2bf404880590962) (w 0x2043e8807f011a 0xcfc01287eb0146 0xfe00d8005007e 0x11d401a841f1b81))))) (q (q (q (q (w 0x14cc3e8807b00ba 0xb2423786910146 0xe240128cd91586 0x18440cb80b308f2) (w 0x18d41eb865f036a 0x6c00284d3007e 0xf453b87b2807f 0x56c012403b8076)) (q (w 0x17e002801a80b3 0xeea040c5010165 0x23601b85cb0902 0x6a048c01b10f9) (w 0xc2400d40138026 0x28e2de80d2813f 0xa12058c33f1579 0x1a0c35940c3854a))) (q (q (w 0x34e0ce820e818b 0x12a206ec4610795 0x135c27940ed808e 0x3f61bf830e81f7) (w 0x1e02088c34d0c6d 0x19b414641178996 0x19e5c980668237 0x4ba090cc1d0785)) (q (w 0x183417c41278cde 0x3de59f80f6825b 0x2ca097c6770165 0x1a3405941338cea) (w 0x4fe34780b2826f 0x2ca0adc2c50165 0x17fc059415d8d9a 0x58630280b282bf)))) (q (q (q (w 0x2ca0b1c3510165 0x142405941718b26 0x5d636280b282e7 0x2ca0bbc6c10165) (w 0x1afc05941818d86 0x10e35480428167 0x14520c3c6a90a21 0x51c01241898d52)) (q (w 0x5160a28024828f 0x920a9c1530049 0x21401241498292 0x1fe03f8024810b) (w 0x9203dc07b0049 0x564012419789ba 0x55e0ab802482b3 0x1892012c1550049))) (q (q (w 0x5da0aac05100ee 0x17943bf419d82c2 0x6bc0f5887e8347 0x5ee0a2817a8377) (w 0xebc1cd8e3110fd 0x70e0148336837f 0x3220d5c64f0355 0x102403340c980f6)) (q (w 0x19fa033c2331146 0xb8416d80e9056e 0x7460a382fe81d3 0x75e07383f714bd) (w 0x61a0f1c1471021 0x2ca0bcc49b02f2 0x6540e6418789ce 0x7ae03d8220839b)))))))) (q (q (q (q (q (q (q (w 0x16ec0bd81f5815e 0x2ac407780f910b6 0x139c29a84a110fe 0x1a0c55489730992) (w 0x65422a83b502aa 0x37446b182b10eb6 0x24443b887303ee 0x21fc1c481e081f3)) (q (w 0x3e431986630ace 0x1dc3ba40f990ee 0x9340d58ca082ab 0x5740ad817682f7) (w 0x2720d5c02900ee 0x193c09f81370972 0x4dc72c41f782b6 0x81c5b541f9827e))) (q (q (w 0x2cc295840283fb 0x1da100c26102b6 0x86c0fe42099662 0x822105c5d30852) (w 0x2e72104c5db0992 0x82410d8b87005e 0x8262e985f10852 0x25341058321062a)) (q (w 0xc7418882088417 0x59a104c94d0416 0x12e400b8015070e 0x4bc0bb420b801a) (w 0x6bc09980b2841f 0x88e10d86d28167 0x8962ed84c918f2 0x88e112838f0445)))) (q (q (q (w 0x89609f81371615 0x88c214821b1615 0x80441742238bca 0x16a467c807703ee) (w 0x10a4111859b1cb6 0x179472c420180a2 0x88e028842902d2 0x88c44f84e702e9)) (q (w 0x22dc02880b311c2 0x10a410081f911b2 0x174c10d8e5883f3 0x17ac214820103f2) (w 0x8060d7817483f3 0xe041f0852902e9 0x67c25c8017002a 0x14421485e30b7a))) (q (q (w 0x7f20cfc1f908aa 0x18b41f082a9094e 0x341c084b908aa 0x62111c017002a) (w 0x293433f80cd0306 0x13e400783950d0e 0x6e45b685630d3e 0x129c4eb81b70362)) (q (w 0x1d3c2ed84c903fa 0x3400a801706ee 0x2e741b885410852 0x166c31081950b86) (w 0x1442148e590446 0x17940cf81f908aa 0x3e0b98174801b 0x10a400685e51a45))))) (q (q (q (q (w 0x3602882010436 0x129c449820700e5 0x1442148a6b16da 0x174c30781f908aa) (w 0x86c00682090c2a 0x5602f8302801b 0x562006c6b90019 0x1fc1104183828e)) (q (w 0x1dc0ae8176833f 0x107c015826e83f3 0xeea015c0790852 0x59a03cc09d0166) (w 0x56c0b18137042e 0xb4416787d082c7 0x122403b818682cf 0x19342b1835f0a82))) (q (q (w 0x18341fd41878ca6 0x322c38681008403 0x32aa080c7590ec2 0xecc2c286410a92) (w 0x7c4157801d0202 0x5140ac401d8b4a 0x51419b4101853e 0x85e01489c48413)) (q (w 0xe9a111c0290411 0x76c02e80350056 0x88456881470f3a 0x19ec057807b004a) (w 0xb0c10b8ca10446 0xd5c0ff81c10052 0xcdc0a280ae806b 0x7060a3802480bb)))) (q (q (q (w 0x882113c07f0f39 0xb0c10b4231810a 0x17c401780768487 0x13342758200848b) (w 0x12401742018d06 0x94e0b588828497 0x44428d4255806a 0x29a417184568223)) (q (w 0x444115425796ea 0x2f4601425988d6 0x39438b8527181e 0x13c07888d909a6) (w 0x1f6c5ba81851c06 0xc7441d82d31142 0x2534188886d04aa 0x4e205ec0351106))) (q (q (w 0x95c12c846b0246 0x8c4d088d881cb 0x4440258bc3045a 0x20ec060817f017a) (w 0x21b43328255063a 0xd44a688830622 0x3844072404b8fb6 0xb4c3ed86a311b2)) (q (w 0x12c0bf86830cca 0x95406088a1017a 0xc44436831d1076 0x12e01a8883129a) (w 0x95402584d311b1 0x238409588d88097 0x199445087db005a 0x21b441d85af19f2)))))) (q (q (q (q (q (w 0xc7402581fb0622 0xb601a8883129a 0x20ec67c859b02a1 0xb418e804b03f6) (w 0x220c4a6831110da 0xd444180c1006a 0xb46bd8800805b 0xce2016c0351106)) (q (w 0xd60a4815704be 0x71a025c45b0d8d 0x22bc128879d00fe 0x2f610d81971cb2) (w 0x5641108147044d 0x2c3c070886c8183 0x65c05e8e591076 0xa465080c10436))) (q (q (w 0x6c0ff802d10aa 0x123200dc25306ae 0x137c4e0802b049a 0x8840128149028e) (w 0x174442a402b80f6 0x2f644188d9005a 0x137c05782491381 0x137a060c149028a)) (q (w 0xcdc215807f0dce 0xfc00d40e1804a 0x67200dc0bd005a 0x157c048402d8052) (w 0xe543438358817b 0x396679869f09f2 0xbac08381c91021 0xc54097806d173e)))) (q (q (q (w 0x56c522817680db 0x3c659c8a3b035a 0x18fc231838d0595 0x3c612280f0820f) (w 0xc5417581ad1671 0x3c602880f110b6 0x14dc09d81af0239 0x2dac09f81688223)) (q (w 0x3fc2b3853f02c6 0xbb402888290b56 0x6e411c82ca823b 0x128c1dd811d0ab2) (w 0x21403f80750222 0x1a5c110815900f6 0x199408384790992 0x16ac43987b705da))) (q (q (w 0x21dc1c780511052 0x1ec03a41118bb6 0x2044264806b0442 0xbac43f81c9147a) (w 0x216c18a8083173e 0x21dc1c780f10222 0x9143bf406b9052 0x6442d800d02e6)) (q (w 0x129c22a806d0a7a 0x210c048805100d6 0x1ae414801b017a 0x1b6111821703e9) (w 0x1d61218223015d 0x2122041c0291941 0x11c205ec0b11672 0x14fc06580cd030e))))) (q (q (q (q (w 0x14b40ad816910a2 0x2cc62b856301f6 0x3cc014838f1476 0x6dc0dc87af1092) (w 0x9146788bef017a 0x14400d85ab0cca 0x21844f38a04817b 0xa410740cb9082)) (q (w 0x275c03b80cb019b 0x3c603b80cc8197 0x6dc42488411476 0x6c2d580bd0196) (w 0x84405040bd80a2 0x3284016853f0166 0x3fc2b3815b0052 0x1440588849071e))) (q (q (w 0x2862d5824505da 0xb6411c86970241 0x6c442287af1092 0x6dc2b085590372) (w 0x177c2ee86650142 0x52c23b89c88143 0x32e19f82db05c2 0x21244208b8101e1)) (q (w 0x432078c0510196 0x1a5c3228611035e 0x4846dd80cf0992 0x1ebc42481070a5a) (w 0x15640dc81b1108a 0x28407881b70ac2 0x16ac05e85dd0bbe 0x82a050c0510036)))) (q (q (q (w 0x1d4108816915ce 0xa465080cd0a86 0x56c02882c30486 0x3364eb80bd80ee) (w 0x7b422d82ab0c5d 0x14416180bd00ea 0x334078c5db019f 0x18b2066c0a10036)) (q (w 0x1d40f6845b0556 0x91402882c3017a 0x218451d80bc81e7 0xc54078801b01e6) (w 0x28406681ad05d6 0x217c06480ae8143 0x5cc33d877f02c2 0x115429e8019001a))) (q (q (w 0x1ac02880a1094e 0xfcc38c81bc8143 0x315c01185450d9e 0x16a46fc856b0ac6) (w 0x299c06c4023871e 0x20ac45588251aa2 0x177415880cf0f56 0x3ec27b80230bb6)) (q (w 0x6c41785a9071e 0x2843d5882b00d6 0x31c0af877e817b 0x5cc0408197001a) (w 0x14422a80190a7a 0x28405e8019894e 0x1a9a035c09100d6 0x7ac03a40a181ca))))))) (q (q (q (q (q (q (w 0x1b6c04840bd8586 0x1fbc00d85ab036e 0x3c3bf40c780d6 0x28f41c7887708aa) (w 0x4dc0af80b310fe 0x86c0cb800d03fa 0x24405e80510992 0x1ac00d80c71086)) (q (w 0x115400781a2818f 0x126451e838f02fa 0x81c09b815f0166 0x144264821b032e) (w 0x2ce0db80ca801f 0x3c05980bd0fd5 0x85c057400f800a 0x31c00780908167))) (q (q (w 0x1fa2007c06b0036 0x3c03580bd8322 0x1ae2f6842c801f 0x17b45b580810a71) (w 0x59404540c78bca 0x32e4a882ea8193 0x31e427b84d70045 0x1d2011c38f0b52)) (q (w 0x37c23e40758586 0x9bc03d8074819b 0x21cc3db80230bb6 0x33e0488219039e) (w 0x115406b800d018d 0xa9406480cf10ee 0x16d2063c00f0036 0x14406340cf80ee)))) (q (q (q (w 0x4cc0148180818f 0x135c17340df835e 0x33d435386a101b2 0x2c206ccdd319e2) (w 0x21a444c80e58212 0x218444480e481e3 0x35c06780f10236 0x374406c85db0bbe)) (q (w 0xcfc01d8dd31ac6 0xa9403d804a81af 0x2ce11180b28097 0x1fc05781450049) (w 0x2cc3268167005a 0xb64ed804b01ae 0x19a411281691615 0x33c00685e50bda))) (q (q (w 0x36016859d0b52 0x176c067811b021d 0x552016c03701b2 0xeec016859d11fa) (w 0x2419f8ddb0032 0xdc331821913b6 0x42a004c091001a 0x2c46e98d631ba2)) (q (w 0x176c011400d867e 0x1ec06d826f02fa 0x73c10c82a500ea 0x1fb407d800d0fd6) (w 0x24400287f10f46 0x3a40d9867e801b 0x135c6e9858d1ac6 0x1fac19f8723099e))))) (q (q (q (q (w 0x6600287a30fe2 0xc1c31685f103b1 0x46c0be85c308aa 0xb04189830b0342) (w 0x4bc33182a50032 0x243d18499001a 0x260288091000a 0x31c004805101bd)) (q (w 0x3902004c01b001e 0x5c4496400d8052 0xfc03240098012 0xaa00cc009001f) (w 0x24011c0750556 0x41442140198032 0x73c065402d854a 0x1fbc0488219005a))) (q (q (w 0x2546bf82e8806f 0x2842ed826f00fe 0x210c0e784d310e6 0x12e04882a5020a) (w 0x19940df8e7d0139 0x216c0ad807710ee 0x166c185859d0b52 0x41442181cf0096)) (q (w 0x6c00c8091054a 0xc34594404b8012 0x1a5c101407599ea 0x12c01b40958d3a) (w 0x383c04840198032 0x8e011803e806f 0x1fc05982c91059 0x12e041826f00f6)))) (q (q (q (w 0x2600c80230011 0x2200cc2d103a1 0x26004815d125a 0x2aa011c15d1259) (w 0x1ee0db85ab01fe 0x18203ac0e300e9 0x1ab417b4061871e 0xa2402140a18c8a)) (q (w 0x31e0bc84948157 0x149c2ed84410131 0x26626980091662 0x312065c1050871) (w 0xfb41b684330be2 0x176c2ee81850402 0x6c598809901f6 0x26626980090cbe))) (q (q (w 0xdb413385d70085 0x71401b80a90bb6 0x216c0d083130616 0x21cc00d88770132) (w 0x32c27a81890f6e 0x73c004809f054a 0x2667038300806f 0xe3c6be80a981ba)) (q (w 0xa940828843006e 0x6c04f882910e6 0xde26980090d06 0x1ebc04cc2010131) (w 0x3ec62386830cbe 0x30740048b310bba 0x17443a4801b09a6 0x316004809f006e)))))) (q (q (q (q (q (w 0xe3c61c8c1d0151 0x6c04f85d1018a 0xdc26980090d06 0x4140cd88248153) (w 0x27c01b82a90152 0x2cf404840378012 0x78a054c037106a 0x316110815900fe)) (q (w 0xaec0f480a11999 0x1d6c36f83b50a8a 0x117c004865f0036 0x2432f875b0c16) (w 0x27c4dc88288143 0x412065c16b0012 0x210c41480cf854a 0x24065809f02d6))) (q (q (w 0x15409a82d88197 0xd04050873e81af 0x15840f080f910fe 0x21dc65985db0712) (w 0x16ac70980fb01ae 0x32c43987b709ea 0x5ac004809f0036 0x41c066852c8143)) (q (w 0x282066c5ab1c26 0x3342b0838f0496 0x21cc3db84f501f6 0x24065809f02d6) (w 0x2a140bd40a18036 0x35e16181c90426 0x65c10d8b0f03f9 0x28442d80d7018a)))) (q (q (q (w 0x176c2b080eb1086 0x13d42d580fb019a 0x27c0b588730f6e 0x28600d80090196) (w 0x1a4c0fe808500d5 0x13240628ca10d2a 0x21dc22a80a11662 0x3ec0668389071e)) (q (w 0x21cc00d80cb09ea 0x2404f816b0f6e 0x14b41d0847c80d7 0x6e42ac8561020e) (w 0x76c44840a18b56 0x20440a988770712 0x74417f8b8112ee 0x65c10d8b6b0a86))) (q (q (w 0x16ac05080d7018a 0x32c62887b710e6 0x6c2ed86830cbe 0x27c42182c300d6) (w 0x5ac2af816b0012 0x22a035c009013e 0x27c0358b310992 0x1c92035c00902d6)) (q (w 0x22e110815900fe 0x24f4042836904c9 0x7241268ca1092e 0x28605b884f0122) (w 0x5ac04840b78116 0x19c40c5406b80d6 0xfc438a84eb118e 0x2404f87410e86))))) (q (q (q (q (w 0x27c1a0806b09a6 0x1a8c59885df0bba 0x1a0c269860d183a 0x1ac004865f0036) (w 0xde01b806a8197 0x32a066c4eb0259 0x18404c40cb8ba2 0x1a0c351809f03ae)) (q (w 0x16ac59885df0bba 0x6c004865f183a 0x18601b806b09a6 0x158439780dd07d9) (w 0x22404982291866 0x32c0308039007a 0x2cc42ef85dd013e 0x2401b8c1d0b56))) (q (q (w 0x19403584d30036 0x864004809f00d6 0x21424b4037806e 0xdc06080e1004a) (w 0x5a012c06b0056 0x56404580850292 0xaa42a180250442 0x3341f84039806e)) (q (w 0xd042ef87410e76 0x6c3518b3109f2 0x24341806b0cbe 0x21c4c28010807b) (w 0x2a2008c0370ff6 0x219c008884f00f6 0xe400d806b006e 0x1fec14d80370ff6)))) (q (q (q (w 0xdc3ae4011806e 0x132401b80b680c3 0x1abc093403d807a 0x146c12084af09ce) (w 0x16842ea83c10bee 0x16ac01c81f1048e 0x23543e783570036 0x1ac004817f0006)) (q (w 0xe601b8011023e 0x20d4150802500c1 0x9601b88670072 0x2cc427c85df0135) (w 0x6c004806b0d06 0x1a7406882b08073 0xdc00d85dd012a 0x135426680090d06))) (q (q (w 0x1d45f8406180d6 0x6dc05a84cd00c2 0x18600d85ab00d6 0x10c460482750ea5) (w 0x1c5c01c85df0666 0x18434f84f90c1a 0x1864d580248073 0xdc3e783570079)) (q (w 0x6dc6b28038807b 0x18441a8e33007a 0xd5c01b86830f9e 0x197c00d802505da) (w 0x2254008806b0012 0x2601b8091006e 0x22008c04d079d 0x14bc004401b8aaa))))))))) (q (q (q (q (q (q (q (w 0xde47f8008804b 0x2201cc4bd0011 0x1704004403d89d2 0x1ae1cf800880c3) (w 0x2203ac5bf0011 0x2494004407b8bd6 0x2262a68008810f 0x22049c54f0011)) (q (w 0x15d400440958aee 0x26e2b780088133 0x2204fc56d0011 0x16f400440a98746) (w 0x2de2b98008816b 0x1092060c9bd0011 0x292c00440cb8036 0x3461278008819b))) (q (q (w 0x2206bc7870011 0x188c00440d996ae 0x37655c800881b7 0x22071c5190011) (w 0x1bd400440e5831a 0x30e061800881d3 0x2200fc01f0011 0x103400440eb8772)) (q (w 0x11e023800881e3 0x22079c4270011 0x9b400440f98b66 0x3fe2c8800881f7) (w 0x872083c1430011 0x34c004401b8036 0x4260a6800881a7 0x22085c49f0011)))) (q (q (q (w 0x3b4004410d8396 0x43e092800881db 0x22088c2370011 0xcc004411b83ba) (w 0x4760e980088067 0x22090c1df0011 0xb1c00441238282 0x2360468008824b)) (q (w 0x22093c1a90011 0x10ec00440a38146 0x42603b81088013 0x7c0fc80ed03ed) (w 0x3b60d3815d00ee 0x3c2079c11d01e5 0x11c0ca839b0b8a 0x7c07240f18546))) (q (q (w 0x47403e40e5808e 0x83401880a5080e 0x474150811104de 0x354154826680fb) (w 0x6541cd80eb0b8a 0x83413740a5808e 0xffc07240c18182 0xa8c34a807d014a)) (q (w 0x15c2e8837480fb 0x1f603d807d00af 0xcf2052c0f301e1 0x134c44940eb8652) (w 0x176c2f685e51662 0x4340e083fc81e3 0x39406b80c1010a 0x15c052801f0552))))) (q (q (q (q (w 0x26202bc07d01e2 0xdc02b407d8702 0x44c2ed80f280af 0x24401f80650d06) (w 0x15e02b8025014b 0x1ac04a40e58356 0x134c559811281e3 0x2dc04d83890bb6)) (q (w 0x194130811d01e7 0x39401f8091008e 0x24402380f28223 0x4440728261039e) (w 0x3606a800c81cb 0x11c03b801f014d 0x44402b800d02b6 0x524070400d81ca))) (q (q (w 0x43406c40578d2a 0x4e19f801281ab 0x1e206cc43f1085 0x56c023807700a2) (w 0x14408581f680f3 0x1e603c804700ee 0x1154154807b0c5d 0x65400680e18b3e)) (q (w 0x86c0cb8b6c81cb 0x320427385350217 0x110c34184550a86 0x322088c8431082) (w 0x394088812b8026 0xe4400840e5801a 0x35602380d48023 0x18a2088c00d02d5)))) (q (q (q (w 0xebc2208107053a 0xe44026801107a6 0x340a008c07b003e 0xbd415e8c8b02de) (w 0xa8c05381e505ee 0x1ebc422804710a2 0x41c32389c4809b 0x13424083bb013a)) (q (w 0x320435985f10022 0x16bc02c801f00f6 0x209400283470d06 0x11c42188411092) (w 0x4440958091036a 0x732002c03d01ca 0x4603b805100f6 0x224a01ec01f00f1))) (q (q (w 0x13610d819700e6 0x14008c0110079 0x1ec0604005801a 0xf600f82a9001b) (w 0xdaa002c0250009 0x87c00240598202 0x1ac2f6809e80e7 0x6540238b0f1126)) (q (w 0x1f44054809e80ef 0x17c435884e71b66 0x21441f584d1050e 0x176c2e88195008e) (w 0x11c34181130206 0x1dc0ca865f034e 0x48404a4077814a 0x1cc03b40798152)))))) (q (q (q (q (q (w 0x108c04f4077800a 0x3543de814702ae 0x2142f6804701ae 0x1dc5878893003e) (w 0xf42039c00500e6 0x1d6c0d683b703e6 0x1541a0873f007a 0x20944248c710b5e)) (q (w 0x31ac00a87af0fd6 0x197c34184d30c1a 0x1418b80730ba2 0x8c201ec0a500ee) (w 0x87c5878893009a 0x8c2026c015109e 0x87c5878b6d032e 0x1cc00a800680e7))) (q (q (w 0xf601e8005009a 0x1392026c015024d 0x414077828f14b6 0xcb42d780551422) (w 0x13443b80cf1052 0x24442184f501ce 0x5400281a7007a 0x13600280ed007b)) (q (w 0x1401f810900c9 0xf4008804d007a 0xf414d8004807b 0x117c2738414809b) (w 0x34c22a88510a6a 0x7c0d380470886 0x3540c187d0808f 0x150c085819f008e)))) (q (q (q (w 0x210c34180a5003e 0x1bc07f401f8122 0x4ac00f4047811a 0x7e002803d009a) (w 0x11c026800f0021 0x9400f8005007a 0x17414f802a800b 0x4616489870412)) (q (w 0x193c32b80890041 0x1ac01a8892803f 0x18406e80b70136 0x17cc1a94021823a) (w 0x6143a3822b034a 0x8cc3b586df009e 0x377472380f502da 0x53c0f8802f15ea))) (q (q (w 0x1433085a504f6 0xae0a48336804b 0x47403085ed01e1 0x195c015801e806b) (w 0x125c0108649003f 0x2cc40e14021806a 0x3e404d86e70bb6 0xcda015c11d00c2)) (q (w 0x137c25f802b0cae 0xd424b80210992 0x1fec1ab8025106a 0x219c3e78895109e) (w 0x4432780cc8043 0x87c5878893004b 0x28436840218042 0x8416182d3024a))))) (q (q (q (q (w 0x1924327801e8043 0x47401a806101e6 0xae02b8058803f 0xac02c80a309bd) (w 0xac0d680488057 0x21043f58825005e 0x7c19483c106ae 0x842e880050042)) (q (w 0x87c0128b6c803f 0x8400f85d1161e 0x25403c8380803f 0x46c03d80b501b6) (w 0x24c56d83868043 0x82012c1250cae 0x22a00fc01f024a 0x125c2918ca10992))) (q (q (w 0x1104226805b0d5e 0x5b42f886290046 0x37740f8802f0502 0x213c41a85a515ea) (w 0xaa405a86170f9e 0xcc08f835700f6 0x2092010c29b000a 0x32a003c357000e)) (q (w 0x2cc408c801d045e 0xbc01185f30006 0xd5c2e886170f5e 0x1426980070cc2) (w 0x8401984d3183a 0x7a001c3c1023e 0x35ec00f80030536 0x2d40704003803e)))) (q (q (q (w 0x64c11d40038006 0x1403d811d04ce 0x47403a800c800f 0x7600182a1001b) (w 0x36bc218401f81d6 0x17cc26684d500b6 0x4357834f069a 0xad457a81f1005e)) (q (w 0x22c444a8867106a 0xd5c1df884f0076 0x47c00e86670006 0x26ac000c005003e) (w 0x24c086809a8043 0xce2f980f68057 0x214200bc0d1002d 0xee0028849015a))) (q (q (w 0x13bc11a85f70065 0x31c46a83b1040a 0x103c00886510c8e 0x1fec10f8b0f1126) (w 0x43338041095e 0xc45883bf112a 0x2352010c0050042 0x8418c80ad0c3a)) (q (w 0x1400080031162 0x31c32880108003 0x19f40018041043e 0x214400f84af000a) (w 0x400187eb18e2 0x442e880008023 0x16c09880ca8023 0x1a0c269860d0232))))))) (q (q (q (q (q (q (w 0x17dc2f980050cce 0x2114420802f03e2 0x134c2d18b310f5e 0xea00fc005104a) (w 0x7400f83190c3a 0xc424811f06ae 0x8c00080110ba2 0x5d2000c2a90a1e)) (q (w 0x1417e863f05e6 0x2c2c044813c8007 0x4dc09e4011844a 0x440018d230112) (w 0x1dfc22d844f015e 0x2040d7817300f6 0x7c401785f102ea 0xdc0004003800a))) (q (q (w 0x244067800e8003 0xa9400340118002 0x15c4029400780ea 0x17dc1a7806704e6) (w 0x169457a827b029e 0x1c05e802f03e2 0x21cc19382df0022 0x39c13182b5002a)) (q (w 0x1404884f501b2 0x403240078002 0x45464c4011819e 0x2d403c802b1022) (w 0x76000867d00f6 0x63c08281ef0661 0x1edc0738a2718a6 0x79a00fc001000a)))) (q (q (q (w 0x19f404b801f003a 0x169419680070592 0x4407380cf017a 0x24400a80d909ea) (w 0x882003c0050002 0x1e41f28071017e 0x7603d8455016a 0x289c1d880bb003d)) (q (w 0x259c1c4801d03ce 0x169400381d5008a 0x440b280cf017a 0x24400a80d901ce) (w 0x1e000800509ea 0xe400340119372 0x21a003c0010022 0x401c4011804a))) (q (q (w 0x1d4008802c802b 0x19ea008c0010122 0x1154087853902e6 0x4a200ec05100f6) (w 0x740f381bb01be 0x19400a805102ca 0x1400380910022 0xa42bc40118002)) (q (w 0x5611f8005025e 0x86c0cb815f0921 0x115400e80b50c4a 0x76003805100f6) (w 0x52006c2a50019 0x1a14350801b005e 0x1fa419680270332 0x133c26b858d001a))))) (q (q (q (q (w 0x1fc4003801d0e46 0x24406c80e30f46 0x14008803f00be 0x242003c0370002) (w 0xfc064400d8002 0x23c11e40118002 0x1408e80630062 0x1bc0914015800e)) (q (w 0xffc20583a90086 0x2aa00ec005000e 0x8341d482690802 0xd400b401f800a) (w 0x18a4028801d003e 0x541c0839d0186 0x47415280e90022 0x3a008c07b00ea))) (q (q (w 0xad470c400f8002 0x20a442d887710fe 0x1425184a71086 0x31200ac0070002) (w 0x42a00bc00102ca 0x7603f819f01f6 0x3c00b80130fa2 0x2403e40178022)) (q (w 0x1ec05a8078803f 0x20a4001885a8043 0x67a011c00100a2 0x22ac012c7230992) (w 0x3441287ab1056 0xe0288002804f 0x1ecc42e8e290049 0x8c01380031082)))) (q (q (q (w 0x1ec00b801f0042 0x40068011001e 0x20b405887d08007 0xc0d681211022) (w 0x2c1c6ee40038002 0x210c414885b002a 0x40028007064a 0x5ec10a8266802b)) (q (w 0x540098167049a 0x434005800f00f6 0x440018083000a 0x2c9c19d83808007) (w 0x1d415280e90636 0x7940bd4007800e 0x133c07e801b0b06 0x21cc3308aa913be))) (q (q (w 0x340028001021a 0x204408b8d8700da 0x210c41485a5033e 0xc003800f02ca) (w 0x262002c001000a 0x261c0800900f6 0xacc4e484c900d9 0xcfc00481ad05b6)) (q (w 0x2600287d10026 0x2e09080130039 0xb2402582ab0165 0x48400582ed00f6) (w 0xc003800f0012 0x322001c0b9000a 0x42c0ac40018002 0x1a400981470032)))))) (w 0xdc0018001007e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h22 h28 h44 h56 h58 h60 h62 h64 h74 h80 h86 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3954,(R u1 Z5 1),(R u1 Z5 1)⟩,Z945,(R u101 Z1892 101),(R u120 Z2837 120)⟩,⟨⟨Z291,Z4072,Z291,Z291⟩,(R u7 Z1149 7),Z2170,Z3105⟩,⟨Z515,Z1381,Z2411,Z3415⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3975 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u101 Z1934 101),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u86 Z1219 86),Z2254,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z547,Z1434,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u65 Z843 65),Z1751,Z2651,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4017,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,Z2011,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z364 71),Z4116,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1265 121),(R u101 Z2317 101),(R Z3259 u95 95)⟩,⟨(R (R Z598 u74 74) u80 80),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u57 Z2490 57),Z3602⟩,⟨(R Z889 u22 22),Z1818,Z2689,Z3914⟩⟩,⟨⟨⟨Z180,Z4038,Z180,Z180⟩,(R u86 Z1114 86),(R u57 Z2070 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z450,Z4141,Z450,Z450⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2378 u106 106) u126 126),Z3323⟩,⟨Z705,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2560,Z3651⟩,⟨Z910,Z1865,(R (R Z2776 u22 22) u56 56),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3962 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,Z952,(R u101 Z1899 101),Z2845⟩,⟨⟨(R u7 Z303 7),Z4079,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1171 71),(R (R Z2193 u44 44) u171 171),(R u57 Z3116 57)⟩,⟨Z523,(R Z1390 u95 95),Z2418,Z3425⟩,⟨Z778,Z1712,(R Z2620 u179 179),Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z330 71),Z4101,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 (R u86 Z1223 86) 120),(R (R Z2270 u106 106) u124 124),Z3211⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1444 u124 124),Z2462,Z3519⟩,⟨(R u65 Z853 65),(R Z1760 u106 106),(R u60 Z2661 60),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u93 (R u86 Z1051 86) 93),(R Z2034 u56 56),(R u121 Z2936 121)⟩,⟨⟨(R Z386 u80 80),Z4120,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u121 (R u93 Z1274 93) 121),Z2329,(R Z3263 u95 95)⟩,⟨(R u93 Z635 93),Z1562,(R u57 Z2503 57),Z3609⟩,⟨(R u86 Z895 86),Z1831,(R u37 Z2703 37),Z3918⟩⟩,⟨⟨⟨Z184,Z4042,Z184,Z184⟩,(R u86 Z1125 86),Z2086,(R u57 Z3011 57)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2383,Z3328⟩,⟨(R u7 Z716 7),Z1650,(R (R Z2566 u58 58) u178 178),Z3666⟩,⟨Z919,Z1869,(R u120 Z2791 120),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨⟨(R u7 Z311 7),Z4083,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1187,Z2201,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z531,Z1421,Z2432,Z3471⟩,⟨(R u1 Z814 1),Z1727,Z2642,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z334,(R Z4105 u106 106),Z334,Z334⟩,(R u120 Z1228 120),Z2276,(R (R Z3232 u64 64) u191 191)⟩,⟨Z580,(R u93 Z1493 93),Z2475,Z3547⟩,⟨Z868,Z1773,(R u120 Z2674 120),Z3904⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R u93 (R u86 Z1058 86) 93),Z2052,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z396 1),Z4130,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u121 (R u93 Z1280 93) 121),Z2340,(R u120 Z3310 120)⟩,⟨(R Z647 u69 69),(R Z1574 u29 29),(R u121 Z2525 121),Z3632⟩,⟨(R u86 Z902 86),(R (R Z1843 u44 44) u164 164),(R u37 Z2714 37),(R Z3922 u106 106)⟩⟩,⟨⟨⟨Z188,Z4049,Z188,Z188⟩,Z1129,(R Z2112 u106 106),(R u57 Z3015 57)⟩,⟨⟨Z496,Z4161,Z496,Z496⟩,Z1355,Z2389,Z3382⟩,⟨(R u7 Z725 7),(R (R (R Z1656 u80 80) u94 94) u95 95),Z2590,Z3690⟩,⟨Z926,(R u37 Z1879 37),Z2806,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3971 u14 14) u106 106),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R u37 Z1911 37),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z316 7),Z4087,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u86 Z1209 86),Z2219,(R u62 Z3167 62)⟩,⟨Z540,Z1426,Z2439,Z3488⟩,⟨(R u1 Z827 1),Z1734,Z2646,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3992,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z342 7),Z4109,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1245 57),(R u101 Z2304 101),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z593 u74 74) u80 80),(R (R (R u93 Z1497 93) u94 94) u95 95),(R Z2485 u80 80),Z3555⟩,⟨Z880,Z1799,(R u120 Z2680 120),Z3910⟩⟩,⟨⟨⟨Z163,Z4033,Z163,Z163⟩,(R u86 Z1106 86),(R u120 Z2056 120),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z424 65),(R Z4134 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1305,(R Z2351 u14 14),Z3319⟩,⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z1608,Z2548,Z3644⟩,⟨Z906,Z1849,Z2748,Z3926⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4068,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u7 Z1139 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),Z2404,Z3388⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1666 1) 37),Z2594,Z3703⟩,⟨Z940,(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3955,(R u1 Z6 1),(R u1 Z6 1)⟩,Z947,(R u101 Z1895 101),(R u120 Z2839 120)⟩,⟨⟨(R u86 Z292 86),Z4073,(R u86 Z292 86),(R u86 Z292 86)⟩,(R u71 Z1161 71),Z2185,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z519,Z1387,Z2412,Z3417⟩,⟨Z775,(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3979 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u101 Z1936 101),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z322 71),Z4092,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u86 Z1220 86),Z2256,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z548,Z1437,(R (R Z2459 u64 64) u176 176),Z3501⟩,⟨(R u65 Z845 65),Z1754,(R u60 Z2655 60),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z2022,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),Z4117,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 (R u93 Z1268 93) 121),(R u101 Z2320 101),(R Z3260 u95 95)⟩,⟨Z599,Z1558,(R u57 Z2493 57),Z3603⟩,⟨(R u86 Z891 86),Z1819,(R u120 Z2692 120),Z3915⟩⟩,⟨⟨⟨Z181,Z4039,Z181,Z181⟩,(R u86 Z1121 86),(R u57 Z2074 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z454,Z4142,Z454,Z454⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2380 u106 106) u126 126),Z3324⟩,⟨(R u7 Z710 7),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3661⟩,⟨Z914,Z1866,(R u120 Z2780 120),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3963 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,(R u101 Z1901 101),Z2850⟩,⟨⟨(R u7 Z304 7),Z4080,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),(R (R Z2194 u44 44) u171 171),(R u57 Z3117 57)⟩,⟨Z525,Z1391,Z2420,Z3427⟩,⟨(R Z779 u14 14),Z1723,Z2630,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1940 101),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z331 71),Z4102,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 (R u86 Z1224 86) 120),(R (R Z2272 u106 106) u124 124),Z3226⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1445 u124 124),Z2463,Z3524⟩,⟨Z859,(R Z1762 u106 106),(R u60 Z2662 60),Z3899⟩⟩,⟨⟨⟨Z155,Z4023,Z155,Z155⟩,(R u86 Z1053 86),(R Z2035 u56 56),(R u121 Z2937 121)⟩,⟨⟨Z387,Z4121,Z387,Z387⟩,(R u121 Z1276 121),Z2330,(R u120 Z3298 120)⟩,⟨(R u93 Z637 93),Z1563,(R u121 Z2516 121),Z3610⟩,⟨(R u86 Z897 86),Z1837,(R u37 Z2706 37),Z3919⟩⟩,⟨⟨⟨Z185,Z4043,Z185,Z185⟩,(R (R u86 Z1126 86) u94 94),(R u121 Z2102 121),(R u57 Z3012 57)⟩,⟨⟨(R Z461 u14 14),Z4152,(R Z461 u14 14),(R Z461 u14 14)⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2385,Z3351⟩,⟨(R u7 Z720 7),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z2567 u58 58) u178 178),Z3668⟩,⟨Z921,Z1870,(R u120 (R u86 Z2792 86) 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3968 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R u37 Z1907 37),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z312 7),Z4084,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1199,Z2214,(R u121 (R u93 Z3149 93) 121)⟩,⟨Z532,Z1422,Z2434,Z3472⟩,⟨(R u1 Z819 1),Z1728,Z2643,Z3820⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1004,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),Z4106,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1235,(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z581,(R (R (R u93 Z1494 93) u94 94) u95 95),Z2482,Z3548⟩,⟨Z873,Z1787,Z2676,Z3905⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R u93 Z1067 93),(R u120 Z2053 120),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z401 1),Z4131,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1288,(R u62 Z2341 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z687,(R Z1577 u29 29),(R u121 Z2529 121),Z3633⟩,⟨(R u86 Z903 86),(R (R Z1844 u44 44) u164 164),(R u101 Z2729 101),Z3923⟩⟩,⟨⟨⟨Z189,Z4065,Z189,Z189⟩,(R u7 Z1132 7),Z2124,(R u121 Z3036 121)⟩,⟨Z497,Z1358,Z2392,Z3384⟩,⟨(R Z728 u143 143),(R (R Z1657 u80 80) u95 95),(R Z2591 u122 122),Z3691⟩,⟨Z932,(R u37 Z1880 37),Z2817,Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3972 u14 14),Z35,Z35⟩,Z971,(R u37 Z1913 37),(R u120 Z2894 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4088,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u86 Z1210 86),Z2220,(R u62 Z3168 62)⟩,⟨Z541,Z1428,Z2444,Z3489⟩,⟨(R u1 Z828 1),Z1735,Z2647,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3993,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z343 7),Z4113,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1250 57),(R u101 Z2307 101),Z3245⟩,⟨(R (R Z594 u74 74) u80 80),(R (R u93 Z1498 93) u94 94),(R Z2486 u80 80),Z3560⟩,⟨Z884,Z1813,Z2683,Z3911⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,(R u86 Z1108 86),(R u120 Z2057 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z436 u74 74),(R Z4135 u106 106),(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2359,Z3320⟩,⟨(R (R Z702 u80 80) u94 94),Z1609,Z2553,Z3645⟩,⟨(R u86 Z907 86),Z1851,Z2753,Z3927⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4069,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u7 Z1143 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨Z509,(R (R Z1365 u28 28) u155 155),Z2406,Z3390⟩,⟨(R (R Z754 u80 80) u95 95),(R u37 (R u1 Z1672 1) 37),Z2600,Z3706⟩,⟨Z942,(R u101 Z1889 101),(R Z2830 u56 56),(R Z3951 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,(R u101 Z1896 101),(R u120 Z2841 120)⟩,⟨⟨(R u86 Z293 86),Z4074,(R u86 Z293 86),(R u86 Z293 86)⟩,(R u71 Z1165 71),Z2188,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z520,(R Z1388 u95 95),Z2414,Z3420⟩,⟨Z776,(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3981,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z327 71),Z4093,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 (R u86 Z1221 86) 120),Z2258,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z551,(R Z1442 u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u65 Z849 65),Z1757,(R u60 Z2656 60),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1023,Z2026,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1270 121),(R u101 Z2322 101),(R Z3261 u95 95)⟩,⟨(R u93 Z628 93),Z1559,(R u57 Z2497 57),Z3604⟩,⟨Z892,Z1822,(R Z2697 u124 124),Z3916⟩⟩,⟨⟨⟨Z182,Z4040,Z182,Z182⟩,(R (R u86 Z1123 86) u94 94),(R u57 Z2076 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z2381 u106 106) u126 126),Z3325⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3663⟩,⟨Z917,Z1867,(R u120 (R u86 Z2783 86) 120),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3965 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u101 (R Z1904 u69 69) 101),Z2858⟩,⟨⟨(R u7 Z305 7),Z4081,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1177 u95 95),(R (R Z2195 u44 44) u171 171),(R u121 Z3142 121)⟩,⟨Z526,(R Z1392 u95 95),Z2424,Z3430⟩,⟨(R Z780 u14 14),Z1724,Z2639,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z996 u28 28) u148 148),Z1957,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z332 71),Z4103,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1226 120),(R (R Z2273 u106 106) u124 124),Z3227⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1446 u124 124),Z2469,Z3545⟩,⟨Z864,(R Z1763 u106 106),Z2663,Z3900⟩⟩,⟨⟨⟨Z157,Z4024,Z157,Z157⟩,(R u93 (R u86 Z1054 86) 93),(R u120 Z2049 120),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z389 1),Z4122,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1277 121),(R u62 Z2332 62),(R u120 Z3299 120)⟩,⟨(R u93 Z641 93),Z1571,(R u121 Z2519 121),Z3612⟩,⟨Z899,(R (R Z1839 u44 44) u164 164),(R u37 Z2710 37),Z3920⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,(R (R u86 Z1127 86) u94 94),(R u121 Z2106 121),(R u57 Z3013 57)⟩,⟨⟨(R Z462 u14 14),Z4153,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1341,Z2386,Z3352⟩,⟨(R u7 Z722 7),(R (R Z1654 u94 94) u95 95),(R Z2588 u122 122),Z3670⟩,⟨Z922,(R u37 Z1873 37),(R u120 (R u86 Z2795 86) 120),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3969 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u37 Z1908 37),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z314 7),(R Z4085 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1205 u22 22) u56 56),Z2217,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z535,Z1423,Z2435,Z3473⟩,⟨(R u1 Z821 1),Z1729,Z2644,Z3821⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3990 u106 106),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1005,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),Z4107,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1239 57),(R u37 Z2281 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z582,(R (R (R u93 Z1495 93) u94 94) u95 95),(R Z2483 u80 80),Z3550⟩,⟨Z878,Z1788,Z2677,Z3906⟩⟩,⟨⟨⟨Z161,Z4028,Z161,Z161⟩,(R u86 Z1103 86),(R u120 Z2054 120),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z402 1),(R Z4132 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1294,(R u62 Z2343 62),Z3317⟩,⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R Z1579 u29 29),Z2541,Z3635⟩,⟨Z904,Z1846,(R u101 Z2736 101),Z3924⟩⟩,⟨⟨⟨Z190,Z4066,Z190,Z190⟩,(R u7 Z1135 7),Z2126,(R u121 Z3037 121)⟩,⟨Z499,(R (R Z1362 u28 28) u155 155),Z2394,Z3385⟩,⟨(R u71 Z742 71),(R (R Z1658 u80 80) u94 94),(R Z2592 u122 122),Z3694⟩,⟨Z935,(R u37 Z1883 37),Z2821,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3973 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z973,(R u101 Z1932 101),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z319 71),Z4089,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u120 (R u86 Z1212 86) 120),Z2221,(R u62 Z3178 62)⟩,⟨Z545,Z1431,Z2450,Z3491⟩,⟨(R Z833 u145 145),Z1737,(R u60 Z2649 60),Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z344 7),(R Z4114 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3254⟩,⟨(R (R Z595 u74 74) u80 80),(R (R u93 Z1499 93) u95 95),(R Z2487 u80 80),Z3599⟩,⟨(R Z885 u22 22),Z1814,(R u120 Z2685 120),Z3912⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R u86 Z1109 86),Z2064,Z2999⟩,⟨⟨Z443,(R Z4139 u106 106),Z443,Z443⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2370,Z3321⟩,⟨(R (R Z703 u74 74) u94 94),Z1614,Z2554,Z3647⟩,⟨(R u86 Z908 86),Z1852,(R u62 Z2758 62),Z3928⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z4070 u106 106),(R u86 Z289 86),(R u86 Z289 86)⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨Z512,(R (R Z1366 u28 28) u155 155),Z2408,Z3412⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),Z2606,Z3746⟩,⟨Z943,(R u101 Z1890 101),(R u120 Z2833 120),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3960 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z950,(R u101 Z1898 101),Z2843⟩,⟨⟨(R Z295 u69 69),Z4078,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1167 71),(R (R Z2191 u44 44) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z522,(R Z1389 u95 95),Z2415,Z3424⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3982,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z328 71),Z4094,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u86 Z1222 86),Z2267,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z557,(R Z1443 u124 124),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u65 Z851 65),(R Z1759 u106 106),Z2657,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4021,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1047 u5 5) u22 22) u29 29),Z2029,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z370 71),Z4119,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1271 121),Z2325,(R Z3262 u95 95)⟩,⟨(R u93 Z631 93),Z1560,(R u57 Z2499 57),Z3608⟩,⟨Z894,Z1825,Z2700,Z3917⟩⟩,⟨⟨⟨Z183,(R Z4041 u106 106),Z183,Z183⟩,(R (R u86 Z1124 86) u94 94),(R u57 Z2080 57),(R u57 Z3010 57)⟩,⟨⟨Z456,Z4147,Z456,Z456⟩,(R (R Z1338 u74 74) u122 122),Z2382,Z3327⟩,⟨(R u7 Z714 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3665⟩,⟨Z918,Z1868,(R u86 Z2786 86),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3966 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,Z1905,(R u120 Z2886 120)⟩,⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1182,Z2198,(R u121 Z3143 121)⟩,⟨Z529,(R Z1393 u95 95),Z2427,Z3469⟩,⟨(R Z782 u14 14),Z1726,Z2641,Z3814⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1000,Z1958,(R u120 Z2911 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4104,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1227 120),(R (R Z2275 u106 106) u124 124),Z3231⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1490 93),Z2473,Z3546⟩,⟨Z866,Z1765,(R u60 Z2667 60),Z3903⟩⟩,⟨⟨⟨Z158,(R Z4025 u106 106),Z158,Z158⟩,(R u86 Z1056 86),(R u120 Z2051 120),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z395 1),Z4123,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u121 (R u93 Z1279 93) 121),(R u62 Z2335 62),Z3300⟩,⟨(R u93 Z644 93),Z1572,(R u121 Z2523 121),Z3613⟩,⟨(R u86 Z901 86),(R (R Z1842 u44 44) u164 164),(R u37 Z2712 37),(R Z3921 u106 106)⟩⟩,⟨⟨⟨Z187,Z4045,Z187,Z187⟩,(R (R u86 Z1128 86) u94 94),(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨⟨Z493,Z4157,Z493,Z493⟩,Z1353,Z2388,Z3353⟩,⟨(R u7 Z723 7),(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z2589 u122 122),Z3689⟩,⟨Z924,(R u37 Z1875 37),(R u86 Z2798 86),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3970 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,(R u37 Z1910 37),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z315 7),(R Z4086 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1206 u22 22) u56 56),Z2218,(R u62 Z3166 62)⟩,⟨Z538,Z1425,Z2437,Z3475⟩,⟨(R u1 Z825 1),Z1732,Z2645,Z3823⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,Z1006,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),Z4108,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1244 57),(R Z2299 u173 173),(R (R Z3235 u64 64) u191 191)⟩,⟨Z592,(R (R (R u93 Z1496 93) u94 94) u95 95),(R Z2484 u80 80),Z3551⟩,⟨Z879,Z1791,(R u120 Z2679 120),Z3909⟩⟩,⟨⟨⟨Z162,Z4029,Z162,Z162⟩,(R u86 Z1105 86),Z2055,(R u121 Z2943 121)⟩,⟨⟨(R Z410 u137 137),(R Z4133 u106 106),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1296,(R u62 Z2346 62),Z3318⟩,⟨(R (R Z700 u74 74) u80 80),Z1606,Z2547,Z3641⟩,⟨Z905,Z1848,(R u101 Z2742 101),Z3925⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,(R u7 Z1137 7),Z2135,(R u121 Z3038 121)⟩,⟨Z500,(R (R Z1363 u28 28) u155 155),Z2401,Z3386⟩,⟨(R u71 Z746 71),Z1659,(R Z2593 u122 122),Z3696⟩,⟨Z938,(R u37 Z1885 37),Z2824,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3974 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z976,(R u101 Z1933 101),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z320 71),Z4090,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u120 Z1217 120),Z2222,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z546,Z1432,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u65 Z840 65),Z1750,Z2650,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3998,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1020,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z361 71),(R Z4115 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1256 u29 29),(R u101 Z2311 101),Z3258⟩,⟨(R Z596 u74 74),(R u62 Z1513 62),Z2488,Z3601⟩,⟨(R Z887 u22 22),Z1817,(R u120 Z2686 120),Z3913⟩⟩,⟨⟨⟨Z179,Z4037,Z179,Z179⟩,(R u86 Z1112 86),(R u57 Z2067 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z444,Z4140,Z444,Z444⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2376 u106 106) u126 126),Z3322⟩,⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z1620,Z2557,Z3649⟩,⟨(R u86 Z909 86),Z1854,(R u62 Z2770 62),Z3929⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4071,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u7 Z1148 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3050 u124 124)⟩,⟨Z514,Z1375,Z2409,Z3413⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),Z2613,Z3752⟩,⟨Z944,(R u101 Z1891 101),(R u120 Z2834 120),Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
