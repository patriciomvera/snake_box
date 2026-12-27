import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1695816) (lf 57349) (lf 57349)) (lf 1450149) (lf 1695943) (lf 68726725247036)) (node (lf 385055) (lf 12953460911) (lf 1794139) (lf 3326231)) (node (lf 7895918115861830975622) (lf 137451705548954) (lf 9445746397715736690848) (lf 3342703)) (node (lf 53328528744465) (lf 1613893) (lf 1958125) (lf 15033663584))) (node (node (node (lf 873787397950718084) (lf 835663) (lf 873787397950718084) (lf 873787397950718084)) (lf 59927477723179) (lf 6107619411) (lf 140204578824415)) (node (lf 3288604689) (lf 417811) (lf 68725718556749) (lf 3326257)) (node (lf 972865490711134344) (lf 11732417495893667069982) (lf 486444291670442020) (lf 1597447)) (node (lf 123705863938193) (lf 1630279) (lf 811091) (lf 11543560236))) (node (node (node (lf 188423) (lf 139652339056726) (lf 188423) (lf 188423)) (lf 792728653582860428) (lf 50583239802900) (lf 17248821441)) (node (lf 5570224147) (lf 4026826772) (lf 105785658223678075989245982) (lf 3195211)) (node (lf 88521223397517) (lf 17114325151) (lf 16040960235) (lf 835591)) (node (lf 3422904355) (lf 876611) (lf 1728691) (lf 12885450816))) (node (node (lf 684626317392527492) (lf 12819243183) (lf 51682885550102) (lf 3293449)) (node (lf 47830836387863) (lf 9076626847213796245654) (lf 53332689952801) (lf 3277149)) (node (lf 3468267126628559306774) (lf 141300197630113) (lf 15906726061) (lf 117657945423896)) (node (lf 11611185285) (lf 7315529805) (lf 16980599003) (lf 1695939)))) (node (node (node (node (lf 155655) (lf 819272) (lf 155655) (lf 155655)) (lf 828759099600830600) (lf 53331750395977) (lf 140754468946156)) (node (lf 1302673) (lf 11879686289) (lf 6376087635) (lf 3178789)) (node (lf 18143619768341) (lf 8389140541) (lf 6778806307) (lf 3219847)) (node (lf 10625756950164884619280) (lf 46734143692805) (lf 1958097) (lf 17046929534))) (node (node (node (lf 4630585349) (lf 17046683727) (lf 4630585349) (lf 4630585349)) (lf 33538124849165) (lf 14430150867) (lf 9445881521099197104318)) (node (lf 9731940489) (lf 12282388643) (lf 1826911) (lf 3211583)) (node (lf 972878685320454280) (lf 12953575599) (lf 60480052543558) (lf 1105992)) (node (lf 123708011454617) (lf 98531217821735768159698950) (lf 2023669) (lf 12214362166))) (node (node (node (lf 1237127) (lf 139653010145376) (lf 1237127) (lf 1237127)) (lf 1062944631225090188) (lf 118761551708356) (lf 3195139)) (node (lf 945853788618670227) (lf 30239992635415) (lf 140202833862871) (lf 3342667)) (node (lf 87971467575436) (lf 1581121) (lf 9224444023324234498218) (lf 17046683655)) (node (lf 15235113123) (lf 1679555) (lf 17114783959) (lf 13893107776))) (node (node (lf 95118293082253) (lf 16040452267) (lf 9076798002144061571222) (lf 3162383)) (node (lf 84022336846697872777953286) (lf 106115288719513) (lf 53332622835744) (lf 3277151)) (node (lf 14966595743) (lf 1153027620231053472) (lf 15906480301) (lf 138548666662936)) (node (lf 56628540137507) (lf 7315496973) (lf 2089211) (lf 14362894422)))) (node (node (node (node (lf 1106053) (lf 14227767375) (lf 1106053) (lf 1106053)) (lf 129204361732267) (lf 12396644407632502292496) (lf 69827243663455)) (node (lf 1433735) (lf 11879686289) (lf 14967070875) (lf 3260711)) (node (lf 13745371906056) (lf 1564735) (lf 128658095751330) (lf 1278087)) (node (lf 123705863954589) (lf 55531042021381) (lf 1941713) (lf 13087637548))) (node (node (node (lf 9463472261) (lf 14227898452) (lf 9463472261) (lf 9463472261)) (lf 3984766962290204688396) (lf 14430134419) (lf 141304359002337)) (node (lf 14027071633) (lf 4094058533) (lf 69825498701911) (lf 3350935)) (node (lf 120407194837147) (lf 106115691372703) (lf 495452590436827174) (lf 14227767303)) (node (lf 8265006124671624773776) (lf 44535120437257) (lf 2007219) (lf 13893025846))) (node (node (node (lf 40133852209157) (lf 16912449638) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 134154915848388) (lf 3260675)) (node (lf 1677893637) (lf 30239925518358) (lf 140202699579551) (lf 3195219)) (node (lf 2214846487) (lf 35738289143856) (lf 68726792478765) (lf 100065759117336)) (node (lf 55528357404707) (lf 1925327) (lf 8523849851) (lf 12885721152))) (node (node (lf 112710479093893) (lf 1450033) (lf 123709622509781) (lf 3293455)) (node (lf 100615582834835) (lf 12819259547) (lf 123710025113761) (lf 3244397)) (node (lf 12819095703) (lf 565315) (lf 69826438324327) (lf 12886179904)) (node (lf 12282290339) (lf 15906480269) (lf 68727732019293) (lf 1597540)))) (node (node (node (node (lf 1335431) (lf 15033172047) (lf 1335431) (lf 1335431)) (lf 15772016811) (lf 1728595) (lf 69827176546398)) (node (lf 1187857) (lf 12953460881) (lf 68725718605909) (lf 3178801)) (node (lf 119307817394327) (lf 69823350956079) (lf 59930162274341) (lf 12214919222)) (node (lf 88521223381137) (lf 117111747289221) (lf 1153052362329948336) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 51132995624981) (lf 141304358772929)) (node (lf 3422724115) (lf 4026941476) (lf 52232909938719) (lf 3211591)) (node (lf 10671579283) (lf 12819292335) (lf 7315742763) (lf 15033171975)) (node (lf 2617548835) (lf 43985364615176) (lf 2023603) (lf 12214632502))) (node (node (lf 84122371432581) (lf 4228243495) (lf 52232641372183) (lf 3350935)) (node (lf 1237015) (lf 135802505322647) (lf 9371950412022486253726) (lf 3342675)) (node (lf 6375596059) (lf 35738154827808) (lf 68726792233005) (lf 10201137176)) (node (lf 55528357404677) (lf 1053962173398220994) (lf 8523833435) (lf 589891))) (node (node (lf 918828892453707908) (lf 11215908654132681342992) (lf 123159866687700) (lf 3227925)) (node (lf 118209782161559) (lf 16845725851) (lf 1153045214564909264) (lf 3211631)) (node (lf 35736342749209) (lf 1614019) (lf 13503584176538449985582) (lf 1278031)) (node (lf 12416589991) (lf 647239) (lf 68727664902236) (lf 16913031292))))) (node (node (node (node (node (lf 155653) (lf 14227767368) (lf 155653) (lf 155653)) (lf 1515685) (lf 1827023) (lf 1153060609606975724)) (node (lf 647215) (lf 1450159) (lf 6376104027) (lf 3326235)) (node (lf 7896026205551489900678) (lf 137450900242586) (lf 1153045214162190496) (lf 3252619)) (node (lf 53330676293657) (lf 46734412161093) (lf 17248936173) (lf 1278052))) (node (node (node (lf 1089541) (lf 1695846) (lf 1089541) (lf 1089541)) (lf 33538393350181) (lf 5839151123) (lf 9445881521099734106334)) (node (lf 5436088337) (lf 3691405347) (lf 12839366271999406669900) (lf 3244349)) (node (lf 972878685320454294) (lf 11732696719620923834398) (lf 59380406452260) (lf 1105987)) (node (lf 123708011454621) (lf 56630687899719) (lf 811059) (lf 138550008840236))) (node (node (node (lf 319495) (lf 15033204832) (lf 319495) (lf 319495)) (lf 1062946280693907620) (lf 46734747664404) (lf 1157564759124213952)) (node (lf 3025491222364862709779) (lf 1499191) (lf 123710025195735) (lf 3244363)) (node (lf 87971467575436) (lf 140200551833775) (lf 15906726059) (lf 1106022)) (node (lf 3615787041520735256611) (lf 876635) (lf 9224480056518695862450) (lf 13087801408))) (node (node (lf 1207006482650996740) (lf 16040468655) (lf 122610110881943) (lf 3326217)) (node (lf 47832447000599) (lf 9076653869361651826838) (lf 53332555735073) (lf 3342685)) (node (lf 10805829787) (lf 869299194036617376) (lf 139104127639725) (lf 123155503644696)) (node (lf 94569074278532) (lf 6241755205) (lf 2072827) (lf 14227767363)))) (node (node (node (node (lf 286739) (lf 835656) (lf 286739) (lf 286739)) (lf 1342130966160048171) (lf 53331750395921) (lf 139105000128748)) (node (lf 1433745) (lf 1450157) (lf 8255168603) (lf 3309861)) (node (lf 18143619768329) (lf 68723839311917) (lf 7181492323) (lf 10200743943)) (node (lf 10625756967207516225552) (lf 55530236715013) (lf 1958065) (lf 100067101294636))) (node (node (node (lf 2483200005) (lf 17047347326) (lf 2483200005) (lf 2483200005)) (lf 59927477723173) (lf 14698586323) (lf 9445881518900173848766)) (node (lf 10805715085) (lf 12282388627) (lf 53332690034775) (lf 3244351)) (node (lf 1269787) (lf 12953575583) (lf 60480052543526) (lf 1695751)) (node (lf 123708011454609) (lf 113263053914246) (lf 2056437) (lf 13087719478))) (node (node (node (lf 1368199) (lf 835684) (lf 1368199) (lf 1368199)) (lf 1062946280693858444) (lf 134154915848402) (lf 3219847)) (node (lf 1677893651) (lf 34638307581975) (lf 123710025162911) (lf 3178833)) (node (lf 10537353356) (lf 35738356260913) (lf 1941613) (lf 17046757502)) (node (lf 8338730055520019054755) (lf 1794253) (lf 17114783927) (lf 116561118134336))) (node (node (lf 112710479126669) (lf 12819226791) (lf 9076770979996205891734) (lf 3211535)) (node (lf 84023517438318590189256710) (lf 12416639129) (lf 53332488618016) (lf 3318163)) (node (lf 10671579287) (lf 9445602264933327044768) (lf 139104127393965) (lf 139648178307096)) (node (lf 56628540203047) (lf 14027432133) (lf 2056427) (lf 15033172035)))) (node (node (node (node (lf 1335429) (lf 14228774996) (lf 1335429) (lf 1335429)) (lf 11611234467) (lf 15101206733) (lf 69827243663423)) (node (lf 1695903) (lf 12953460881) (lf 1126021967331868826) (lf 3309863)) (node (lf 17593863946248) (lf 35738356211759) (lf 59930162520133) (lf 11543085063)) (node (lf 106113677910169) (lf 97926090784102505085681668) (lf 15906513073) (lf 11543314476))) (node (node (node (lf 13221568645) (lf 14227914836) (lf 13221568645) (lf 13221568645)) (lf 3984766962290204639244) (lf 14698569875) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 4094058517) (lf 53332690001951) (lf 3178821)) (node (lf 10537361555) (lf 140200686117047) (lf 1925227) (lf 14228185172)) (node (lf 8265006124671624741008) (lf 43985364631620) (lf 2056439) (lf 116560447045686))) (node (node (node (lf 40133852274697) (lf 17046683750) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 1761367) (lf 3285391)) (node (lf 5704458261) (lf 34088551759894) (lf 8265145767599913156766) (lf 3227987)) (node (lf 4228128799) (lf 35738289143840) (lf 68726792429645) (lf 105563317338136)) (node (lf 6778298403) (lf 1794243) (lf 8389615723) (lf 12885737536))) (node (node (lf 112711552835717) (lf 35737416622125) (lf 119311441764505) (lf 3326223)) (node (lf 118207768879251) (lf 12819194011) (lf 141302345490593) (lf 3309933)) (node (lf 14966579351) (lf 581699) (lf 69826438324271) (lf 1278019)) (node (lf 12282355879) (lf 1062963875027648652) (lf 68727732019261) (lf 835651)))) (node (node (node (node (lf 1335443) (lf 15034081376) (lf 1335443) (lf 1335443)) (lf 15771984035) (lf 5839167571) (lf 69827176546366)) (node (lf 2214731785) (lf 1466419) (lf 53332555767885) (lf 3244337)) (node (lf 119307280507017) (lf 69823350956063) (lf 59380406698052) (lf 12885426183)) (node (lf 106113677893785) (lf 116561924366530) (lf 1007715) (lf 117659287601196))) (node (node (node (lf 882795696314450053) (lf 14362116182) (lf 882795696314450053) (lf 882795696314450053)) (lf 130303739125925) (lf 46734814781461) (lf 17249050849)) (node (lf 5570207763) (lf 4026941460) (lf 69825364418591) (lf 3227975)) (node (lf 14698143899) (lf 12819292319) (lf 7449960547) (lf 15033491552)) (node (lf 6644080675) (lf 630851) (lf 2056403) (lf 12214648886))) (node (node (lf 9731907717) (lf 7449468967) (lf 51682885648454) (lf 3178761)) (node (lf 30238247673875) (lf 7010591510958326464662) (lf 1843297) (lf 3178845)) (node (lf 4228112407) (lf 141300197744817) (lf 13429720636300764741676) (lf 10201194520)) (node (lf 6778298373) (lf 1679437) (lf 13946306041455445885018) (lf 1597512))) (node (node (lf 253969) (lf 11879702701) (lf 119311374647448) (lf 3211543)) (node (lf 118209782145171) (lf 104465551409306) (lf 1013431976446263456) (lf 3244399)) (node (lf 53328528793625) (lf 1630403) (lf 17114718443) (lf 1695900)) (node (lf 1450151) (lf 778319) (lf 68727664902204) (lf 17046683715))))) (node (node (node (node (node (lf 286725) (lf 14362001480) (lf 286725) (lf 286725)) (lf 1351817) (lf 1958095) (lf 1153060609606975724)) (node (lf 9961593105864873607174) (lf 12953460911) (lf 6241869907) (lf 3178785)) (node (lf 7896026205551422750854) (lf 1126004372394033306) (lf 6913040483) (lf 3187075)) (node (lf 53330676293649) (lf 55530505183301) (lf 16040960209) (lf 1278054))) (node (node (node (lf 1409359877) (lf 16912449615) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 6107586579) (lf 9445881521099734106302)) (node (lf 5436219409) (lf 3691405331) (lf 12839492374438441861196) (lf 3309885)) (node (lf 972878684850667656) (lf 11732696719070564040734) (lf 61029808365639) (lf 1597575)) (node (lf 106113677861009) (lf 98530627489893313900199942) (lf 679987) (lf 139649520484396))) (node (node (node (lf 581639) (lf 15033221216) (lf 581639) (lf 581639)) (lf 8707655931444491223180) (lf 50583239688212) (lf 3162371)) (node (lf 10403111059) (lf 34638307680295) (lf 140202833862875) (lf 3260747)) (node (lf 87971467575436) (lf 140200551833759) (lf 16040943787) (lf 16912449543)) (node (lf 12013838499) (lf 12175328519692063703106) (lf 16980549845) (lf 12885491776))) (node (node (lf 86321394720901) (lf 11745452199) (lf 9076798002144061571270) (lf 3178765)) (node (lf 47832446984211) (lf 9076653868811560468630) (lf 53332622934096) (lf 3211615)) (node (lf 10805829783) (lf 1153027620231119024) (lf 16980484301) (lf 10201366552)) (node (lf 1368103) (lf 7315497029) (lf 17114816747) (lf 14228676692)))) (node (node (node (node (lf 548899) (lf 16912449608) (lf 548899) (lf 548899)) (lf 1342130966160039970) (lf 53331750363153) (lf 140754468897004)) (node (lf 1695889) (lf 106114751766673) (lf 14967070931) (lf 3211559)) (node (lf 18143619751945) (lf 8389107757) (lf 6913024035) (lf 10201653272)) (node (lf 88521357631641) (lf 55531042086981) (lf 17248936145) (lf 105564659515436))) (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 2213825486369090469900) (lf 14295916691) (lf 9408965512754617893054)) (node (lf 10805715081) (lf 1466531) (lf 69825498701915) (lf 3277119)) (node (lf 155037179559963) (lf 17114341567) (lf 56631426072614) (lf 1105999)) (node (lf 8264866511433774596240) (lf 44535120453701) (lf 2007267) (lf 12214403126))) (node (node (node (lf 1630343) (lf 16912449636) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 1098997070630109380) (lf 3227907)) (node (lf 46730922074131) (lf 34088551858214) (lf 140202833862815) (lf 3211601)) (node (lf 10738704524) (lf 35738356260897) (lf 68726792478821) (lf 10470227992)) (node (lf 1351717) (lf 1925325) (lf 16577650871) (lf 117660629778496))) (node (node (lf 112711552868493) (lf 16040583343) (lf 9076798002144061472918) (lf 3244303)) (node (lf 84023517546408279781031942) (lf 12953526425) (lf 123710025179297) (lf 3342687)) (node (lf 12819095707) (lf 1153027619828400288) (lf 1135037413930401964) (lf 11544002604)) (node (lf 10846928735012479320070) (lf 15906480325) (lf 2056411) (lf 15033983072)))) (node (node (node (node (lf 1597573) (lf 14362001487) (lf 1597573) (lf 1597573)) (lf 15772000427) (lf 14027432081) (lf 69827243532351)) (node (lf 1695919) (lf 1581233) (lf 53332555817045) (lf 3326247)) (node (lf 17593863929864) (lf 35738356211743) (lf 59930162520101) (lf 11543830572)) (node (lf 123705863954585) (lf 97926681079912863791333380) (lf 2105521) (lf 11543371820))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 97318390292621) (lf 1744981) (lf 17249067233)) (node (lf 1204243) (lf 3422855189) (lf 69825498701855) (lf 3195205)) (node (lf 120407060603027) (lf 140200686117039) (lf 7449976939) (lf 14362001415)) (node (lf 8265006124671490523280) (lf 40136872591368) (lf 2023651) (lf 117659958689846))) (node (node (node (lf 9739988966106397196292) (lf 139654889193596) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449485359) (lf 52232641470487) (lf 3293443)) (node (lf 5704425477) (lf 100617327796375) (lf 9371954918371161129118) (lf 3277139)) (node (lf 6375612447) (lf 292768064666468384) (lf 68726792429613) (lf 10201096216)) (node (lf 3020201989) (lf 1925315) (lf 8389615707) (lf 138551351017536))) (node (node (lf 112711552966797) (lf 35737416605713) (lf 123709622509721) (lf 3178773)) (node (lf 100615985504407) (lf 16845889707) (lf 123709622460577) (lf 3342701)) (node (lf 14966841503) (lf 680003) (lf 69826438291503) (lf 1597596)) (node (lf 819750800901554310) (lf 1695823) (lf 68727731888189) (lf 1597542)))) (node (node (node (node (lf 1597587) (lf 819279) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 6107603027) (lf 69827176415294)) (node (lf 3288473609) (lf 450611) (lf 68725987057749) (lf 3260721)) (node (lf 119309428072601) (lf 69823216672815) (lf 59380406698020) (lf 12886007872)) (node (lf 123705863938201) (lf 112163408068740) (lf 1007699) (lf 123156845821996))) (node (node (node (lf 1105927) (lf 14362132566) (lf 1105927) (lf 1105927)) (lf 130303739125901) (lf 51132995510293) (lf 17249050817)) (node (lf 1812127763) (lf 3355738132) (lf 105784551419033653416149022) (lf 3260743)) (node (lf 14698111123) (lf 17114325175) (lf 8255299691) (lf 819207)) (node (lf 2886000675) (lf 745549) (lf 2056371) (lf 138550679928886))) (node (node (lf 10268778629) (lf 7449600047) (lf 51682885648406) (lf 3211529)) (node (lf 47830433718291) (lf 9076653869361651925158) (lf 53332690051153) (lf 3195229)) (node (lf 6375596055) (lf 141300197744801) (lf 13429788191944845393964) (lf 13892780056)) (node (lf 10773348923200854310916) (lf 5436448837) (lf 17114833147) (lf 1695811))) (node (node (lf 253959) (lf 106114751783085) (lf 123159866687640) (lf 3227927)) (node (lf 118209782210711) (lf 137451705614506) (lf 1153045214564909216) (lf 3285391)) (node (lf 53330676293663) (lf 1728707) (lf 16040943791) (lf 14228357204)) (node (lf 1515687) (lf 909391) (lf 68727664771132) (lf 17047249022))))) (node (node (node (node (node (lf 548869) (lf 15033172040) (lf 548869) (lf 548869)) (lf 1515657) (lf 1712209) (lf 140754468946164)) (node (lf 1187975) (lf 12953460909) (lf 8255152219) (lf 3277089)) (node (lf 1253401) (lf 4362575917) (lf 7181475939) (lf 3195259)) (node (lf 10625612834976808763408) (lf 55531042054213) (lf 2105583) (lf 16912711804))) (node (node (node (lf 2483101701) (lf 16913129596) (lf 2483101701) (lf 2483101701)) (lf 59927477755949) (lf 102157552558725185994768402) (lf 9445881521099733975230)) (node (lf 2951695242168969035784) (lf 1499315) (lf 12839492372788973043788) (lf 3326269)) (node (lf 7969822190145161576584) (lf 12953575607) (lf 61029808136231) (lf 589831)) (node (lf 123705863905425) (lf 98531217785703672605851654) (lf 67076786634802) (lf 105565330604086))) (node (node (node (lf 1122439) (lf 138553498501216) (lf 1122439) (lf 1122439)) (lf 1062946280693907596) (lf 1098997070630109380) (lf 3187075)) (node (lf 14161240211) (lf 34638307680279) (lf 123710025195679) (lf 3293515)) (node (lf 10738704538) (lf 9371810785588483047582) (lf 15772442795) (lf 16912539772)) (node (lf 11476983971) (lf 1695949) (lf 16913440980) (lf 12885549120))) (node (node (lf 95117487743109) (lf 12819226795) (lf 8191327264458147414166) (lf 3244301)) (node (lf 47832447049751) (lf 12953526455) (lf 53332622934048) (lf 3244383)) (node (lf 12819112095) (lf 1153027620231119008) (lf 16980484269) (lf 10201382936)) (node (lf 30239724199971) (lf 7315628109) (lf 17114816731) (lf 14362001475)))) (node (node (node (node (lf 9518817198302440767492) (lf 17046683720) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745468587) (lf 12396576851988690042896) (lf 2089087)) (node (lf 1302663) (lf 12953460909) (lf 16846151899) (lf 3227943)) (node (lf 17593863946260) (lf 1423205656265465900) (lf 15772442787) (lf 1277959)) (node (lf 106113677910173) (lf 55530505150469) (lf 2105581) (lf 11543273516))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 3984766962290204688420) (lf 14698602707) (lf 17249067261)) (node (lf 11879587985) (lf 1466515) (lf 53332690034719) (lf 3326271)) (node (lf 10671595675) (lf 106115691372719) (lf 60480052314150) (lf 1695879)) (node (lf 8265006124671624773784) (lf 40136939708425) (lf 2007251) (lf 12214460470))) (node (node (node (lf 1122313) (lf 17046683748) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 134154714497220) (lf 3252619)) (node (lf 5704425491) (lf 34088551858198) (lf 140202699612375) (lf 3342673)) (node (lf 2214846491) (lf 35738356162593) (lf 59930565189677) (lf 94568200896536)) (node (lf 3020202019) (lf 1794255) (lf 2056315) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 3260687)) (node (lf 87421443301523) (lf 105565532897432) (lf 141302345490641) (lf 3178861)) (node (lf 14966579355) (lf 1597507) (lf 1957999) (lf 12215091254)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 2072701) (lf 819267)))) (node (node (node (node (lf 1204359) (lf 14362992726) (lf 1204359) (lf 1204359)) (lf 11745452195) (lf 15101206673) (lf 69826438225983)) (node (lf 927837191354318982) (lf 1450129) (lf 68725987057755) (lf 3195179)) (node (lf 88520954929289) (lf 69823350956087) (lf 55531981545509) (lf 12214255623)) (node (lf 123708011454623) (lf 97926681115943859833552900) (lf 1712305) (lf 13892943916))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 130304007577771) (lf 51132995625029) (lf 17249067201)) (node (lf 1543675923) (lf 4093943829) (lf 69825364451415) (lf 3227973)) (node (lf 14698127515) (lf 140200686117023) (lf 7315742819) (lf 14362402902)) (node (lf 1335331) (lf 43985364631560) (lf 2023635) (lf 123157516910646))) (node (node (lf 9740205138888510980100) (lf 4228243499) (lf 47834326425623) (lf 3326211)) (node (lf 10182981044251920580612) (lf 105015642742935) (lf 9371954918370892693662) (lf 3293523)) (node (lf 2080595991) (lf 35738289045536) (lf 59930162339885) (lf 13087473688)) (node (lf 6778363941) (lf 1925339) (lf 8523833451) (lf 139650862661696))) (node (node (lf 918828891648401540) (lf 1369121227842879504) (lf 123709622493337) (lf 3195157)) (node (lf 118208171548823) (lf 12013887643) (lf 141302345441441) (lf 3162479)) (node (lf 1318945) (lf 811075) (lf 13503516619794991923246) (lf 1278024)) (node (lf 1368229) (lf 663631) (lf 68726792364093) (lf 16912449603)))) (node (node (node (node (lf 1597603) (lf 1695844) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 5704933395) (lf 69826371108926)) (node (lf 5435957257) (lf 417827) (lf 68725987057741) (lf 3309873)) (node (lf 828750302635278472) (lf 69823216672799) (lf 55531914428452) (lf 548871)) (node (lf 106113677893777) (lf 116561454579844) (lf 1007667) (lf 11543543852))) (node (node (node (lf 73735) (lf 138552827412566) (lf 73735) (lf 73735)) (lf 130303739076749) (lf 50583239802948) (lf 141304224555201)) (node (lf 3422740499) (lf 32988704571412) (lf 105785658228184424664121374) (lf 3162443)) (node (lf 981871590655615122) (lf 17114325167) (lf 7449960491) (lf 1106020)) (node (lf 3422871587) (lf 745539) (lf 1859763) (lf 139650191573046))) (node (node (lf 10268844169) (lf 11879702699) (lf 47834259308566) (lf 3227913)) (node (lf 30238650343447) (lf 9076653869361651925142) (lf 53332690051105) (lf 3244381)) (node (lf 6375858207) (lf 141300197695649) (lf 16980484331) (lf 116558433779736)) (node (lf 11611185315) (lf 6241787981) (lf 16980599019) (lf 1597519))) (node (node (lf 385031) (lf 11879702701) (lf 123159866671256) (lf 3277079)) (node (lf 6715326495144419672198) (lf 137451705614490) (lf 1153045214564843680) (lf 3309935)) (node (lf 35736342700049) (lf 1859779) (lf 17114718383) (lf 14362574934)) (node (lf 1368201) (lf 1712335) (lf 563017030879117372) (lf 647240))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf124b5c54b0c1525a614e82d092cf16dc2234965881a0eda448c2e105be09ac448445181a60452224c4490b5e11424b1c115057a013c0e6820892c316cc16e495f8a161434436495d893a11024adc59d0881256614e891092af037c06d8874927b0e1c49e4955857a254e2d2844092a317ac2f683d8929f038c167494d874614b24a5c28d04fa025a335c66b010925262828528928f075c440494580ea09224a1c56b1249250620d8440927f03ec17046c38d860f1249ec5050a3524ee26f810e9273060c08749378a3e16842214935870e221a499c387088924c607c82de925f066c0a6492d81f20bac16f492b80ea0532494c0d3088522de06982bc8c1b16ac30685dd0ffa20ac2b288b6924f045c10446c58dc2194e1e286530d89249603a824a9247166c28e4921842a092248fc0f905c12476020804305a1246e2e888bc9233147448bc59b0bf5245606982c092270a9c19382fe92230c3415c46bf834a0a4c35f490f810a0c94486c66f0dfa1ab2485c169121302bc04b4675801e035c32287050ce9241e215844e920b05dc1a94903862e0d42141c283012d223614c888c8d7f0bb41b546478c8e1afc1e249018a0a147247fc7090c9106d62e885fa835f06bc04481b491fb027404d835691f714d429d851a91f305bc24884d491ef106c22e48f5876a027c1d948f381a623c615d85a5088523be2cf861c91db16c42d5806911c123ae31d882e91d3066c0ce87ce8c1318242d5860c91cf09ec10448e58ae21862471c59f0bf9238646c809711bf04bc19d82fe91b3083c46c48dd826621aa46dc6c10789236619c82fc91af08f40a448d58b960b7a434c33f10d1234e31888d18992172431348cf893a1112466c2eb0249232e109830291930c4418b88c105fd231e2e288c58852112a461c19d024123062f185e910a922fe153812f0676227a44bc329112d22f6258861c9177058c453c2ff0606059c45348b984f6025a29cc33d05bd08ce0f9833905b5083611682330a72083245bc5df0bc20f6245ac5c50c0d22ce19a8337012d22c60f98096915f0c243b448ad860e0c243d148ab86220bfa454c2af055a0082453c267012d229624983d89147177430146bd8dfa1af2450c5d10aaa17ea44fc2df113b16cc17f489b8666172c3124899853a0af244bc32b012d223e0f9888f065e0b8e2dc82e2912b07c415482da91270984448c167012d223e19782da911b0a0404b488b8ace1812444c42b0895221e20d8442910b0a2c14a878c8d2f1c2434b488385da0a1c10447e58fca0082440c5050a3d21fe3998813012d21ae21680c88d231bf4348485d82de04fa3ffc085078a19ac38486c08ce710a4235465982d6031407f464f8962139a325c42908c9162e04280570cd21c1432d4589825e0bfa1c7c0850cb219ca018c64f101a0e3c405887f0afe15bc018858b0f5a0a742c482b88b170c24435458986221eb414e872910020d0419680970f8a026418482bb00561ffc3ec8727059e0b3405b81eb03d2003c324864b101219ac35c8505010a14a407383a480630e3c2c0858b0b1221fc327880d0af615fc2b786270b721eb414e8031039a0ae418487c511020da2018c80b0b721eb414e872910022024282852b0062079410483050f262174177829d060a1e4c39488011106025c3bb819900d202ca441c29d060a1e4c2dc872910021f6c17f82fd049604e409d821307b201cc010485d85fe092c1b481630156025a182c30d0153075c15c40319012081c0ff8031061a21743c940318572075c3c985b90b6a1ca440087db0152025c018805d060a084c010813905fd0c1618281cb02720082018c72900c200c412540a98152092a0fac1c703e92206394880105fe1ddc0b1819f012d21fe2e5887d867a189a43bc18306a5219e20b84fe8c9f21dc2d4862710ce193a43dc29710f301a4125486790ee16a43138809071e202c18885af0e5220043ed83ab0afe0a7443c880510ce11ba43cc29d0a0a0c4416782cd01ca039c0f581e910f2152c30448798e5220043ff87d90e4e14740ed800f0c92192c3358085013221a243bc38f0b02181243ac00f010a1924384866a90e70a74327c33d0f591936007864f0c9921c614e82ba90cf0364167438f90ce20341c787930c46202c2d486050a962024437c50503ae1472436c00f078a193438186c290cf18a443587270fb21ffc31186290622172440285cb0f5a202c1c7879310120c2c2aa85050a3a146c2fd860103b207442cf85d30baa0f8c16783c501ca1b2432bc00f0cb2195a1c7c6290c460e3c2b3880d0b961eb440585c9100a219c435c32d0f89219e2a5821f06221ffc39383090bf6167c433438f8c520cfc1c7486790ce039c167438f8c46202c2d485cb0f5a18a42e485b70e52200414e838f10d30d0404b4867859a0d441a981eb10cb0284431c08504ee19a43828698871f1eb440283110ffe1f6439380990522166420a8417100e181440688630b36174c2ea832d0f8a0b34167885903d607a407280850cd6202432586490d82003c1e28553071e146a431c7db0ffe1f6439382cd059e07ac0f480e501ce021433588090c96141432485a7001e106c0118803073a113a430c2f3048d217e0d08191012d217618487c50c6e0a3c1b243d587aa008242dc0e308bd216607384b3062a215e22e85a5059d) (q (ReplayFast.packedGroup 6 0x15e01f805680ab00fc02a43a9808a0ea21d3c045074d0e9602283a488230fdc20840ed808203b2075c04101d5243619e890c9217100c48549078b8a241a030c04700c104060248100820b012408240ff809203fa081c049020507d613281f489ab100c26a439b86f20e6a1cec37907390e7e1bc839e8a230dfc28844d988061362269c40309a5135e20184d687570dec1d5426984d2262247cc40311f11966024865893070ccc31b836a92a31414295492392b617f2449c6390d83132427e42398472279c449876f112608e4491874d01a6226414e895d0f12254436088e9088a14643c146c18ba20a743bc87730e1e12743c086410d820da2491c239137e224c11c89230edd258e33f866f8cde021247fc00f11fe19ea491c2ed06da19043c0849d12461e0a4aec637136924362e585e90c59235e48683209127224c4f382388d830c444a782cd12fa1b0430d489391ae1ec4449875d0472034c44c895d1036100c1ff89ac92bb07343f0895d0b3a22e42a582430496084c03789828c93192400748d791ae08e44b189c18c820da246bc89311ae08e24c2c05b0411235e4b188d70fda1d5c24e80d3029a051c4ef844100d204bc0e68097041e1674121854b1171235e4c288d692c722a444b48938472224c4b187b1137f0ba44d7c32706c5258e1ff840312c626b632084fe92c7206c24e8923103d224e11c88931395254618f82cf02ba25f245cc49d0bf1224e11c897b112d11b624e895485f702bc44942f581a60aea11cc28b11721dc411c82f50e3a1f243e182a713ca11b424e87cf0342217c470820f0bda0bec1ec8141114b15a4123469d8b461472236c2f508da1d4c3b888b913ca0a9c11c871d0f921f0c4ef81cd0d3a152c4528241042623a43eb85e905fe04dc09983d900420fb401d80ad11c123a62e885f8917308e40b3846d0ea61dc417a871d0f920cf419c87d7012e217c2e880ab0f9e12744ef81cd138108e617a871d0f921f0c3b888b9054e279446b814d00ea08e41ec813705f5235e34e88a5029922e617a871d0f920ce419d8097115301a40a64645801e077432287050d1111b645482f50ee20a9c38e87c90f8623a40cc818d093a238404b85cf0bda17ac10783d900ea11b2454c2f50e3a1f243e1877111ae0ce419d89f485eb1dc43d388b905de0bd4145875301a61c743e487c31132073434e854b114a09040a6820f10be1f3c24e89ad12b9229603a89ae8d3b090c492824b04260854037802107b222a409985ed05fd0bd638e87c90f860bd4130895085eb0c443a982f502ee034c14e82cd03ca258a17ac7530622034c14e871d0f921f1c3e087c30e36253c16682cf1132037c0e6869d00ea01a443487d70ba2186c4be84a905ea127436042f58bf211042a5841904860bcc17a821511491b0612d81b90932128425e86e70dca1c0c384868f0d820f142b881ee91731e9c4f987c90e3a26fc4e680af031a22e24e6c7c90e3a26fc4e689fb852222e24dfc9fb11d212744df49ff84260bf24d7c06f047a22a418082fd026e26ba4fdc71d0f921f0c46bc8d7130a27ea46bc5690ac20f6409b88d7060127ee125806913f527f62f582fc93f7092c121892500de083c10982151152025c01083d9025e03bc21980c893e7087c44289f292a325444fcc289012d25460b3816d029201d411a806f1152254418149f393e61e9a4fbc3c50aee1b0438486f893e727dc26d89f293ef27dc4df87ce8d3b052417982408d0f1a7437e868693ef12744f9c8e90e3a1f243e1898513e527d64bd809693e7051c0a6813705e601d4121856107b127c619382e706c927be2e680fd05bd2676024899c93db19041b649eb8afe16624f4c2a70092012c16d49e7864e27724f2c2a713c717ac10a82fc93c315ec31249df81a625524eec2e706c515062f585410a86276431249db93a626d24ecc5b905f9275e1968628939f273c16749d5897612dc3ff443b887610fa4e9c5e9065a0a1431b888d025e0c0417f85b9055a262431249d193a202120c3c085030e274633487050d0926fe49187d088db26fc123446788ce16dc23649cf81b2048a4e6c12f060208d40a149cb85da0d8a4e4c323121b2434042466f8dfa19ba4e3c2cb08bd27160e689c38a96092a180c3010b7a0bea4e0c24b137f152c2fc49bd80d2050a4ddc5690b3126e6188897d0e96225a4dbc0d30e9926d61968368936705dc1b449b1883610fa4d7c5eb07b126ae18882fc92470a744d58923113211142208519135b16742fc49ab8c02265c28c82b892470adc21d8923087e17cc289c5130b4d10ee2d0843b0a3d22c616f82dd01ea22c24d4c0f90245269e198832f012d269608f82d70411268e1a18345012d268620d83a308bd18ae02f80b28c5318ac2d98628933f0bb41b6499d808e047a4cdc32d06d5266615382fe932f17f42ce843e932b106c22f499385260db24c8c5d10bf9263e06c8468931b238c15d498b81b212a423449898a8a08724c3c1df042609024c2c1df03c2260e01089818266051a4bfc4210956116a4bec5d10c3925ee0348199029925e63828645001d1ade38186b692ef0944166465f8e06197a491c49d12ba18042fc82b7124525d62d985a90aca180a447c2e7111d25ce235846d085e13524a9c953057525c62e2896f889e1124214847c92db0c243eb46c98d92) (ReplayFast.packedGroup 6 0x21b2572c2a905560de2571c6c309721952570c0e101ba21d2151c2a3054a19224ddc291082a26ea56fc4c90c952b762f58635067a172c4f04adb8ba22b6618b861c95af15bc2944ad5851e0da2569c4b10c312b4628d85a1087d2b3e24c85fc959b14ec2d34acb893a17f2564c41f08852b1e254897c958b05440ae84e69587120c4be4ac1883e169a55fc25513592af62b88528957716842964ab98af617943114ab78d8614243264ab58e1e1dcc3ff4ab3851e08e2558c55b0de70f143794aaf883a10fa556c8430c6a213a362c6c50945235619988d495570fdc1fd84e495530dd41b8843e954f247438b4aa5949e29b43ff4aa3903a1fbc39e87fe9543172c31343e982fe1952117c22f045a0fa40314a9f80de00ea54ec17906a52a6e03a83f2953301bc3ba4a97904e007c00a801d0ee92a56254861c8fdb204c3f64a258bc2177c3ae801514492a4e2ef85e114512a462b28a28951f104c27f4a2f903e159400f8015145d1f0e3e1878c951b036416f4a8b863e0c743354a8993e61b0a543c15b021d28963ae85df0bc22892542ca63088229d653b8a74950712542734a81808200fc0894a7f8c5e18ec4244a7d87be0f74222437f86fa0dfc2e146a5801e1a9253dc3f707f613a253cc3e5088929de22083e3088529d632986e1094929ce53186690cde1b6c37484bd0836221c22083e3094929c601786490d1929be53184bc94db0dd41b8844294d718f431787d694d31924533c6e5097929960bc815d021d298e20e84830881298625880ec94bf106c20f8a5d91fe03b252dc15302aa18720c5c9d1031529661fe83fb0c31295e1ba83770b4d294e529840e94ab107424a844094a71a0436747ed802a1fb2528c36d06ce0cc44a54a298f9228a2511c0151445293e020803f0221293625a80ec94970c6418d8654949303640884a4783061e02522c7b1003e005400e873294870e0428f4a418cae28fe24a849b0d9128f62068409146528ee32a86bb074d28e6282852c946f0e1c49b4a358ace1822519c4ad096a1ffa061c41f01b6030a518c7970aca289e00a8a26945f00743814a2d883e1102514c01f003a005439047c38c0e1784304856b0ac61f24514801f0f8528ae04286ff0aed28a630386090bbe17842b58014944f007400f86f6944b007c00e87569447007c00e87048fdb007c3f64a218952139a50fc4a90c4d28760b580c50209286e0348240943316ac2dd844a942f210c0e98a158fd6206439c88749427105c31a8502942317444be835306a217f40aa8483097a02841c786ec941f0dbc36c88748b6b0a9c10981df03e2072c2da82e105ba03d419c809700be0a241044a0d81e203bc08f823300be025a505c32714130a1c4e54a07842627f400f49c1851e2702502c2af13c60072501c5ab05fd28062f6849293ef0eac23349f5855e0ab41e949f3853e0a84326420783fe081c16e49e7854e0cf44edc5e905f90a3602d80b284fb09f41468988913b16e444e49d3895a12c436486530ce2195c28485a6939b0abc43540ef855e10b407781390191262644b8097025e0c024aec2ad0605236e094811f08e6041245dc5b10b82113a3fec29d059d1fe614e82cc8feb04f41e947f19026084c10a80150fdb007438847e98b62170415687e586f2113a3f0c20f04261b7404b47df92f2193434486c30aa607723edc7c9042a00543e48213042a1f0e00e87208f5718dc4ae4791811e22ea010c73b00411dd63a387908eaf1c343ab47338e321dd2390c71d0e411c4639987e48e131cdc38447078e861c1a382c7110e091c0e39f87028dfb1d2c37e46f78e2a1bda375c7290dd51c962f0898887b31cbc1ec46d98e5a1b62358c03d0d610dee026837a86df1c8c1b741f5809607d21d5c40107551b7639786dc87530fe41d443a787f20e9a1d2c3f907490ea61b983a8874f0dcc1d343a586e60e921ecc72507b1007e00f83d8802b00541ec401d803a0f62010c7ed00411e463fc80208eaf1d5c01047758f560082390c7c300411c263f480208e0f1fd401047058eea0082381c7f100411bf63fe80208def1e4401046eb8fb6008236ec7e100411b663ef80208d631c8401043d387a600821bdc37b00410dbe1b7802086fb0df401043c9879200821bcc37900410dfe1bf80208d5f1ac435746a78d621a9a350c6b10d411a5635886948d071ac434146818d621a02331c6b10cc5109e3758426878b1bac1e240858dd60212007c6eb001d198637586608ca31bf432846d18e061b42347c7030d1d19f6381867c8cf31c0c33c46bb8e061aea2edc7090bb519b6384866c8daf1c2446d46498e12192236ac7090db91ad638486b48cef1c2433b46698e0a19a2369c7050ded176e38385da884f1b5c21346d18da6109a363c6d9084d19c636a84268cdb1b4421343c58d8e0f12042c671010919a633480848cab19b4042400f8caa003a328c651001d25764ae89da91630bac45849578082255a470c2a711c126fe14789d2935b0ff44fb495f86ee257a45dc0931175162e01f858a913f0a9c44f495d851e25724c4c42b092524862b1892091b30a9c46c4233854e08ca0f6c04303d903a602080e883df010c0f7442786ea109a2bcc3fd0af1103e1fb840e872b0dc41ca457787fa15da260c3fb098112f61fd84bc897f0fec25f439786e20e5a1c9c3710725))) (q (q (ReplayFast.packedGroup 6 0x1ef45c787bf17830c340da4861841e0c0409b8141181e091a10dc34917820a3c5ee87bd10c21c6411c87b3029a01d403781470fd2086a430cbc1051e1c643d8889700d205244308137181f15a42b08a4497832f043df87b10e321eaa5e0cbc1029a01ac0a38c170f7a18f46048c0e982f1e2c1868c16843704dc52285eb0435305e45087b8982b0e1c5bb4c13826e0522608c1d70581303614a836297832f040a683f1181a1ef403883ef028e1e2c38c87b10f56225c09781330f7e223404b87330ba20da415682170c820bf43db85ab0b76113c3d9830d1595303631e86089783053438c87b100ee30344468bc1112e0da25e0c1471782303e09b8a44978318dc3df863d0f7a174432087b70f621c6404b814d006e15f444b85eb04320bf42df88bb0a921ecc5e08aca981b04bc0a34c0b852a0da2604c55f0c11301e037824a980b187412e86189807021437f4c0186da0d9c14c88b293c317944f0421b95e20bf410d873297ff0cb4312495d8bd625725e0cbc100de15a42b08be514892ff6107824097f717b45fcc13705fd2f065e087bd061a1e2a4fec54313f92fde0cf806502992f0631e801317ba18242f1863d0aca157c52281370c0e16c45e082fe97eb157c5224bf3909e0c5c3dc4bf186122cb25f7c55317db127c3004beb8ba22dec0da85fd0aa6125c3ff4b2b86120b0415c8b2b17592fa617482de93a327440c44bd7860605d45eb4be78ad2158454b4be5826e052a5f1c13714012f862e2860293a7295c4e94a8594da2a12506c01714192bb61b98aec94bf0dd452f45b5803216d2061c0cd01852d5624e899093a70fec4e94b4780822d521a5c34b168d29ce1fd8a72950b0fec5424b6994f62da25d4c371175128f61fd8a3c96630fec5984ae180822b82571c3fb15c527561fd89d4941b0bac5064a0f8d62283a519c3fb14652bb61fd8aec93270b9c4c94b6d86e22db2573c37515cd297e0208a5e956b1de455a45b585d616d2503c2ad140d22465cd889096bb15a45ae4acf8baa2b3a061c2a501851fa615787e8930b0a244c24b8f8c6e2e3a1a1c5cb06852d5e2e48b569463159c518479181121e423bdc5cd0ef52ede2e68bb697bf159c3cf4bdd8c7a28d2513c797144d2e162f58b84875701341d54bdb829a051c03781330df92f2e415801517952f662d3852b0a7a15e25ebc267068d2f5610782fc97a70c1c3d24bd18a0a0e1c28f4bcf842a0c0a5e6c38b03b6147a5e5c82b003e007437e4bc98b52112a5e3c02b01ad2f1624e830916452f0e2b186088477019c01c823b07e52f06181832904392c1e583845e977f0c9c15382dc930b07844c24bbd8a962c5a5dcc5cd02012bb625884ad15d9264e5dc8993134d2eee15381f306720b725dcc36506ce0a045ad4bb7886203ec2374bb5881a06142754bb3881a13a25d8c13302952ebe282894c975b2dec59c4bab881a0ee25d4c385071621b25d3c4b1117a167422d4ba582ea11ba5d1c76906121d4a5d0c5d10c312e7e2f4833d0c492e7603281429737012402582e0868707cc1a182dc9733073c3264101818a04025cbc3190aea186a5cac30b11412e4e5ad836297230c9c1b24b8f866a2e362bf862497172a2c3358b89896a1872511c4050806188a080c16b020101460688051022924fe26285e70c4d1dee155893e85c71dec51142db85c60b6a484c16312112e1e20c859d152a124a5c2c5e30bda2a5a5c1c26704d6072a5c0c3d9003a007c1be837b0e1213242e4846f08ca11d407f4b7f853a0ae25bec95b0bf12dee2e9854d0bf52de62aa81d70d3a24425bbc4430b42146a338c6c30ce2175c2d34ab78a0e2ada5bac0f90b9a11cc3394b7383ae1554488859f0bf52dc62a5860896df15ec44d4b6d92f21acc1c94b6b813a243a5b4c25309d6139c052815f0ca92d9e12a82510a552d9615c85a30a3d2d8e0e9864c96c3075c13b4b5f8aca182a5adc19f16b52d76145892496b7063c04b4b598336267a597cb2f0bf52d5e26486350c452d5607283a30c9a06ec2964b53813e026c27445ff887e16742ff4b51870e23ca5a7c1cf16512d360dc82b8968f0c4c18a838f0cd21a645a38497093e1b245a5c2771693174c2a885fa968f19a434c85fd0c02174c2ea87ff0ab209da5a2c18306b12d0e0e982b896830e8c2304b3f8dca12fa59ec5a508bd2cee24b85d50bf92ce62fe85fb07ce2cde24b86c2966b0c440bb836296670d441ac8afb062606143ff4173830a0d62082c17302092cc625984ab0ffd2b5e2548ad6965f166c28d4b2d85820ae4595c0d113e52ca633586550c9227cc06582ba964f1a7415c4b259632146a591c8e305e92c864f985a6963f0c6418d87fe963b07942974b1b816e03a258cc59b0bf12c5e1c0851a93df0c2c1a8466588ce11ac4b985c102ea27ba031c6690cca018a586c5d716192c5620d845a962723bc1664b11871627ca587c429088d2c362ec87fe9617013c584c27104112c1e2d08528960b176430c4b0381c6253c2d2845c96030e8c2944aff8bc2181a4c9c19f13251a96352830e95af2b5c3114afd81b212a44fb4afb862a2be60be835295ef05dc09441c784ca071a57ac1db05792bce578877513ff0ab44ff4af1855e04cc17f41c7838e0872141c29705052bbe14e8317059d2bb61d28aeb8d761b0a574c5c10b62112a573c4210846) (ReplayFast.packedGroup 6 0x205a5a1c7dd07ea310a37ac3090f9220ac61b83e7043e1f7439583f50dea204c067849917b21b0c55889f31686193237ac3090f9220ac61b83e70ba2240c59a84db043e072c3ee872f0e560f3c049808d07a20f1c61983c3090a120c1718c050c3231140e682b50486092c2d3806f037614543f0855b016a195c37a4c45886a1f7439582b90b460a7c15089f312f2003c37886fb0d661a4c2ad85770a3e07b41c083930a5a11241d18471102d310e5ec86c2986710d41f387dd07ea26ae5ec86c490470acc10f84590612072c3ee872f0e560fd41e78093011a0f441e3881b092e127c24e82e31046167c2e785d3188a0ae415d86c30f6207340158679166609c4121824b00de1f8405a8af101ae0c4443b48238566206c22c8309103e208c4008505179a26ac6214459861230cc40d8403080a263430085fd1322238c2e7859d0baa174c622882b05721ec457d8c4706220c4c31685c91046205c22c82cb08be0e8c4004c4780561f7439583f50ff21ff40dc80b70fbd30ce3e489911055191e323869904ed301e145859892071f7439583f50f9220ac2e883171206187430d81b513220d4c29a825507ce120c52d80a10ffd2f662a6881e966b0ffc20182710b2a0d640bb84fe8f93072c1ff8403080a18d42cc862904e20c441a844598e560fd42fe88e30b361674168852d17b2116438084e70adb06141c742b383960ffc20287c9052a207c41188010b3218dc320863d1056206c41385d10a0a1f241e783d1078e2cd41598b79179a1e5c1718c430ada30cc4e6c1e1180d15b61e383cf07a20b8c40985050fba1cac1fa80b50266273406c856d057a074c324864d0ca2311c24b849f0ce212c45a04c478ba21cac1fa88e90aa615344e9897d180a139c2728153014619aa2b6c5d10802100c14e82b10d3a1ec42fb82e7176e15b440b4c438fba1cac1fa8bad13e60aea619c72f0126023436e87e103be090a159c5d1056626ae24b85050fba1cac1fa8b79179a26ac5d68b7b0bf627cc15c85a703a602ec3ef49ab8bee0adc48042b38ba214143ee872b07ea23a42fe85530a9a2f3415982b70b4e220405d89d312fa301427384e502a6028c1d689ab151614b40f48648966b1274565838712660adc44049f18802100c2d485af08dd115e22b852c93af11cc32549ab8e560fd446b456d896222f459a84e6846f0e1c29141cb8ada0f3c2b38be7046e072c4f887b1103e208c282854b0fba0fd448085fb0b9e17542e9851b0c020f8c361802f07021f7439581d310e2193421e80b710261ff445d89aa839708dc2b683cf0ace2f9c62189f10f62207c41185050516152c1e883c712020734120851b0702163c400893d102630cc3e482b105c6275c037882b0ba2169c20c844f117616b42d581cb060604cc36e49f18a96163c4f84c45880610142e8890d105527c614589f0988715b41e7856717ce0a2c2a5858f13e20a2c20281fd03ca100c3d887f9062218a44158c3706ca1f22620c5cd0c9530fe05b82d0987b09d43ff4c35853a0c5c166456d8f2e30d41e883c70ad930ee36b827304ea19aa61ac823079e0f4411e8a2e944717743178a22846f0f3c1e88237146228bc411823d8a9621ba11bc3d1078e15b4413881f046e208c2a5858f13e21ec411e87c91867141410f87dd07ea100c20288010a360e1418485fb036a2dec2cf85d510561b2431486a106220b341a9835104a2028413b423d8a9608dc2c789f10f62207c282823d0fba1cac1fa89d710561744400829d0b4e240449e851b179a06d42fc81d3056e0e1461a848502ee30cc3ae810f01b6038c36886510ce1275e201840513ad30e615280db05a127c62018405121a20ac61b89f10f9130de18481b4986b0f3c1e883c706d20bcc0a482e298670f3c1e883c703360b8a618c83101a61d92452c9fb114930a61848b549317168c16648cb9316187211fcaa9019e1922009c0190026232c11f8c2917cd08fe109823f03be092247fc0d5019e23fc58d4a0786121e9a11fc0190026232c03a823f140d30be5d48b6c93f3084c00c8013119627e4503830100ea04bc00c89fb130d30b612382410a96073428e4c2b8bc622d25c1c2ad04260bf4181816d003227ec61549f9803208fc61582fb04c205240b689f88a1f143c1ab495d853a253a287c183115e0d4211fc2130032004c46582ad00ea01a400f889710d2143c4ae85eb02da23841a38b8304da08fc2a44c2b8426006400988cb055a077c4c38a1b00ea007c287895d170605b404b4c298ad6158c00f4c27828e052c0558076984b004400c86ea919704dc2f689f51195307634e82bc9833034c22040cd819a28b24edc32d13b5303e194830086bf178c303421b8e321ec410d819f112e0d7a430c5bd171d0d7e10d87b10e32063c4468b5b10c21e2c60e87190f62086c5ad8c0f113a307c3df818f111a21841808217033e1e2c0d187b706be30942f18c18984b1c643d888a715e216c439986070f7a0c342e88acb0f66052c611c0371175307e2f48b8e981f303c10d8c1f06be18243de818f0e321ec45ad888d10c2306c3c54c21875611ba60fc21b0e321ec45ad818f111a21843c58c1d86ca18f460c4c1b861a2dcc3dc4c0f843604dc38c87b116b6063c44688610f16303c522856518331ee45bc87bc982f0c344504c0f8a9617ac4fe855f0b72)) (q (ReplayFast.packedGroup 6 0xeac07d8b9b176e1c1402e811f02ee224417d80ab0f0a1ddc1a98783060e0e1c440893d138a1db25dbc43508f20eac5d2c2a704d703e42e682eb17360b7c1708bb701f607c4135811f00ba017c1be8ba5012d332626f8352998f301427384e514b6028c0c34cc5869a139a661c5b311c133061b983750fce12c422d4cbf8dae19ec6524cbd831a050a65dc09b13a132e63c28cb787461dda65ac041008a1182659c5a90b663242657c30715f2329433f867d0f9232ba658c27506b132be57c861f06a615d40c2866e995b0ce416d826505f926f600b8133137a025a655c83f079e20d264dcc9b0ef918362e2860c8dc71b8c38084a7078615da654c5c50bc6051c30581371521329e24b849f0a6a26b257cc31b15f1329658d80e9017e0aea651c4b1162928ee1fc8a3a99430dcc5d387e6993f010402289950e692bae25888bd174e26c427285d70bb20e9c1ee8aea993b0a840744c9b96aa1e1a64cc5351911325e12c890e992b000406b4c9380de1c42648c5670c15323e038814c88770e1c21d8932991b05f42734c8b8bc61812644cc05135a18625dbc119176d321e2158be291bb0a9c07888dc976f066444840fb886203ec06488f9176d32160e98648990704cc0644c818cbe31fe1da88f500a931e663c862698db005400f8c6c98fb15ac6234c7b80b206640904c7989a2025a63bc5e915e131d623785e109a931ce0d28193012d31c61888352953f017454f4c6f88e6231a636c01d0ead31ae0cc809698d3005400e801f0e0527ee00a89fa98bb17a462e4c679736268c4584c65862215bc254862898c706640944c6183fe049a55fc535157d317e3a587d70bc60c1c3c487a518bb25ec4704c5b80b600ea449c4710346224a62cc1d30cad08762b5821c98af1f2c184883498ab013c1da4c538c5e181a628c1371889313e1f183b2989b0cf415382e4989707cc04b4c49828e052c0b280ab0365311e00a801d003e1c22622c01d002a007c0104c43881e1392619c01d003e301e00a8706980318cc3034539854e14e25ecc0d902252ee600f86ea9523157c5484b93809201342354b839346189c31284d1170315fc04b460d8c1a181a5adc15b02252cd61298b2894a7079418882da94a30c444684a238bca2a5a376c6ed098122960ea8b4e811b02344524a0d811a2e0a503c08d1801004e046801293f302344fc4a05811a2e4a484c08d121127ee0468b80932702344c94665811a19924f8c08d16b50a0e0468282937f02345284015811a005200ec08d003926e60468a0493570234506494b811a252a2dac08d0b6909f6046827c931302344c4401f811a007a4d3c08d134d0bee04682fa934702344d14869811a21a2459c08d116525ce04689be8f5702343d5496d811a26e2458c08d116124c604689fa91230234448492d811a25ca446c08d111923b604688ec914f023445348e1811a238244bc08d112d025e046809690bf023442f490390a20c243e94875940e1ef2415c7a5061a2152413c8ad0faa0c343c648238732112240fc78706121dc240dc96d10a9205e0e987de8b871e9c10dc21b0edd123e24785c2902710bc5f14801834205323f0c4e707be13a23eec2a705c11ec61c389288f2f1734153892c8ebb1a9c187472b8336282236ec0cb01a2195a030c0610411165604d83b888b30e8c22d4405837221d2201c1b905a10ffe037814a87eb0b745dc82da87a30ba40cd8362879f12c447b43c780de0532159c5090385072e06c8460812b03c417040938b9a24c2046c459104e02340e5863b0c11023622c88270bc60fd40e583ff080a301c1e383cf07a20acc22c882705c60fd404683490396025404985950c5e0d1c57889ff139a1b72046c8270396178c046860b103627c42e280d901f2204c3ae840181a624e2046c08d10361cac41582c3102e12c420184e703061002201c72b105612c40e682a70bc6072c30585a90b8a207c40988f701b2100c188872f85ca07f416f4403896222f4477859b057a10f428f44019036205c25881cd0bc6139c0c2817d080216942ce82b9069a1872200c4e50396117430581cd0b8a207c4098955080626c2046c81b0e5620ac15381cb011a205c20085950c11100e1c3838d14a62c6a200c3cf07a20f1c17181cb0486084c12584b10bc601bc36e813315e20c4445e859d08ba036406485af0c1502360e5872f08020f3c049808d07a2100c1e38bb705c60a2c121824b00de1f82395c5cb14451bd62f1860a87eb0acc3cb881b0fba1cac1fa8403080a0c1c37a87b1103e075c15c82c10b3e168c34e851f0aae153c486802d105627cc36184ad0c3a1f26525817384ea05ca37ac30716fe075c40f4459856611643cb830916e6207a22cc2b306121f741fa821f08b2208c26d87c9120620ac3d88c3707ce1bd44008b35058203544d54b3583b6207a400c5d106121cac1fa83cf07a20ffc20183c707861214241849905c625f4602861910260c6c59a881717b213ec23b845b0eba20041d180510aee05fc6014bd982ee06743ae8b4381a2045401382c0966b1004201847118811bd618487c9105630dc1f385d112061ec459a81cb0fba1cbc3958401079e024c04683d108060f1c37a82bb0582168c14f82a113e6073400786fb0d262d0c1e1848305c6301430c857703da090c125852d00de20041d187e1176e) (ReplayFast.packedGroup 6 0x49602c80fb19ca20e442281250b8a09ac22580d90832117c1d18806824b03ec67280591072211407d8059105e106c40383a308be0364466804f076a0e1c42140ef85d633b4403405980b222fa056cc290ee9016602c80ad024a326c66781070efe12c407780d91765049607d844d0b5216dc2258059015a0bac07d8107024a011c02f889101b208cc04b818d0245049602c80ad14a6049406c84b119d2330447b8cab196a204462b8cd89123294c2588bb3152a312a092c2eb01f60492226c059015a0bac07d8cf31736113407a889100be33e2448c44d01ea0bac094819919f11136175812502462edc02e88910b621704572844c9737294c25882eb19d22a56676880d1852200a529ccd11059016602c88bf8fa602b43e6866585d612c467687c485c3171422540ad81f6339202cc0590b8a16a42d882eb01f602b43c18a530f0a141407c866505c20e840f2852c815b01642d585a90b6203ec1758b9b1776318a02cc059015a1e1425882eb196e072a056c059197217343bf4059997216dc07d844b195a173417585b301f601644198c4b01b222fc0568117808e049202cc059096233ec06c8117152901662e682eb0b6617bc07d8805105a045c1c38cf1152a33d40248058995b03ec65c85b7089632e44258cad022f017c02385cd0b6616e417588df012e08cc19c80d901e2045c65784b119f532b62e682eb01f620ec2588ce319f52a5617580fb024e06642e685b30b72041c46f8cad152a21fa67dc8f708c20e8c4014cf99776025a67bc3810a45338e06c812499730bac07d83ab0cca338c65c877e99c70bac07d8cf319c533d641e89470f35338e17582a71776178c631c8df012e017c6314cb985d60a9c2588ce301b20b7c1888cb9174d294e529877e99cb0bac6724cf38092012c3ee4cf181e20492677c4b119db0e8c0e54ceb8b3e0ae2529c77d1972328a0e5c1cb14a5199607c866499d320cc428890316a9339e04c88e080b30a9c67088e100b2318a65ec12f197933962e680f907561992056c2a7024a048c65680ad012d0166470801300b21c22670c5cd01f2049409180ad1121337e14f8cdb87ca2db266cc5d10962264424f8497172e2e8457c85710ffe06141ac8ccd814a13a25e9c543188d2a0e2568a82938b2e14453411b8df215e207dc0fb0fae2714420869f10a6203c1d1874b05d6036407880f50236117c2d285a10a5a079466c81cd17a60ae437e8307199a1e9266cc74b050608225e9c1cd03c22f4c15c469f8f121d2c34f4cd7884602dc22f4ccd83be24c41044cc38e9633324e2c7890b9a03e44e24bc783e608224e2c2eb176e0a9c11989c506762e6c04b40fb81f621141758bc701b203e407a811b1985332e1a98351014209cc4e84cc390721f3c39d880708f20e8c22f85a50b4214b40f282830412073415c8309194f335442348b1976e22c25e3c26b0f0128560dc8a14963b0c4430b8b1d05b5225619d8894974b192434681ec84d71cec34f40fb81f62e9425484b10f9a173407c83ab08de17041358770974b03ec3e98ba501b203e43e68b410f892e9607d8ba50ee1294e22d859d0b421874529852c974b03ec38e869e9697017466548b1831a025a34fc2eb176e08cc4e2833b012d03ee07d810719ae2e9406c804901f20a9c5d984b1107e20f439a87e70ba20c242fd899107ce137c3bf835906a62e5c188869f013209d44588cc30f351a7e25a83fb010a28cc34f8b4a976733045d98851120617444c88ba1036a30146534bb399822ecc22e84610b4a167421183f907461864406857106122ce415c82bb0cf22f1a5d9c815107e1cd440285d1061226445d08b9715f2127c24b85710ffe06145d94ba599ae03ec1d58ba508f203bc2588ce1107e0c244c884df06a60c444e240ef99b6338c3c2804105d608cc161810701de207c57c8ca50cfa0bac66c8311112a1c1402e811f02ee29ec2748359014a292a66dc2eb176e08cc4e283110676025c4be8746938b0bac5db88bf13892e965d28cde99af335c07c8cda99c71dfc66eccb908c1335e07d8cd719ba33862588cdf0efd337666b84a90756336c2e6846f0b8209aa66bc0fb19ae33544194cd781f6337466f847905d608cc0778cd68c8f159c3b640ef8586041c00b80b5135603bc0bb809714f6026427487e10c8e0c6c18c877f196a0e3c52586cf0cfa103c0748b408c8f18742ce86470efd335e2f182a70b8a0bac0838cd906220c6c18c889505be16dc382802300ba047c0bb8a7b09d21f8422783810efe32d466b87910361335e04c86690cb61b2c02a8cd7081d336666082eb0c3a187c2eb85d907fa15d466c811f02ee0d5c27487e106a6029436483070d4209da66cc2eb0466011c02e805f012e0cec44a86eb19b21c2266fc4730ef933761d58ba519b7335423c4cd987462e9a66bc3a307691f961be87e499ab1714669c5e30c0e163c3054bb780be2eda668cc29107d333e6148786999b0bac1198ccb823e31ae0c68c6a9937207c64d4caf85fe0bf409b82170432311c647870898970f3c41e4bb78332047a54ac2c30466025c00b8011003200f439687090962106c659845d195e1bda4e2c9e918960b6a323c4b10ee61c3c3bc845d0c3a187c1ab87e1195e175c2ec85750c8d0bee20c859d152a11ba07dc2a705d610d423c80f90b9a0b7c17081f10622)))) (q (q (ReplayFast.packedGroup 6 0x4840bb818d06ae025c1388bfc89c7138c5f986a7062233cc3c685e313fe1c743b88af10e4232441ff897b0b6204bc64182fc8d4f1fe435384b11946187c29387d28d4f1ff43fc81071482323414e871b0f821f1c2f787d10d7a239c067841f145a259444c82bb0a2e169c2eb830f0d4e28fa646c1e90fa5290652087c49317262c17d83711361262e14e82bb01aa262a564c081096a2b22589c357176613aa17dc31709620bec5894c25896a32325ebc35709d6095462f4bb384a2317a5c5c35115f609d4139896301d52a5606782ba83cf239c07581e712c5138e5f98317023a17bc02782d315de30d44b580d909c6328411f82fb0f361dfc00983470e1201740f0806f024224840a58177026e0d5c00a827112850bee18b896b05a612c465782fb10b2328c30f8185074628ae12d8a2a89c72fcc57780d9023a013c27185b10b5216ac2d7846911f22a52564c96b147e1a842b6835715ca09da54acbd705fd138e5f98317023a138c6598c910b76173c465498b862e25ac61a8aef05a62aa45168ac501d6239c33f81e70cde24160c283571163029427544e388a62fcc08384e28d7b035457a44e3862e25ac61a8aef120a1e7c466878f0f2625944c581db0d790bee18b84b1152a328c30f88ef0a4e0b3208ecbf30bde013c17d84e30f962bbc06c877d00260d1c38881e100ba01bc01d8011023a0f1a271c2fb17e6138c23c871b0f821f1c10f829d0bde013c08384530f8a22c40e687d1070e074c0ed877112ca003c47386930ffa0b4418e81ef00260d1c49e87210a9601bc54fc885049525960678ac891cf195c32886490cfe03ac040807b158a2e2c2eb8a3e91631c6c3e087c7057a035406787d1070e10ec5d9851e89c7138c23c411d823a22c41cd827b1285138e2298bf305f617bc0278aef186a03640f2896519ea239c0e68c3515de0c5c10f810709c6309405a80cf083e110c1c083870f06004c54f870289c70dcc1b88aa914da0adc1a984e3076533d62f7802303b61e0c00983470e05309618b896b0d79259618b896b186a079457780d908a60a7415e80d5019e2594473496b87fa0fec30f48e78bde1ddc0098347184a1bac02e81e1078e047447388b092cb087c08386bd06e20ddc28f87ee8d7b0c5c16986bd010201ec25a817d158a2b641ab85d704ee1a8451f46bd81d619ec33f867d0c921af40f381e90752195447e896485f72fcc14e810705f61f2c39887e30f320c1c15d8aef16fe02dc0e781d50ce90bee5f982fb12d633ce38d87c10f8e1f143e881d7070e226411b851f087603540678557092a2ada520c7c10f8e1f440eb8387131525ae23c8453020e24161838317053a0d4c15d817d01aa033c1698aef16fe03ac0e781d70cf61fbc32442fb97e6041c3c6878f0e261e5418b84790f2625ac2d4879f119a262c0e981db0f42114c57780d9186a0c5c14e850503d60eac48282fb0886169c06785d7148125ae3c985e30f3e1e844b5893c99e307840ef873297e7013c3d9804f0e3217bc5f9876f0f16004c1a3873303c201bc0a6897b031a339404b4ce9823204744588ce584f62ff25f9c7a70f5e1ea438b830715f208fc18c8bf303ae0ae4160829f054203540b9c64902e619aa11fc30715f20d441a9827304ea1954335823f0936137c586861c847f254c06a823f19c727cc0e782b899a3157c62248cb91961ff2666cb9b13f21c82664c5c51522182a661c9f90b8216ec215842d06fa0bf44118215002932e63fb85d114ad32ae17e8cab060532be258831715b2167c2ce85d70bb20b3442c845b0c3e13a412d8527081715dc4d6870108160e3a57ec2cf15fa25f22aec3e10ab932b62e883171322332456c4a2d819e28b2655c16d027d32962af87ec868f178c157813315e20c0c1078347028d2f3e1578133179e0072641c20f012d318e55b851e98bf0294431498f830a09d41ab46f38b720a6c2e0898f059d1576379855c8adb05f42b642d38082010c1694c558bc63242625c03707392ece28485071481262e440898a97370abc0798058868f059c1a34905976a2b143358655120a19f400180ea963b0f9c2914af7826e051a575c0a313a12b960508ccc93170e1c291843b0a3e0f9c24a859b0a0e14244c586c30c36096c34781ee952b114c6508ca3117a0fe41d385d70bb22bac35c849b0dad28ae56c88ef0c3e175c55383fd1455241655486490546107c16780b7088123363cf88bf870e1e4a34fc5a70c2614aa226c5270c3d03ee3d98b550f7901662188c82809f016407d804f089a10d44298ce51082203c3fd8749020e0e8c34f80d908be16942d0842305760ae42968891805606e433a44dd853e0a8433a444d98be206a027c059009e20da135cbd1109d013e02c88490f120bac3a588290e9203ec161810710a63394420841b04d6013c40783a308b626541db84b301b2137420684411636048c33f88b1049a19ba135c05901f61e2467288410836214c66180d9024b117c1d1880e81df12c41758cec80b3016409288470f9e03ec077882f061221141758ce5107211241c088070746315413540ef8ba221143e78b9706121ce440c82eb01f6339441c80ef100e12ec1618107074609ac4ca804f01b232941db8b1d0cfe0d4c051866e824b0164092878084d733b41d1826b01b22c1c30b8af706a509ae58e8905024d) (q (ReplayFast.packedGroup 6 0x34c06c85170f3e004c6598615057a073420283110f72178c15389e505fe0b7c172813703f2250c634440594f623f448284b5080a2b22482c35704e207343cf8905016a1c0c03785670495241648288bd0c3603b412a8962920b126c2eb8b0d147e09543408a610c3d18562d2829f054224a4014864912f219ec359839507620ebc2748ca31499145e0c18a7b01a6100422884370d7a0af40e98a0d0636297c49489050a2e2d4c30a85a6941b034c15e81d30d7a060c53d840108a223f4482859d1712297a482c7b11252015c28b865d0b4e175c36b44378b4a0a7c15087b112520e44324865d0cf6015c03d8a6116a5093e2f1849509360c1c2f7804f0ea21d3c3b280130d6a0c4412781cd05620adc0ed81d3086e02d43ab8011118f2384144855c886f1d6c55b864d0d86175c30d85a70a6a10dc5bb46b58bde004c15385e313ca0bfc57881370eae31b40f08b5c849f1d6c24a849b03ce147c2d186bd12ca2ada0f3c3870eb10496183804f0d4e0d1c612812505860c5c61a8aef120a093c0c1875f145a0bec0f3424f984a2aac58941e7853a2aac3b286bd03cd04960278c25024a1d443d9818308a210044ef8c19004e297c0e987b8824b178c0278125060e1a9c1a385ef054e237c35a875f0f32060c46c84eb09ce21fc20384a9051220c464885af17c61484188824f039a15762b388788a430a9c2f188df11b221fc2f7801313ca2bc417e87ed0e2215ac1eec23b10f1093e0c184eb184a2aac5eb83570c362ecc62f859f0b36175c12782bd0aba070c06880cb0a420f7461746b5984a28b4463818308a2100406989df183213ac0138941088a297c53e80ed0762074c33d86b50729231e02787650fb60adc49987588fb710ec3ac4725937a053403787568dcb1764256861c8d4f0dd41b887e312521d52202c5d70c390e6e1f18b1c868f010439884010e1504962ec84ad198a1872056cafb18762cca027c405015a1f5c02787bf068e215440d84351092213c1cd849f092e0a7441487fb0e92041c15d8afb16fe2dec0ed81d307fe2ccc36b867506260d2c34686e5017602dc57282d1098204940f7439b909e212441487fb0e920a7415d8afb16fe17f43008b7b07fe17542a9839a89af2bec5a48c3d16650ffe01587fd016e0ffa202c0ad009e1efc4248347106e1f5c42a849d10521fec3a4881b053a2a544a98b7f1596265c57d860101aa174c2ea83e507fe0e6e36b8b3306260d3c458866a868f02b43c480ad068e20dc2e285e30c1615942af8bcb11222bdc09b872508e6063426b4347815a1f5c424804f0f7e0a742f788290ff61d242f18789068e0aec57d8b7f01aa033c0e683ff06220c4c57881730f4a004c1cd86fc82e7073c0b943ff86a20d4c3fc80a104a210121a3c5ef0fae0c1c3d28013068e1bf40f0839b80de24841ff8b5d179502b6056839b0f9e013c3db88470e722064083811d862e0c243fe811d18690e6e05687cf009e1edc1cd85e30d4e1f6c2f185c51122182c2b28cd08fb70a7418b847310721ff461a80e501ce0aec1a8835316fe00ac12880a114291a9e2e287cf060e32443ce439b809e02b43db87cf062e1ce440c81070ffa30d408e83070f021e741a389f9004201740f0806f00762d741cd411d86a20d4c12880a102a22742056c0ad023a013c3d386a70fb6231c3ea47db941a1f3451583110faa1dc446285b10b561f445bc878d199a208c17f82fd026e1f6a515c29d0faa28ac3e64a4183ae2dfa515c71d15f928363ea84730f9a231e3e284b1118e246a448c5c511111a9e353811d0f8a013c3d387cd09621c6c3e087c7112205dc3f084e9081a2834463c8c70fa5283625887f90ffa22f430f80e704b62c32448c11d112202b2463c3a308c2116c1658aba912332a43b846a798de02b2271c6570d8d047608e80ad009e138c056804f023a1a9c4638a0d086a041c14e82bb195a32e43a28890941b0c2440f88270e8e27e45cd877500de2bbc06c89f711f2052a463c7bd10ea1dbc50c8449036a2e6c3dc854b16e61e2c506828b19e21ccc01b824a8d4f11cc271c435020e138c51583090d4e20fa271c7170f521ebc3de88750f6a17444c884b119b2127c24b8ad3193206d208ec4e3148204740568435020e231c51544e394820474056804f118e138a529cc550ed9290608380ad086a0474239804f09c628ae18b829d123a0aec6508891986a2bbc5bf80b71121138e18384e30d4f12c418b829d123a328461a896b195e21645d3861f030a28aa271c5c518aa1e6a08ec04f015a17142f1811d0c1632442a587b908f31e2c0eb8b26823b0c1c648878a815b013c08e80ad0f661f2c41a8309195902b608e804f153e11e427180ad062e328417d8a52815b138c5208317193630a45778747015a0364353447988f22a7e3ea849d0ba21dc438d87c7020e2d5445c8827061a152c4fc8cc709621f345cd872100de078454f447989c6333c5208479015a004403781e119d2333c52083c70159290618b8c290fee1d14412823f0f4502b65cd89f90159138e3d38c290f790ffe09b83fe823b2fcc08e84e30f962904258831710221f8c398804f0ffa32bc0738185186a2e9c30f8a2b8a4e28aa520c82d062e204439885ef020e0a7457780d90efa2e6c5208799060e2e2c05b82ba9483004c38880110d4f01740f0806f18f6) (ReplayFast.packedGroup 6 0x174430d86a509b621941a88a1184aa2842432c991093212842e8897d0c360d441a984bb04aa0e6c4324a3f88360aec16085a3053e0a8429581ed14e2110a515cce510bd145e2eb85d90b3a145a50ac03f197518562508614923f173448f4a0d853a0bd24dbc01d002a2ee22efc5df0bc20b8a4d0c56b0c1110ce2198be293172ec403a88a492c70bcc0a1494382aa27421f4c17907d124e61b883770a35241642f814891cf2e145fc8a96918f00bc4f948a5979e17ac00e487b82a20ffa3f8c0d901f2268441f469180be04a2308c5050746106c16185a70fe228e45cb829f0cfe1a440f641cb8b3618440e547f188360b0c0e585a7132a12ec64e46118c2214a23edc37306ee14a23e4c41b08b11c9667683a30d9f185c58346b5826631245d880c900ea16ec2198bce8d4b183c1a4843500251a262a685f88c2b154c2fc451794ea256a287c25510c503362b286088027013c00987cb019a1f5428b850e8ae717b409b89f505fd145e3e787530f9612742e880d31172111428c87d08a1f013c3e787530faa034c2364401871e28cc3678c42819b004c20081cd019a0c442f1877115e21f440eb878d110a159c4ff85170495101612c852a8803004c3e5804f0ea6034c15e85a512521f441c387c4819b004c02787cf08021f2c3a980d30e361f04066850f057621c447784df0809143e00984010ee207342f7871d0e361f0402787530bc61f440e981db03ae1e341878567071a1a8c3d3864d01b61ff2066c04f0ea6034c4a98445019a143a290c44509d6045404f8a7d0762103c02b86630d9d143e01785ef0e361f04287451780de1c82287c7d103a6075c35244378d460c3a202c10f022a10dc3e844018026013c3a987cf0f96034c38d87c113be0af444c859f0b4a0a7c15088ef117a24a425a84df08a2043c0148a5c87372d2461e434796920d1a1c6c87b11c10d1e4c682bb09322a22127c64d0dbe129211fc5e313f21cec6228bcf124201bc1ea41e782d22f8a07dc38d088901662b5860a8027013c00980590ebe20bc39887e31022315c41a8183195a0d643be80fb04e20a9c57c8877186e0e6c2a58225039a1e64121892510f2083c3f8887f0bda237a02cc013009e01640f3876310321fac39c884701a60aec59185a5053e0a8424c84a1058224a461b802f0a3227cc4bc86c30d122d240ee41e783ce2f1406987f70e8a08fc24d895283cf30a43b440598026013c5d1830901a6211c3fb8745104a060c49c811503ce0ac40138059062e0b3428788fd049d01660c180d3022a0c243fb8745104a079c52a805906360c641a3802701a6111427583b1013e162a02cc30901a6295441287450fee0c1c02c83478936145c426405983063064612859d00b1079e0698183022a24e444c89df057a126c0f342fb8b4a0a7c15087b10c92197402b405997ae186a009c04f00261d8c40c87eb0e7220bc0698059057621c416089530b4a1edc53b8929005e27cc17d8a4706a60d6408a809d14950bee36f85e30e761ce440c85ef094a120c42188ef03ae292c673879c80b3013c3b185e301a61fac40c85ef060e1e043ce805910860bec0e681db03a60d1c17787b7062e30d457781e507b605fc4ab825b0c36187c2ce85d715090f6e08a8b0b06ad0d1e0e685e30e76231a17dc78101a61cec39c87eb1032226415e87b70b3e16944708a77125202641c889f30dbe292c25284830c390166027876301a61ce43f580cd13be30644a084450b3a107401780590f6e30d457780df15b206e45344059860e1e743c085e30e761ce43f58819009e1d8c47080991086074c32686e71496187453284bc8027013c1a386a700b22be417d80130ebe20440c1887706b20c4418b82710f660a9c1cd877d1062075c202879887370c5c0c182b905822cb414f82a101a2292c324809d15ca19ec53081128027013c24d823f00261d3211fc18308a221dc17a8401062e079e21b86148027013c3b2823f03ae079c3a780130ea108fe027875b16fe0ae41608751053e0a8406a864d047e004c3a742fb809e016417d877d136e254a17dc04f0d4e0d1c555805915f20bec3af818310ee178c1ac84eb06220c5c18c827116d2029420387b3054e0bfc09b85210f32229459642fb809e1a9c1a38aab00b2254c51680d301aa0bec1cd874f0026262c3a840138bde004c2f182a711be236439286b502ee31c21cdc1cf0c9a08fa17dc059009e254c06987db186108fe3e4823e824b27cc15c4059809e1a9c1a380590e9a1df43bc818308a210040698a83024a126c3c18517062e0a7461a889906ae23f435e824f837209444ab41258efa034c0c1845109d611141d8877680b30c1c02786a7068e17bc092824f0ebe1e640c185e30026324441885b105f60bbc3d98c3515de038c0f280d9105a0164388806f130a05343c881b285f716bc2d885e3102217bc46c88df10fe02641448069080a0c4417d83db0fc20e6c25481cd17c624843f644058bde004c2f182ff15e20bf409b87110fe207844a142fb8dca129c37086530bae187430d84b50ae619ba127c24f062e30d4577896b03ce060c22880d306ae23f444c8251004e06e44ab41e795de0c5c4b5804f05860bec14e87650d7a10140e988e703ce2592202c29d0d7a25ac24a849b1132033c21e8c62849f125424d83070bde093c0c184510802))) (q (q (ReplayFast.packedGroup 6 0x136c21a8349020e22b40698309103e1a9c5278825109a145c2198a89026e17b42838311062e2fec15388748a0f120408384350d4e034c30e8b871252306453b8a85072212942838b210dbd10ce26d8107086a1a9c06988250a2e27e43a3828b139a1dd41578133086618741888bfb060224144dc443393f20a2c4e68775016a034c2548a630d3207341218b5d042a10cc54b4699820e10d435380d312aa0af42d2829f125229dc1c8824e8d0f27e43c5439f82b2072e06a818983aa0b020acc64d13e6073c488411d8cae04743af877d033a056418381890f31056608e865702b2136c0e5879911d628d20e5c11d10621cc4408839f0cae136c51f4159823a0d2462b811d106a17441cf865709b6291c08e8158831327e40a689811925056641a88a1106104761cf865709b6072c08e87b902b2213431d8a350f3e0c1c538415986121fc208ec1590cae04741cf830703121a620acc865073e195c26d8a9905a625ac1a8835301421a1c0ac859f12ee274254cc865073e195c26d8a7185a625ac1a9815919950476432839f0396047432b8a7115321e1c55787a305162034428819d127a2f442a581cd049601bc4fc89810ee92abe10f88ac95330c24538c7f10e8a1fdc412887a8fe3136c3f846878142186c52d82550d0d1fc62e882d312d625f430d87f106a121961cf81cb0cae21940c487ac90cb1ef43d487170f5e0d2443a8864948b1264557411d8cae1d4408e863b146a1d3c4d4c307148104763ad870b09b604743b441cb873e195c26d81cb148a29c439e881d0c760bac3c1819d146a1e7c1838ccb06a605540a888f7135220ea538c1cb073e195c0c48a71060e1a62538c69906a225ac26d81d704e60ae447787271285062631d838712ca0624533cb71070e08dc15b8b76831318ec26d8a3516ca075c389878f03111a6631d8685946a1e4a0c4c35106a62d9405081d303b6075c4bc86850d3206240408276948b072c1cf865709b61c2c3ad87650c7628d43a78307147f075c66583530572167c52d41cb873e072c39e87ef103a28fc42647f184aa250a0e5ca45073e195c26d8a670f0e067417581cb115a27e44c0877510a2203402e87f1023d072e1a88271033a1d1c0e583390676025c20b862b00d2317c3d14a678ba20c244508a478c360d441a982550142296c343c2770d0e0622522c39f0e161d543ad8769147f0c24432492b802e00443ab439f873e0c5c1888657125618ec3b7860906be30242b285b117f62912495c65706220e7c153892b128b1e0c31d8bfb0c123024517492b873e0a9c188865712560c1c31d872492570a9c32b863b1256075c392492b85722dc434e4725981218242b38a3117f61db21cfc39f0caf183c1a4804f0d4a1d7a1cfc31b062e0c441cf87651012213441887b90f061c9418486570f3d1c960ce82a713ca2fec4958c688caf29a44c88499036a1ee440e87ef0eca0c445f3868101d20bac3cb883b0e4a212a1cfc349073e22b45d18309103e06744fc814d13022a621cfc317062231341cf87510f5a1ecc3d787170f7a1e2c1c385d113222594567876f094206745388a3f0bd617b43da8a45173633c45ae439f86220e7c3af880305d61e5c41688330a0a18421cfcc4d073e0c4432b81cb901a0bac3cb883f0396214232bc31106320c6c18b85d116f606d44c88a590c2a1264534894508a6106c64f8657147e1f6436b86b90cf60e9c074845e947f106c1c3893501aa2adc2d382b50a3d195e2298c9f083629a452c85051716169c3ec829f0d92291c32b80d5147d25162e88a5909b625143f98a590dae299c64449458a0a2bac4a28797100925162828bd1179a074c3ef87970fcd0e7e62683110e161d543ad87690e9e17442fd8acf0e9a152c2a9854d15fa2c7c03a8a9b01320e7c008803911c230bc4a24c4d989a317e5ca880d070e075c5b24c4d914220d2308c3a30c2233b2625c2cd059e07ac0f4895698930d4c1a8817907352c0e2588b0298871e844fc88a50e0d30f618d831910c502f606580bd021d30ee1838352986b11bc32c8492957f06d44c883e709062afa618c49717cd30be17c814a9853034c4798389068d2fd60da899116922fce1f386c497cf15642a886c8920b083c03a890492c701a44b18a1a97b729f42274bd78cd21b2c2084b3d81c62cf44a74bcf8906108422d4a9b882615a454d4bb980720de25d9c1cf10d92e2e1d187c90c23185c29441cb8746072c3084b838aca2fd257ec2a713ca2fec6364aeb808a010c29645478aa6146a288c83f01f21da20e4c54703921442454c85f11510dfe00a801f06fd05660a88a5b0b3e0b3a0abc15902ae23bc16749a988ea26a24a1c35306a202844a1417383aa05ca1ffc2b707fd0e6e139839a868f0c341a34aab8b962bf254fc5dd153d05ce183817288032aac200439b86160e6a26bc30b09ad0bee01f82fa8a2f174428b440b87fa102a1fbc3f715d52d2e31d835e956f0ddc55b4b1d8b962e0a589c9f917b52c2e0088b4a95fb0bac6334a078c6e281a51dc0451475237e15388de959317746294abb8bc60bfa54fc5c518012a562e58c4c8a73172c29c4a898ace2f9a53ec3ef189529d602f820894e32bc44ff83c70e6529a60678a6185420aea52fc04901fa025a526c2a3059d21ee577835310e221ec5bf4a478c2e14d465f88f690cb) (ReplayFast.packedGroup 6 0x2a3c26484530c6a17a440988d116ae0d04080473b801e0d4a397c33d05b915162e488d1127e251451144a590ee211a23cc00f10ed04062bd89fa810718d43db405986a2143c567839a801f10cc007805910aa178c3a5831108f216c417e8083060e1e243d28bfb15e227fc10a8bcb07ba0f22041c101010511e602c8433001e215404185e302020c1c64887a4820310cc02c800f10aa28340808a7e8107034c0418478820310cc02c88290e92040223cc0590866003c30488548203060c50b4083886601642a5884f182a203a035c56b17950166069800f062210d40838059083629940358183069a020c15d89530d4e23c453b88c70dbe129424188f701b2071a041c06b069a060c069805901060aec14e87b70c620402035c0d300b20c44035810f01b2038c0e3830701061e2c0fcc62f146901ae035805883cf178c20d85cb0c4e12a422e80d90e5e034c14d82ba838f172c153872e8203020c3db81010b52228c3dc854b0ace11e2080c08306221eec38c87af083625dc53284330bc61894482856f01321ee42828c970a5501ae5068a65142e0fe41fd8b1480b3020c2f180d30622041c02c834d00d618c44698a0d05761ed414d85cb127e189417e82ff0a8a040462382e51342071a035c43300b20d340c1817f02f2034c39c88190576168c14e890f04ba0964295884480b3020c2f180d3001e0c4403588c9060e1dfc3cd89f915e21c2408780d900b21ed42e582a713ca07e45fd8c7c80b30c4457889f90e1220ec037802300221f9c40a831311321cec0e681d30b621704490895719ca016404c8c47012e079c60948c980d6205439a8a0d142d07e615382df152a07e44e6406b80d60c1c18880830bc6172431786270c4a133c2bd8a310c111cee14e83130622232417e812f041e025c04c895703a60af2035c06b141a2a0453d8a1680d70c4404185e311a61cec4738a6f060e1e043ce88df11c227941538bfb00d63112537c2c30622020c2f188d310321ce450bc0d3086629c2473c3110106178c46980d30f6e0c4c18a8a6f01b6283418387810f3a226447381cd0b6201641ca823e91cf1cec17e82ff042a083c1098137025e04cc6228097079202640118a1687bb0bfc09782fd041e025c5fd8a89126210541ee40838bd2020c15380830b8216e414d800f01a60c441a487bd062629bc15782ad0eea0aec1a688271132114440f81cd0046038c41f80d900de1a2c42388e70516163c12548e78fee209431384a916a6255c0e9884c8d171324610408391ce034c041868b01a6003c20d897705861fdc3a284330576168c47888c70d560c9412e82590a562142041c5cb06220d3408780d901060b7a345c2c3001e20943a280d308661a2c423818314e30d641298a5916d61142345c00f107e0c4434548e781a6003c1a487bd053a239c40f82ba91cf003c3de829d01a60c441a482bb104e0bf410a889911ce07345ae4a6f81a628341a6810e94db02742c54a4f80b21ace1ec86b292d7172c3a38453086a24140d0896a942718c41af4441883a1102359c01d06fd1a2e31a88d0872b133c40940fb893603ea1a3c433178a212406985ef0692206c3fd88290e92263417a849909420a6c14f82a10f122454478802f07020d1c43687a50a662a6c5fd8bca83fb05bc24884d280d701ac20a873b13f20a44046856915e2249411d802083bb2f1439c87eb0e76206418480d3057626342cf84a10f02245447885fb039a00bc2a58347071a1e72041c1fd1529003e18480d314260b0c2198435020e0aec4c6859f053e0a84250891514b2293c35388f10bf600bc28c8649001e25e4354868b0d660c941ca808318520772532c453193d25de0af897694b3054c5434a47959e21b2509c309142528fe5fd8014938b28344e24a13941a034c15d859f122a23c42fd85190f7127165e287b692ef056c22e496b88f6284a4a2c635099225ac024894492d7104c31484ff0afe217a4aac85f10cd251626485b30b763082482c6350c4e18942668b8090bb189c2c3862c902320640c18a7a8a2f124442e450f89420ace2ac86008417082c159450786b2027408a44338a0e241421986a509b620441a88353014205e44aa87450fee251406982730a2e143a4aac43310220d4c0bc83510142141c48285d1132206d430d84990942095429a895490230c6c18c8811128b141c48284330e8a1fdc069891505ea23c414f802f118e2ca41f48359013a1142408c3190636141c4828433132212642508811169225140bf895581a62a924a2c433036a0d641128914902310cc0da8991094212642e883190636141c48286a509b620440bf80d314da293c55283e90cde14dc29a86e90c3229bc20d88870b4e231e46389149023141c48280d31021241652c85d11049219655b851e902310cc1ac8115013a2a0461e45078bde10cc35284db086a041c432890512d60d441a980a102f2141c13980d30d4e293c408490590ca10cc35283110a0e245417a81d705362512283c7130a0d23ae52583e91961219634c86a49023145c539861c8a1f186c30e8a650a1d04ee09d82e2888b0e1c60a85f708891fc60a5814700ea01a44e244338d4a10cc0698307149e141e08384350d4e034c2f185ef09b618ec34c879f0eda1e54304835f0a2e30242d88a3117f604dc18885068d3318ec51a44338d4a)) (q (ReplayFast.packedGroup 6 0x2b942548c208e770f8c28d468b886618d440a882906260c543ed873b150229ec345882594821fba25fc3fd180615e2219c433097e1e8c3de8847115a060c3a287f7104a0a741ac82bb04e6032c445817316fd12fe21984bf0f161edc30787af0e2e1ea417d44bf8866183c25f88ad07f70fec38987950f361e7407181830e490fee44586b3102a217c1fd488b862a2a7242fc18314f62a04345837306ea216c3f343fb8fd61ce441c80e307f520560bf8cb0897f10cc45685c9097e20543ce44bf905217a425f48298d6621dc16983530fd620643c883e8897f1acc18883150c4a15bc25f817f0fb7060c3f588190e7200a225fca8106b212fc13a873b14f61f6c1a5473b95021fac40c873a902b1e543c7871310ee2d14188834b15ca17a450f46c18176169a25fc8450fe6208434544338d6a10cc41287f70e8a1e8c3de88ad053a1b0441f84bf02f205fc15d80d112ba2dfc1898b4e90270bd445344bf907e038c3a287f7104a0d64089810f06a609d41398025062a19543358a6d05460b4442883a303d2117c211864c88671ad421988ad097e1c4c3c787950f161e6c14e80e3057603444ae82d116fe0c4c18a81b9165205fc39244bf897e306a3c8c28903aa2fc225fc4db0c1e12fc0bc817f0f22038c40886b307f60a7448e47918e6a20543f386b3005112fe26d860f0f22038c1ac827504e60d4c540831510220fee25f83f907f61182408c37306ea117a3c8c735102a1f9c39dc35904ea09cc1a9831500511c96089835906a60274189831510c512fe337838f0dd212fc2fe85fb17ce1084241845c897f16742ea84bf08b91ace189827313dd10ce45686b302ee10ca359c6b306a51b062e483ab00d50bee0c1830b06b209d413988771692243c0c1815f14b21f8427382fb01a2032c24b8bb28d6b003c41a879916f220c2359c5e914a11a2e185818306b209d41a588768b8f07840378ce500220e6402d88bb029a1e4404b458983c201bc4e68b5d17ca158400a455d855e1ad2219c4710d810e5606c84a908c10d1e36185d516710a264f9828885f70c2c4888bf10b3e1b0c24b85fc85130aec0658158847f175424f886c82031554437402992b2073c014406b88e22b7a014c95903aa2ca2007c433047e040418387a50f120d2440d85e30e96003c470806b030610cc080823f0692206c18387a50bc61e243a5800f11c20a2404c84510aba034c3fd81cd057a213c2d282fb005224a2035c2890f1201a44fc88490342052460981330dfa07844e6892100d5003e11f843302020c1c3d283491036003c0c186991091003e1a4810705de10cc11f87bf01a6003c1a3424d83b62d8a11fc101047e0a9c19e824d060e18bc392423f820208fc1c481f904990e26183876c847f0934080800f0b12060c1c487b701a60c1c4ae88990f3a20e40e6839516ba08fa1c4c1010b1209340c186310c12159c56485af07120c1c3ce4589849a07e41268101159216bc1c48589060e1e2a2c4c81101a60404540800f06ae043c08a80df11fa0c1c43182510ff10e26317860907120c1c11d424d8bd204041a4824d103d0f6e24d8495087a2192126c10106121d1c1a48827049a211c0c183db054e0cf44f28bfb15e60f7400a43db81a604040078349020e21d417783478ff222640f281cd07b5093608083090e8e0d24413824d11b222a4470424d82020c241a4882701a621d4126874706820cfc44c81cd068d09361a4810705de040443a88270612003c57981e100de33943a387fd12ba1fe406c883f03ca172434589850b82093223cc5af0b5201342378736871313145f14347812e217c144896285eb052c0558146849b162404b423b8abe28c20f3c62f1115071e11d838c80b7016c0f0803a820310cc0808171909e2d444074059820210cc3c4874b10521d2400782f506a21cec02c859f053a09c40bc817f0f4a1efc4318347122a17ec126833b039a152c43c809680b310cc08087fb10521d24007873b02f20162080c6b3067a040421a85c70c5e05c40f386b282e305c4080883b08f220e439b85ab0d660e2404c87e701a60bd448a81db05f60cf452481c68d67003c409895d0f72034c359481382e2204a359c9350f5905c623c81710d66211c421862f122a075c51a879c8b0f025c4348b8c82e304042d585a9099218d45ab86270b0e05c4024833d0afe025c31a895511911ace08084350bde171a2c3c5af0b5230822a2c58712190e262e589a312090406080862f0711129621784cf18690e261af810083bb157c5174101801e04043c384a503ba041c31a85e9067a25ac2a2883e83bb28343de410182020e242f481dc8713040421a81070712114c23d86350b96003c1a9817709fa140c262841305ea0a6c2f48add0d65219e3a188e10f410e260078867107a1cd440a87e7100a0bd41a885a3053e0d4c479817902fe2d9c1c48b2890cf003c463835302f2219a463c37111e5219e2648635001e0d4c0bb886711a6231c39688d091a718d401e88d18bd22c72463c00f06a605fc0bb8351099218d41d585cb16461264250886709fe31242098863049a297c23785c10b7610bc5ab857b0d6504064e28635118e0404464ca0d0edd231e0078435020e11ec409873b02ee231c464895d0f5923261d18b15095213f2463c95d0f75204e50687b4820318d4264873b02ee) (ReplayFast.packedGroup 6 0x17ea527ca4f038e21ec4224a4f90661d9c00789ed8fa6071c422829513da1e12319c5cb0bba0ccc319862694470c9c15382fc940b171452789b38ac60dfa15fc397005a00bc15f495b98e6046444748f1826e309a46fc0d511e200bc160416b828e0d8c0b5888c9137056421848219132321454547f3849a1a8a3a0c24d0d8510de319889a847f171437a422b8bd216c42d488de838f202c3a181c70fa626cc11f884b052a20843f987410b2e1d9c3c2895b1066034c1c383db126630544b2822b049a127421b495b9856256c428830d0f41165e176894485f317244598c78847f08fc42882f90f760a7442581c70fa602a45ee87a0847f0be43dd829d109620843f987410f0a28143b382b90576076c0e980cb0c9a2eb45bd823f0b2d28163c289b3038e1f4c14a8b5893670be43dd829d1096071c3e9863d10a20c143d089678f0a256e3e982950e8625dc35686c10ad2158409b8c3285f3071c3e98295109620843f987430e820b9c4ad876712ce18f431b885110a617445bc87850f4225cc17c832711b228124b9c959175a09345964967838e1f4c3c2874313251afe17382950c6e260c2e586bf18e62184555495b8f0a071c3e98295064e0f42356c9f10d82083c0a08246851310a4239844a83131ab414480d10311165e0e387d30e8626442fe860110a6288c2a5863712e6165a0e3c4db038e0d2448183070f42178c2b3837f10661a940fc885286ff171430541c7838e136c1a4860f009e1d9c43b837f1095071e530885312b61e143b3800f1066214c3dd834909b620843f987410bd2071c17d8a6e838f17a43a187a110ce15cc2ae896713f202240468569082a071c383495b94c21eec26d88210fe61d043c28a6d106626cc4288acb093a2b3c2cf85d312b6265c30082b900560f9428c8955039e2ac24d9c33d0bd20a9c2e5862f1576189c5fd8797136529b62f48a6d14df21442e28c5294db1d0c62e87a116f2212a532c2bb053e0b040c1810f022a0d4c1ac815b013a009c59a4a6194c220843f9874110212986429878515f60a7441087f30e8229943b38877168a0ae415d831304e2073406581730f4215cc5f28a6094cb0a745328a41109529963d0857314ca073415c45738f421d0c037806900ea310c434857294cb1d0c5f28cbd1262298612585690ac230ca528c49d0c01292631788a2948f175424b85f88b2f0da44f8857f0b3218a42548596936705bc2694597880e165c4d984e89477057c22e4a3181be043c52c815510ad27b60d189ec944717441968852943f0a041b24a178b92189250ac36d06ce0cc44464a119142212a4fdc30b0aaa2cba4f3c2eb055207c453a8aaa938b0bac07882ab176e2aaa4d0cafb07fd266609b8c42930b214418689030f421e140d1897793f20f1c4c0870682931b040a442f98bde1d0c18689030f421e144fc896b00ea0be40f08bb10e0d0be603a828719ca09044f882f90291016621a8059023925ae2f685eb1865259e4fc833d054e279463b8bfb180d243e2fe8c310bf5100e14e8871121e0424201437f86322564007883310421fcc3a0837f108a21ec42885d1186e26445bd85530d8a120c30c85770df61b8e1268bf086ff1d043f988210f0a20443dd82a70622256400788330e861b8c41e85cd12c621442f185c5157604cc09b860b16be157c1bf49638ba22eb41268b2a90f717145a54811862e21ea371c00f09622be40c1887706b21f84327831915ca20445f5838f0dc5234e1d188d290270abc099881292b3032c530495594d2291a476c8ed104d254e58c851c91db27e40a6814700de04cc39048018b5623b440088e08a1f12142d344319692143c56786c281e710c4079846a928b0db41b281a5112d151e2d38bcd084610845738ba90a8d24fe09b814b0fe201bc4fa493585a20b340ad80ea924316a44b349158e3a0c243a34911860e3042223c3d9003e005400e837906fa111a487c02b056e2ca2482cceb0bf523f603a814b05f204bc04648f389522d02473c0530302044a46fc8690b0e189c0b782fe8b131e34442858891a7038c59e8b0718ca1182468c0130fad16264fc855d0b121c82344c5d30d1123262e8897d0c362afc1a848c789621182397c5cb0e5d054e0a98a14915316ac2d8832917a9217e5a488298c021d6e24f86c28d8327c41078c0e84931d8c1a4875b0eaa1c2c5bc874f0492167c5d689f30e9a008c4fc855d0ead0926385875516f21d3c5bd875b05720aec0e681db03a61b042e785d50ba21dac124886d0fbe2fb2124c75b0eaa1c2c05a80cf0ebe1d344fc87570b8e01bc5f28015042a279c12482410ea2152c1388bed16651b065d685fb0c9a1454360481588ba116c0738a3a9023186430f825316191ab65a48b3887c3060c273815f14f62a0433786e909d61304184866f0d5a18042fe83e10ba61ffc19280e310211e563cc81830b8a17bc3ca878f0bc6182c11d8481085604dc5f184a909ce1f8425386e10ca6175c56c861d0f160c444cc43db870e24dc06780d507b610ea08bc049022d1f6e5bd8b490f3d1ebe2e883090c360d4443b8a108d1705743fe4433834e31cc02743fb82a62d6a041c43307f61e2c3d787170f52183c17d808287f710cc34588ad0c1e18d41fd468b915a1ad421485c908661a2c389878f0f2a18d43ce818306b221dc392834b01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x45c495805901c60b84008801700420a744ae82d104b221440e381e910b6108c012815f02f6139a012c7230e5a00f44e4832303021aac0878113004a193242dc05910b60e8c394485381a22bd2428c05901c60a7416884b1118e11742ce8ad30a4e1d0a425c3a3038d158e00c811712560b84069894085c3006408b892b0022005c01082e10e6e212c428886710f6158c2db844b10a521ee39b895d00b1219e00c8011002e2864388849d0bc61d1a2b1c0190022005c010811712560b8439b88511096158c444885381a61c422b1c0190022005c010811712560b8439b8851010e219c42987af029a182c1f883d90ac601da429c0190022005c0108059022e24ac170873701c6023c26988670622214404880870e8e1274429870510fe1c8422483170dfa18b42bd814d07de0f62433c0590032045c49582e1011e004400b80210e6e214407180870366023c26983110e6e006400880170042214c3a388658c7a0d7a429c091011e021c00c8011002e127443f844b0832117425887190df9214602c884b01c6024404780870e461cb401e80d310fe171422487470e7e0e0414e80d10196127c24b8305156e0b44432851b037215343ef47198c6e189a170c04d00920b842d485af08d50b8600c8011002e00844288711001e127438e874705c22e4c2d9871890a301340248467095219cc58785c907021d2c47c885112fa18743a3859b0dea152c28d873e90a30c4444e484b80b21cb401e80e314620444087809b09be117442b85a508460b4412c865500b21c8c01e873f049a2262405c04d009210a45e4867285c3023c02680490b6e16ec600892c8363037c0bd810e822f011c02481210032005c00881170e220084026804902ee06c427384a908ce1cdc4d88729070e1cfa0d8c019002e004408b87110042126c24e84950e0a1d1c0cd8721009e0b8421e8019002e004438880d5019e1cb401e873f10ca0064008801703ae06c2170c0590032005c0088871060e06c60fc86f6822f00640088017008e012408b804f0e0a066c0904117808e00640088049002e048408b870503361c8448a830705c222442ee86f70b8216dc5024117808e01240908117011e021c40582ed0361202e0238049024205dc40580190022005c0cd872106a60c442f4884b0bd216dc42e484b889616a442e480b80b20a744058737086a041c00c8011002e008404780470e461cb401e80490952134c215884b05760ae40158121112205dc3a387e10e7e074c5bd867515ce02dc22e484b808e00640088049002e1c14170812103362452405c04d009219cc3eec5a905111ebe00c8011002e1c1238cc63d0c0d016638c804b00920a9c54a874b00b20b94188832710161f743a38019002e0044390883308a60134396803d00322dd43d7892a9017202c3a387dd810e02440478019002e0044153804900960b9419387210fba24ac0078cd510fd1f76024804b05d61f72405c04900961f74175804900962a543a58019002e004415382e5064e1c842f7873706221c8c495880b122a2322405c04900962a543a582a705ca0c442e88019002e004419387210c3615c430e84b7117a003c391872d101626445f981b490170a9c024804b05ca0c9c2f7891480b31c64024804b152a1d2c00c8011002e173439b880b06220c9c390884b0e8e016448d802080b31d1c0e384db0ba21cdc391872d061201644c8861d0c3630dc25b857117e5212e2d48b4b0032005c00887210042013c495818318aa30ec38a483d8032004400b88338e22204e007811c90171c644f4880b05ce204a31fc63f06bd204e2e687371026071c2d9804900962a543a582a70032005c00887050032005c0088721010e0244047800f10fe136c10e8747122a30dc4c883e70e521c8c39683a3179e1b142858abc843b024400c837f05fa2fec4fe821d07b1204e4f482eb0e19202e38c89e90092012c54a880b0e1a0ba4027480b90161c644f485b70b5201240258a9505ce1d2c22580129017041c38c85cd08f9062618681888fa70134024894f0e6e11c44498467158e1d2a0e3c1c70e0f1f4c38382ed038e27b23ddc2ed128a0d9c14988968ecf29a444d457385760354067889a838f1d9c428834912061c1c0e388450f0a06742b9885312ee28443d0457390961d9c4288707038e21143c2819d16f215cc0a645178bd2189431387bb04d20bf418082af0a2d1eee00d82ad0a2e0bfa3b3c7670f0a1e8438381c7108a06740a6814700ea01bc4cc4767838e211431d8c2b038e21144198707020e047442986310c12152c425880b03ae08da383c1c7108a259c419870710f62142383c78510961d9c38387a08ecf1d9c3e9830916e51c1e0e3884510261d9c177821f051625dc38381a10ad225ac4334767838e21144c281c7108a190460581c7108a259c41986410e861d9c2388503082e225a3b3c83d10260c443b3895d0f7526160d1878492cf26144b387a0930b26144288767001e1f4c409830d141a1eea4b3c767001e259a222c0d3088a2d424c2c767001e1f4c069881310962f743d081d711321eee17387ba9027212c5278851038e21144c287431026167c2e888530f0a0c1415c85730f42073451589769027293c4288a610a9615543d0828b0f0a1c1e3a189f912ee27343838bb1102601d44b54a61949e21440e38845130a) (q (ReplayFast.packedGroup 6 0x1bda047c533038e021c2f58077004a00640088017011e1c440a983530e520c443e484a90c6a189a047c059053a0ae43d78077004a1c8c396803d0032027c495873f12ba038c4ac81d7049a0c4c1f48724810f183c03b8349004a16a42e48737010e284c48a40878f5e01dc02c829d004a024404780870e461cb401e8019057204ac0a9887f013e24ac4ae888b02fe0c4c201415380b20a7415d82b900ee009426d87230e5a00f450687290f920e8c0aa83ff0626054c1fb83b68257016414e82bb057200ac0e687af00ee0d2401287230032004400b835306b20c4c138812b0e221ca41d1899505962d1c29786fb0af104ae02c82c30096011c04f82ef041101de00c8011002e1c140f1871d00b20a740128091011e021c00c8011002e068c03b887f02561d1c18686f7013e24ac3e98311138104ae2e2863e82170bb41b34077804a1c74320807681d71264220407780b203ac0698899039a009438e81a303c60064008801700ee0c340a3814d0dee04ac09b807501860f6410a810b050e090a085c5330e461cb401e854b16fa1cfc25084990e8101de38e81a300b2021c00887470c12051c0a683f1025601dc061810a81d7009438e81a3008e012407541e38e3a016401280470032004402480170e0a068c19181e30e210c8e02c829d06460e0e38a80a90e7d0c8e02c8019004a004400b871d0e0a027c495832308e21cdc4ae831103462702191c0190022005c382809f1256068c0a38137029a016404384491432202c1f7873707b201dc4ae821506222ba417e409f88ee027a0a8c15106a5078e50680eb83c61c3204fc0470092230a012c019002e00440128711013e041c0108059010e1c8c396803d076a1d1c24e844d145a0c8c188832d0ffa1fe43a5896d158a246c2e888e9095a03ac30d867b0cfe096c29a87290dae19bc51e83830b2a13aa191c44d013e004400b80190e0a0ed43a38323061a1cac37b43238032005c00880250e22027c22683b50e8e016414e87230e5a00f446f82b90ece073419186f6889b006400880170042009438883b50e8e127404f80590e461cb401e8721009e1134189831508f211f45658acf0c02174c1f28b330ffe0d3c458447d876a245223cc0190022005c01080250e2212740268049136210fc4cb873708320d342e48a2108dd113600c8011002e00841da874700b2006400b80110e421c8c396803d053a0c2415d89a105710ed61da80590032004400b80210e42009438887230e5a00f414e844d0e2a0c1c15d8a6905722bec1ff831302e5113604f81f9009d0ed6008801700321c1404f82ed013e066c4ce43238096011c44141e385da047a012c02500b2027c00c8011002e0b0c047804703c61c12170c14d028e01d409b83d883c7066c17688da804b0064008801700420164012809f08e61cdc3908859053a1ca421a81070e461cb401e81e30e8e245415d82b907fe00ac18982e106b2061433586550cee1a3c06b800b016e335c16883a303dd0b8602c87230e5a00f41a5840d013a212c1db41e3813e0c8c027409f80b20a7404f410b8e4600f410f830f0fe61cfa04fc09f08fe009204fc011013e042c2af856507b20e74483410b8b8a0b8439b8429011e01340248a490c1616cc63a409f8216027c00c892b05c21cdc2148011002e00843a381e305720ed4226804d00320044024801709ce264425486fd0b9211ba226c7230e5a00f42f889730e7d0ed64ac87230e5a00f452385fb0c02174c24f86c3049a1cfa0f1c011002e006401087470e0a0b8439b8915061a1bdc0f1854b148e15842b483d9190e12a427387e10bea11320f1c0190022005c01082e10e6e0ed424f84970bea078c226c72900b21c8c396803d190e12a426784e90e9610344be8ba1180a0c7c3ff8571038d0ed627384a9190e078e1478925048608541ec410b813e006449582e10e5201640288011002e00840e688990572032c0f18747076a1cb401e804908f212a439f84e70fc2125c2fb810a876b25bc1c081cd0e7e22043a141e3803200442e28971073a078c2b586f4843b1724252410b956e147204fc02508fe016400c892b0956042444c81cd10e2042c008801700421c141708737009a01242148729013e11bc2e481c70e960ed4188821c876b060402c87230e5a1fe4625802f07720ed4270844c813f006449584ab0212004400b80210e0a060c0bd818102ee027c02c87230e5a1cfc57a8c4b0e85027e02c801910e21c7400880170622027c18e86fd153e1d1c18686f7050e18dc1b4409f88fa027a255c011002e0064010892b0e0a060c0bd818102ee0b8439b8059004a013402482cf05a20c4412c847f085212ac086889910e2073423e821d013e11ba10ec0190022005c2dc85b3043a0bf45fd8747061a1bdc10a8b5d07b111f6396803d08f912ae00c8011002e00844958059059e0b4412c817b0302044406880cb141e07a43a1447d8c1e2722170c02508a611f208bc901005e146a012c2e10032045c4958011002e00840268049004a1cdc23384a909ce05dc38284ab0b92027a255c04d0032004402480170ce611ac38884191831027e47c8146804b0b8402c8019022e24ac008801700420244047808701c6158c43f80250306193c08984e709d612ac04f80590032004400b86fd12ba0c4c1f087470647171456440258032) (ReplayFast.packedGroup 6 0x178c62a860b0e9e152c43787648053013c0c48029061209243b2406b9322125c24f8af9073500a60c4800f0052004c41b40298042013c0c4830903060d64138887704a609e401483bb077e0f043fd831b186e152c035827516f22a8a035c78f13f215744e68046805300840c4818314f62a04184895906b221dc129800f14ca034401485d113220c5c18d8025186e258c24b849f10c62ac4572809d0a6e12c4089806b01da0a7c33d866d0b4d00a60108189030629ec540830906b221dc12985890e720bec13a80288e73162401081890306013c5408a7b06120d6443b825304f21e9443180990e711d0622a85a68e7327e42ae8b13009206cc037812f0295162601081890306013c53d8a81061221dc188827915f6057c3df82fb09d20a9c3d289f90aba27942038bfb00922f2c0378569010d062602782790fae1f1c01087c10ea6174438d81890b111c363a08ab084f317bc40f804f0ee21e243b980210e9a1de4387895912c61e0a040c11300d6020403d83fb06a609e2352c18f089a0fdc5fe42bf8c6e0afa17cc4ab03e6249c44742f5971e0be2010c0210f010a360b28163113d0086146875b13f21f3c14382f50d4a27344c080208d4b1d6c2b4856115ee311217ac75b0cfe193c2b4856118a104ae17a812b028d1a061758690851b210c38682030d021d8c421870d05d61edc352830910321fac39c828d0622054614e8b7f05760544167428d8d021d8c1a4804f0eb60a2c3c089f918ee008403789cd197a33942c880910c7e0a32386c3490d021d8c027875b0516201c38687b7054e0cf43978093038e07945d788388e1b1c341a486810ec6013c3ad829d0f0227e43a580d90ffa0b4418881e518ee082402e80208e971d6c4fc8bb7064631dc0108b0b00de3392386c6a506921a043b1804f06121d6c0e681df03c20084386869181e214e204ac2ab01291a061a4875b020e1e0434081e10d211a061a481070f021d6c1458b5d0d021a463ad89f90aba0082340c75b00de2734120854317ca311228bc637183e1d2c28b447d875611921cbc1a50d210afe23e8365034a0b82001c4b7061a2d240da85590d861adc5f386810cc612ec1d182bf01d2000c1cb8c7e857f0e8c583845f0aea16944ea82bf11e91d6e422879d0d4a0404421474b889a078a3a3c25d0af11d0e176819b06d515ce18685728e7f2e3c0484729861a290213ec1e11435052613e83f7046a04bc0a4472588e63382301c6030e2b152c48081c688f30b9c2f18b91064e244c1b3828108f1049e25581268d4b329c352470d96fe1eda352c8470e2a182441787810e4a1f3c3528849108e1c542b2835f0e1a311409b82f504551c96392882f0e2a211c39487b708ce1e0239bc09705fd1ca606988991086075c5ee879c8e4b1c543948762865f0bb414a872506ca0cbc255472d876a0daa394c29516b21e02343c3330d0d0ba617489828e4b0ba40084715908e1c5431e87ce86b70bb41ad808f0e4703d416d471d86c60bfc097808e8e2b20bc42386a514fd0ffe58580f5012105460a883fe8e1b0f5c66846f592ca035455b46d9852618aa00dc01b042627e465546c1861a17ea35fc08f06c51ab62e288648a47075c291401180222852355c0110f751a66008895a82d700440b5422b802208aa2cbc0110b2d0be600882f88d0f004435f467f80221ab20a4c011029110ce00884328cef004447e466f802224fa327c0110d8118fe0088c6a8c6300445dc459580222aca1eec01107b9161e00885868ac700443f8438d80220e32299c011198514be0088c5c8957004463944a580222c72046c011011911f60088a0688f3004448444678022264a226c01113e10a0e0088282888f00444df444180221fd2201c01113e90fde008894a87e300443f4437980220de21e9c01107a50f5600883d486fb00441be427d802209f21e4c01107910fbe008898887b300444fb4239802208e21dac011134d0e0e00889a28647004443442e1802222ca0f1c0110f550556008893082a70044485412b8022229a04fc01111c1025e00888968123004404b408f80222232043c39907e501de343876e80d7010452e404d896a296c273404b802201243ab834907920f4c1ea860f009e20cc2e2804c8093012c0248774809701ac18486d90d620dbc025870280d70044007871106f6011c37e87e50b5201dc24b802100d61c24375884b179d01de1b786b10612256438186e316f61b643ad8309001e1c0c5bd86d906de1bac36283850aa62cba025cb7b12b22de447185fd0c020ae442985d5102d0126023800f0e22171402586fc808f0d24023800f0e221714024404780221b64358836f0eea011c3818309172a20444ac86f70e0a1ccc4b188010041016618482ba809b11dc223404b8bba3004024c721008f003c01ec71100221f92012c5d1031100662bf83350c51005e19685e9142d004602c8025053a01dc3d7803d0022005c1708382802f016403b80250f5e004414e82b9039a0d24161804b008e05dc0ce835905de2c22008c3490032004400b8915060e1a6437b403d80ee0d2402c87230e5a00f400c8011002e17ac024874b10222454183883d13661bda024c53300ee0164012804d003200440248017038e021c048808f0e6e01ac264871108ce283423a870c81230d2400c8011002e245418386311786))) (q (q (ReplayFast.packedGroup 6 0x149c56942c78b4a0b1c22e43b987720b421d3c4b10b420e9c22d43b988ae1a7a169c2d30836001425888f719460b1c165869f074f166c2928ad285a7001418b82d30b8a1d7c1c487ca85a721940098c2b0f95001658184b108a60b4c6608857117a187c47780e70b3a17642eb82cd08b6096c293840b09ca0e9c31d8085102a1e0432d869307c60ee402a800503dd0e9e25888bd0bb20b4c2298cc10c3e175c42b80e711de0b3412d859d08b6149c20584e5074e2d4c1dc83e313591aee05184e4874f12c445e861f0b3a175c22d83a70d761fca43dc3bb03520daa436c31702a121a6047836490430b9c14a882107760d92410c3bb1041219e188809712fa186c16680990a6a096c519418b821e062c088482b920a153415c8b6516220d1a352c5ef10561e24327c9f91626193c0a081330d4a078437e460d80261824407854b0ace213c3d281d70c1a08dc41b43d1864e244c1e883f490c70e8c66b86748e5b0eec396485f874614141c387c9132a2ebc29488f502ba096c47d84be8237195408d485b8736112a428c93d038d10c6017802d05810e7e2188a69073d212e58987a4909329a456785fd132e180447185d307ca0ae42b9870c908f075c1838b64908b0c4c1a848438342024241ec09705f920e60c7832b06d120ce188882f81321eba414c1d90716147a410c3b50356004240ec337011d0d161a284770c4d20661fe8464902f05542cc4811832e06ac048480b906a20c44058567100e1e643be830701520a6c095480b8c1220d2403c5651949008620b80208e5b105c266872c9003105c2cc47ff8b920ff431347f5849a145415085a701760aea3f9c6fb0aed1ade1f385350cd104ae2f6813702550e4e24884d4853306ac14c836884f30e4c35b86388317026c0c540ed84f203b21a3c279068d01ae13c806a8e1b09e4386415184f20542001c279000515ce13c85728deb09e437a47f184f2243a3f5c27910411fa613c8962804b09e401247e584f229923efc27912a91f4e13c885e886309e4218454784f2151a3e7c27917cd1f1e13c886c8f7709e45fa47b784f22f5a3d7c27918951eae13c8b1e87d309e41f4479d84f2250a0b9c27902e51e5613c8862815b09e405644d784f2135a3c0c27916191de613c8ab68adb09e42b6476784f2235a0c3c279030d1d8e13c89d08eb709e45f5474b84f22eb2338c2790ce11ce613c8b3880c709e403146d984f22cca1a5c27906951b5e13c8ae68d9309e44e446c584f22b820c5c27903151b0e13c8a4a8cdb09e4545466b84f21ffa334c2791561195e13c86c4878b09e41e2465384f2194a32ac2790dad190e13c86c8871f09e41c7464184f219aa042c279010918ee13c86688c7309e4361463584f219522e3c2790fbd165e13c895e8b2b09e44ab458b84f2162a2c4c3f909e1123e2dd844e809728a400e801f002a012a164c5a305922532246c48d091d15763a7800f0f1914ce1fe847508c914c61fc84f28a2f105c170450389ea02c4279450187fa188a1edc27907b513fe1a4859489fb010c5d242f985da0be227dc32d0a2d0a360b3828c872f0bb41cb41a5834a1b62008c2e70021006631b80188867022c21940138c7a004a26dc4db0c8511fe26d847e835b136c0d641af89b606ba26ac4db09a9134e26d84d28043140401044f989f6008227bc4ff004113d627e802089e713e401044f18a0600820d3c1a7004106ae0d58020832306440104195832a00820cbc1970041130e2618020835306a401044ed89da0082238c471004113be27b802088eb11d401044cd89ea008220bc4170041132e27880208993132c01044c789e60082262c4ef004111de26680208827131c0104409898a00821fec4c900410fe62098020879b18d4010419d833a00820d0c1a100410eee3208020873711dc01041fd8c7600820f1c6390041068e0d18020802f078c0d18637089a00642f48b8f0b72067c39b857f002e07f2009c62f0c76004a1c4c63d04fb0a542cb4279838e09e4282881c84f30fe41fe8528836729ec5b4849f166d06263b983d7079a1e3c4fc88a50ac227341b740ed96f620a2057c5330895013e204849f09d500a61458b5d139a15845e54013802600a43ea85e3002600a43ea88d10b8a324430585650ee22a4448388f1006e2f92023ca591711004e0238789008e00a400987870b8a013c62a8388809f011c3b9802101da004c01480470f0e1714529818306b221dc1298af914f62a040274047804203b40c18a7b150200a413c88550fee011c1838af910ee0d64129804f831223aa023c02904f2013c0768855001e20d43d189f90aba011c0378be5036616ac05785c7152d02be014827901da013c42a87a30aba27e4057804683671e8c2ae89f9008e01bc5f2839b002a02be10a806f078e052c09781b3015e09f21cdc00f106a0e644b742fb8b762e141cc844e84f303b40078279106e171417d8c550f490bee076800f04f220dc2e2802103060c1c1a983110bc6182c5af884f0abe2f2c054829b17f509e60e380130b8a0084076802904f2315401080ed001e1e5213cc18314f62a04007830715f221dc1ac8253062e09d4475866b0d1e1b540c48373001a0ddc1dd83bf03da129c29882498c2e139a0c4c183060e0d6413a8a7b150229940688ce3165103b6014804f0ed21dac0e386570b8a) (ReplayFast.packedGroup 6 0x1a44032863106f21e6c0328037070220ec14581c70a0a270c28d406581ea172c17580650f36077c06481f703c2025438440c981ea077c07a82eb019205d4384877f034a01bc02d811883bf077c100406585d603d42e58065012a08cc102870884670bac07a82a90e5d081641d81c7004607fe0eb820480cb07cc0f881ff03ee0324384877f0076019408c420983ae2f42102c83b100a01e43e687e70e6a041c48882b917a2137208cc2eb07fd03d641d877f00f21f3407a830706121e6c41f85e312f6027a07ac1190efe01e43e68841020e047407a879b03ae2dcc593883f143207ee2a5837e81eb07ec46e89f901ea1c240aa806f104607844e6824117ca2f4a08cc77f00f21f344208107023a07ec46e8119040a1e6c4fc83c70e1108165b98cd5107d07ee3bf82eb046623745db8b0b01222254384417580ba017c0ba87088393096c27e40f1929a2ebc286864481930aac0fd80f105d608cc0e4809101920cec2db82de83f7017c07882eb0d020716219811e824f049c17581c503f61a4440741fb855603c443582eb0c1e26ac21981c9827208cc04841c580f21f1408381c5023a203a0e2c9c50eed069613d8bc682eb0aa455541278e4e01e43e281071012049c0ba86eb0402203c0e281c903f60692100c2a913ce0a5c55541fb83ae04744888881086a00b40fd41c996f216d43c94175824e01e43e288090e4e041c0118175101e047421a81c503f61e4c14581c9101a30dc2a589cd0eed07ee0eb89110152211c48080b919bd07260098684838b0c1c18481a58f2620340098a3482eb01e43e281750f260a2c0d283090eee20342b389cc834b0bac02e81750f260a2c10481f3038a20140f285050a5615bc0d288030a7220142b787930b96008c28287d90e4e036407a82d50122019c01d838107322d9428d88fb03a6152c12281c9121a12a422e842303f610842e3801509a620342f283cd17c107ee3ec8727090212342e285c7101906960f985cb034a036416b88f7095218b431485cf0bc60f34565880c834b0bac0d241c585d603e40d2cb0b0eed05d62e5802300f21f1439382eb060e05d414d829f054221cc04982df0bd2201406c81a503ae0c1c593855716da211a0d2c1d7164e1554406801311ee12a40184175860e02a2093c0790f8a20240e681f702ea1bac31881e10f260c1c0d2880f024e0a6c15c41a580f21f140f08793060e0734083811d11422404406854b002613642478be082eb073403c87c50e4e041c0db82a903be1e4c1838127101e04744888901110210d401683e516da0a8415c412785d6172c16e8873057101e60ba807901f2081203cc1a505d604a40cd8079038a049c06c81c703f60734343877f040233bc1354201879e203a0e2c1a505d606a409441a58d32071417581a5011e26ba0e2c1f703f506961988722824f0bac093407983f607dc10081c705d60a0416c82f900f200d4102868701f220dc4168cef035221ec09483b50e5a18aa03cc1fb03ee08040e382eb0e2207140ef891f105a1a1c41b8cef035221ec1dd83b508ce105c03c81a485f3071c17582ab01e21dec46a882d106e33bc41042d985b20d6c17c832f0d0e1bf2197c1c703f6077c343832e85f30d6c16c83ab16ea0a040fd82f90e12077c3cd883b182e20fc31e84670efd0be617582f901de071a1adc28105d6081417c81c703f61a1c0f0835b065f213c3d2832f0c7a040442a435b838e07ec0f083ab16ea0bac0838cef10761e6c60b83890a210be60d4839b02510a06140880285b303c4102428183f6080417582810b5216dc102844b05b21a641b1428183f607dc1758bbe824f223c093420585d6223c255811e82eb08140fd407982ea01e20fdc1fb00220a0417c41fb86b607cc0fd82eb01ea023c25582d706c507ee0fd835b03e612ac1758c6086b70bac1ad82f90412017c1da836283f707ec34c82eb06c60ed402f89a483f707ec1ad45a1874625342d0845e903317f424f85fb0a9a20ac3fa8738885b11c421485c9103106560d3819501210df6216837c91071274424487f8476182242bc00f086a047241cc5a9102b0c8c313478184ea09cc31a475d8bd22bc4191833f068206644de46cf84a21e520b3c167012113662e2811c853311ec27a4287882e025a0bac3cb07f213dc0ba84d8832f183c22982c703170eec0d182950d3e20e404b841709ee2bdc26c409b858e0a1c3a680e3053a2bbc3fe89690ee20c4418f831d03ca026c3be818b05720eec14a869f05320d940cb809118561e1c186876d041e09bc2c0820304851aee3ae86428d3f0eec605418b858e0a1c3a680e30ffa25a418f831d0e1e2bbc0c580d10ee606e406586490d1a07bc65b86cf08c1026e071841b1252034c4ca88990222043c01783af0136162a143c70f0ee60b1c34f8787050e1dc440f886c850f0bb40d486bb0eda13fc143877d06c60e6c1cb80968d771ca43c1469f820e0b1c009869f03521aaa34fc7710c3f178c00988b502390e9e2eb8acc858f0e9c2588ba1058e071a293c8ed0ee1039621180e508b90e9e1688005038e0e9c40683a3129a0b2c463452588ae061c273445b85da30321dcc3ad09c90a0614084aa858f12c400282c7074e0ee4165852708c1115e35d84e6881714d42bb42d3894e139a168c1c7000a12c416980e3058e117423082d10b3a)) (q (ReplayFast.packedGroup 6 0x1e3c38982bb113204540b581d3049a13843d28595052e3012019c42908e2112a015c68f0c69005e019879b00a21e2c00b85c515921e94168839b03fa224443f401780661e6c083843500a21e2c3c787130f461e7c14e804f10e20ae401581d3032e1e943b68675002e02dc3c687fd062603c20cbc1d30ba206d45bd85150a8d013e3d180510f1605ac413876d032e1e92019c47304ca31bc224838114fa0e7401981bb036e013c10c819b0ed908661768128837711cc63787a304ca2314224838100a21e2c2d484290376101c20b83b3074219cc23280d901ee131426189690ffa02440278a2703ca0c44142857d043209ba132c47308920f2c63787a308e610a41c08a7d07d6286422585a9037606dc13d804f04ca13540c9816f028a1db2132c4d1171e0e5c048404f80a21e2c14e87a30f1e1c4c3c6882700b221b43b6804f0f4906de028878b085211cc3cf8c6f0f46112c14e85a9086a1e3c389826504f612a40b5863716ca2dec40c81b70f1a166c2ce815104b20aaa13dc3ab0c95099626d892f0ed906ee13281bb04f613e20ddc0510f1612a41fe87a50ba22b640dd426580a21e2c27984f109520ff40d487a515b61e320ddc3bb0f1903c60e381d302d606ec3cd83a308be108c07841bb8a0a0eac0e9816b00a21e2c14e878f0e2617240dd8637079a21c440c878d01e20aa405d85d30e9e11cc32584a905560e0422441bb82d601443c5829d009e0aea0b5c5ef02d61db20dbc799037601443c5896901b2071c1d58baf036e1e6a0ddc0510f160a743c78713057600ac143879f0fb6074c40c824d0baa171c07640f180a21e2c14e82bb005603ac3c78713055219d2027c1c70f2601443c5829d057206ec01580eb0f321e3c38983ab01e21e6c2e48265009e07ac154874f0cea11cc05b80bb089219cc32587fd0f3e1f6c1c080f709520c4414187430f1a1414155c5a70baa146c2a985f10c8615b427342a980a217bc04180170f19013e14e82b900560a1c4b486750c9a04240278297068e17ec28585350a5509960e9879e81e300ac028878b0f1e1c4c46983a319ae19d40dc80f0837700ac028878b01d61e643c78713079a071c3c983ab03760c443fc87fd0372036405b81b70cea234c3cd41bb80561e6415482ab143206e40dd87ff04c90aae3cc80510f161e3c38982a914321ffc3cd88d310c50aa6028878b08e20e6c3cd88d30e9d09964a6879a836f17240e240eb81d606dc3d282ab0552071a0dbc265036e01443c580eb0eda034c3a7829d0bde174416c882703360b5216cc5d1057226440dd82d78872169a16ac14d028e04dc099812f0dee023c5fb8071012e02445138369043215f42f583bb05fa22e42df854b0a91099613284a105561e942e886150f3d099607580cf0f1e0354389864d00a21e2c3b6829d0bde0a5c13287a5055610e424c85a70c7214dc0b585fa85571db42f7878f0e2605ac42442658f1e03ac06780d50e26193414b86f10dce01443c5876d01a61d3c14e85ef055626442fc8827032e09943e3855b083a144c5224265833601443c5878f0e260f0c29a826510ce116a155c2970dce0a742f78439093a12642d386390a6e14ec2fd8265032e209a154c0d3019e0354028878b053a1e3c3898439094212642cb85a70ba617d414b87c7057219f40dc8935129a1e4a14bc5d30baa18e2143c2a5187d0a061dd829506d20c444be84a9050e13da13dc19d0ed903ae3c980eb182a1e7a0b5c017104d03ae0b580ea84bf0a9456040eb81d610d413d811d0f1a1d3c1768885119a233c1dd81a906d903ae140878f01d6097c46788bf0cd10a063d2827b0e9e0f34028878b053a01643c6888505da06a44cd427b82d603ac12f878f0cd211143c942658c32186c18f84bc82d715343cf405180a20b9c0b5425f894229e20b5c051064e1db412f85bd0b660b7402882df02d601440f9844d0ed9097e3b68051054e288c12f871d14460a9c1b0844d04ca0f4212fc36506ce097c226426b8c6e006440884f6839318dc2f28b6e813b005c3b6405185861e340e4874f0aba1e7c3c9827b0f46209c02887a50b961e3c38989590dc61bec5bd8081013a09ac0e382458a0a14ac5b3825906a102760f28951038d0206122857880a31e3c38989590dc61bec36f869b16f617440da89910fd2154c2518483090a1864602897d0aee0fa4361850508b20d64028809d0b4e0a7c040427b8392157413bccd50f3109ae34d81c90e9e0a9c3c6871307d20d641a98277062202745ec82e4848b097412a8350846714a4296825b03d908164ac84fd053e2d320e4c1c90f3d080615c8b65164e0a7c150843119b507263c9806505d6041c153878d0392209c0e38baf03ca1cbc30f87a483930194161878f0402168c14f82a1179a1e845d781c91601080603282c30f1e0aec15c802b03a6071c2828baf07462c0466b81c883ff0f343ff4187895a17645418c0508ae01340c341f18182038c36841df877620441b541c588e219ca0d2c54d0aa61c320bac2a7177e04661fa889c81f3104c27b40f58a8a189a064c1cd19ed025653b8a630caa2cfa032c0650b9a0bac07c879706762eec048805f0a720712032c0790f9a019418380f50f3614bc3bf406581ea0bac03282a903e21cba032c06501920de401181c7012a07fc41d40c98d0203d204ac0f505d6) (ReplayFast.packedGroup 6 0x1084070866a83db153c1c283710cba197c0538ae3084211620dfc063070a104436586d30d9a0dc413983a30a0a2bac29489010f6e153c05385790972176418d861c815b14140568829175e075c5bf82b911020d6414f837104ea0962092c50515d610d4409885e815b0824031850515d620a41ac835304ea02b4092882d037e2104450804f107d06fe1888063043e0f342f481bf0b9622d4041883e837f0f343138625081215ec62381bf0aca2f820dfc101107d049618880630756087c09285c907fa06f435a83cd0bba1ffa0dec4710c95049613a8063024a06f441b41258a0a20a403186c3037a1f8c09241bd88e211241c08846815b0eac0df81ed062202b40de89a90f6906f623a85c907fa11942dd81fe815b26a405681bd0f7d07b63a8875f0ec202ec18b84290ed617241fe847c837f0b0c05680650ebe1d8405d85cd0c960ff43b581bd8d8604960eb812481771d7c2388760815b1ea40328754814f153c2ab865480c7018c139850503160c1c1a84063928e0e141c383710a0a2bac03185290a560eb41d780ad0d1a046c27581c10176129c37086530a9e24040e881ed037202fc114823b014e088c32041b982360d6457d82750c8102ee2aa830b1232135c0e881ec815b251c28280630a520eb429580ad07160e141c3837115d606f40dc86930176169c0df82a10c91070611384ea8177083421380bb122106e62828aeb128e0dc41c38385015a018c29483ad037a14ac1c581c10b4e08340dc8654837b1b540de86550ba6175c25384eb09ca05f42b686ec841b122424284e4838306fc15181ec837b122c24384e481db12b45824063928e0e141c5850515d603b41e1823302fa061408d84bf00c61a5c25685d90c3a0d341a781d70a0a083411681c1037a169c51c8485077108ce4a3823306ae02fc1a9423b860e0d52119c23b0786141457582490d1e099425f86170c260c5c27384e9090a0eb42d38a39037e08ca132c505095e088c27384e9090e12141d685a7037e28e2124c6fb0d8615e211dcbb5081a089e24184e881db0c1c076422382be0c5427483ad0465046e0be81850c8103b64a38371070a03b41c3850515d6046c0dcc54f10dd046e32a865304761be437082750af2129c612866a81db087c2aa8b950616291c3ed811a815b251c1c283710a0a2bac1d18baf0a5225fc12d80ad0aaa135c185890101da07443478232815b1414575894706e20e1c1c283a30a5225fc5d7825b0372153c48081d1071602b405f82230966089c36a8649094e108c5da8161054a0962113c25b0d1a19040f68bb5030a129c1ab86df058a099432642238746116423084230c9213f442c82cb131e19020dcc6550ca6190c37c86e10ada15e42538249174d02fe1138223120102b65d78505074614a412d897f128e0e2c1c2838706e22bac05f8275015a06e4480854f0ca6190c59886e10ada0b4a056c3a30a52096c4bf8aeb04b2216405686410c920a8c132c42302c109661d1852904b62bac11984fd0d26108c042823188be057422c40bf975e14141d1852904b625fc4a3838b070a0e1c1b88aeb0476153c29f89010462074412c84fd0846058405f845e84b321641ac818500c508ee32a86530c861be4370856d0af2129c1aa8bb50f55086624a843e836f10fc20f841d0f8d062e12e840482f709640f6416f846631fc330869282d71f4c2fd81590b3e075415c414f8322210a028c0510f9618f4304835f0b6204ac40340518d5a01440a78157802622d20a7ca9307da04b6009860880a31714483844f0b763322027c5e30361005e0278277002e013c3c981570f1a18f43cf8b7101d5005e02781570f1a1d3c31e804f002e1e643c9805114ce1e7a075c0d31829013e3d1812d0f2603ac3cc80170e9e01443cf804f02d61e92096c76d0f4603ac3cc81570f1a068c02883bb02d61a7c3d2818b0622025c4be84710952140a061c2b70196254c28e849f0ef102f63e3864301861a0c05e814f025901460b787a300a206da0b7c1570f1a18f444287930eda01443cc81570f1a2d643cf8b510e9d037e0bd831f01bd0276248816f09a501460ab878d00a202743d2405180a233543d1420b87ae08ea028c79f00a21e2c14e878f0e2606ee2e881b50a9a154c15c89910fea1454287863882af055c3d180eb0f3201443c581bb062e1e9404180170e9d06ee028878b02ae1e3c38988ad02a106de075879882c314f4566415b853a25a43fc815b0c8218d434b8649049a082a0abc277001e10d43cf811d0f4a18bc3c98b7110a1037e06f8157096a05820d8c1fd1169005e00b8792821b1ff418886be81e3047c06c87fc80b305bc1c9404f8e261e3c028878b01d61e6402c829d10a60b1c2e8881901e21a242fc804d0aa6274c22b84e509ce30144be8ba1071e190408687010c92013c20581e912d103c624b85f701e1016614e800b019630e406d81b100b2043c3fe88e704b20e3c04286c90d2617440f785050b4e10940cb849f09be19ac2b88ba0832f1a242fc85530c85043614e885300a604343f540f18ba223a424f87790b4e147462c86c6809f01443c5829d10a610d43c7871301b6013c08480f10c9a19442ca8297103205ac3d28c05095a1de433840f180a21e2c14e871303a6142415c851d02d615342f985f70f4a274c273404f80a21e2c06d829d10a6)))) (q (q (q (ReplayFast.packedGroup 6 0x20da046c08d109d02b61078242811b02343eb80ad08661e22056c1d716e62c9c42a88c103f502361bc880f06a6023405681c6811b0c4408387891176212c2028bfb0322053c00e820f00ea023208ac253022a2964029879486f30e0453e8b65039a075c3c483d117622f94014837888df0fb4024446d92b21b8c22a446786920a742e144558e962fbc14b445186161e42226c0650f69111e3b4800f106910c63ac800f10050916385871700f21c6a0bdc50502f508160e981db0a0a2bac15089f30c921a6c37d868d017205ee1a8835316ce02845b040b98e8e05ec295401f86122dec2828aeb16fe240444082c10572154c1b88431053e02e44f987df0df619d40408245040a14aa00ec01f003908963bb877f0ede1414575829d044a151a21fc4d508dd10e63d387b3001e1d42116c22d1061099e0c0866c803b007400a804980921d5a130c26704c20902116c22d0fa110de0958410802f1cac00b423b8476005a219c64f002d109e40b801688271d7400b44119316005a205cc55002d087e10f84fa8293052400b40298052005a00dc01b002d05560aa8016880b278c00b43c7878e005a200c8a9002d0ffe33780168107087c04143dd87ba005a02dc05b002d0fde672801683cf079c00b41f983f2005a1fac563002d0fb64e68016871b0e3400b43eb843e209a046c08d002d0f464fc8016879f2a2400b43cb985a005a1dcc9ff002d0ebe5ae8016875b2b5400b43a195e6005a1ccc9b9002d0e5e504801687270fdc00b438397ba005a1b3c879002d0d6e5058016847308e400b4357930e005a134c21f04d10d564f28016869b25ec00b434791b2005a04fc09f002d01a6034801680cf019c00b42118422005a11ac235002d0a46148801684ff09fc00b4215842a005a037c06f002d084e1098016848f091c00b407580ea005a039c073002d01b60368016866315ac00b42438486005a125c24b002d0cbe2b08016864315a400b431f8ace005a0f0c1e1002d0a2e14580168633172428042f98ab2056414b42e5862220bc04b41cf89fe005c05ec30d073d009e069846d093a11440138520805f034c2ce85d7088629dc01780bc821b0c3414e82b916760aec0e780cb0dba1f3c0b540f781b203dc08642d989fe005a16ac32d06c9083e107801685a7096c12e87f885a3057c34542418482005a164c0650f4d0b162f786a5103502be057801685671e1c523849f15690aae3a680e30efd0aa60588752816702cc3a9863d08ce1d32059c0b10ed618bc0598758854b0ed41b241c9951a23da0d8c1fd0c1207243b581b10ea62f7400b876503ae1c520e4c5dd03fa0724141c55f0af6228c2d685a90a922ae4312826708ee0244141880083930724103c5a9159107260fe85dd0392188c2c08608839312a41fe84090ec231b42b282590ebe106c0e384590eb106be03181d7060e0802059c765040e02cc3b482a5038e07243a98063002e159c2ee85cb0c4a15bc4a483a30ec206bc252420781661da415281c703921d4c03180170ace17741c181af85221d341bf806904961d7c0e68bd081670cf40e382a90a96155400b82a50b96071c28285e9054e2e7c313856f0afe15ec295894903ca0e8c16e82e50ec203f452f84cf02aa31b420a806d05ce081c10180b3071a06ba154c5cb0a0a24f428d875f070217a41538b9f0c4e15bc295894903ca0e8c172876108c61122152c5cb038e0cf42f486250ffe15bc3b082a3874625220e4c5dd038e18cc0e484370ade033463684cf0ec20e8c4a4876484f726ec00b40b181621da408e827b0b1e30aa13dc0b10ed2178c1bf811c81630d242f78ba30ba206c408e870b0eaa2cec2fe81b50e9a152c035801704f60a8c1a98311062e1d444fc82a717f62bf44c58075079219dc0a680870162027a151c34f09be187213dc49f06a20d640c284df0f5614d45d0406b851e174403587f10ada0d620d8c27b036222ba13dc1b10ed209ec00b85d1023a1c2c3aa81b50a960a3c3a682a306220c5c3a88afd054e27e4095898b00ea1d5c0a68823099a021a151c79d0c390a3e2e88b970632232213dc1b10ed20c2c4508764836306c4512856504ef07f430441b183620472132ca35002d09662e28a48847722e40a4854b0cfe08e2119c30910d908c60ce88ec845b003c3b242298ec2003c416422785da06a40f1836a844b0e8c2cd859d138e2532111c30b16761acc26b849f0565083632186af0641082660284570c8107b6223801683b30e8c56b87c883a317a45ff41bf851e005a0b0c3830c4d044e19f82fc81cf098431240dd88ae301420040bf85da02fc2558335143d02fe1b3881d06d9029e31e84788147014c1db80a30225015628288290a0a147c1d188f5175e0e8c282852904b6074403183a30a0a2bac294851b076623ec2ab86d704621eda01fc0630a0a09cc05381d903a2089428d850515d62ebc1d18371070a096401f83b70f6e02fc208815f02ba2934366403f8a0a0dc45d78259074614a401f8055017e03740b082c908bd03762d2842308aa193416783150c6902fe1d1845908c2108c32680e70c69015601f838506e20e8c36b805515c6116202ac03f0cbe193402a80dd08bd029e44081bf07160e141b88273074614145758529120202fc1db854f03da01540ff89d5010212fc37c84b9014d07fe1d1845908c2) (ReplayFast.packedGroup 6 0x3a43c480cd003e024c3be8327012e02943b784a901361dfc0bd83bb08e206ac010417b803e025c04c83270ede03a43c480cd014a0b4438785d10622186c1698635071e1ff423385ef0f06024c3b986e50eb6065c00c85f70e9a0acc0f883a682b703345bc8782819b007c3c3863d01261df42e28607003e1e1c31e80cd0bbd03a63c180e9038e15bc0ad877f196e2522074c0e902b6007c31b85e9065a074431485b9013a0bfa0adc01f052a172431b817b13c2077c1028621099e0bd4171821f05aa0c84036815a843f087c00f4205803e17a438c41df8b92074400f417b865a007a074c01f065a007c14a817b0ede089c07484a907fa1dfc1558cdc81d3007c31b878301261df4314856f038e25240748cb70efd05ee00f817b0b960ccc17381df10c20d0a0bdc295003d03a61d5842c8173078c4da40a5803e0c44196897d0f11007e04987710f0602943c4801f172a1e1c05c804f0ef902e63c187850ee2007c0318776814b029400f878310de1e12052c01f0f06024c3be854b0aaa09643c3401f8f061e1428287710ee61c3c102830916f6007c22a8b3b17de1a3c32186550d421be4074899111c60ae40e9817b031602e42b686d909d602941a540e98ee20c2438787730f0611b43a68455012603a42f88819027b1fd410040e98f061dc418480e90f0a1414049877d0ee61c3c28e851b0bf609341c0859d016e1124239813d0efd007e3c18771040a0c245bd87850a0a024c3b982d9003e089628d860107c6195a00fc20505b21e0c3b8830916f61e1428280930ee6154c32b86430caa26442fe86950d421be43c4801f0b9e05ec1e681d3062202e43ff82c304490b66074877106121e0c3c2850501261df438785d50bfa120c24285a7056a2204100838108b21124238877e840b024c3be87870b8a102a074c7710f061e143b9870f061221c415d82c116f61dbc2d2829f0542076c1268649040a1a6c33d817b06360b643a680e9027a019216cc7850f061dc418488710ee60b0415d8b7b040a1c3c150824d0d3605ec361828f07d2141a16bc1b50ba2186c4be84830d6d04f665b845e82730abc17e82ff041e04f409c809107320554036824a857f2f3c32b83df189d08263b184510c6902563178be0804f009c0bb82388033006440f40938f0a024c3c382090ee2025412ec30703b3004c132409584ba08243b8843510261e2404987870c5e02540ec8afb0ee61c3c1898a6916fe05cc132425d84121dc404a87730e1e05420ecc1d90b5e16a43c182090ee210d44098789001e1d3438787770756217c299877e83b308243b88095053a1e0c05480930f0e10d440987890c5e322c04986470f0d0256049878700261dbc1048771001e1d340328777012a08243b8843510261e243b785cb01261e1c2f1800f0ee61c3c20d8cb708b207644ca84b30b46143447f82ba82bb172c1a2409584121dc421a881304121dc4007874d0ede019420d80930f0e1e2431785cb0bc61dcc3878777196e11640ec899502ba143428588ff0129024e10487710612024c2fd859f05721c3c3b98a690c02128414b824d0f05024e104877106121dcc387884904ba1dbc1048771001e1d3417582090ee20a9c21a88130f120cf4007874d0a72024c06c877f196e265212ec5f10932128438788df053a29a4438859705ad082610487870ee61c3c05e82090f0e0b640bb825d0e9a0afc0138810857f08243c382d904ba1d340698177021e03640df8329041e223c3b78a0d11320734063824284bb06fc10481a905da097415f878884bb1e1c00c8b5484131e0c31e827d014e1d3423388b703ae0e0a101c2e705bd056e101824a81db154c2a685f30bee1c3c3b9830d009a021415080cb057a145428c85a70846109406081970caa043c08886630d7208240c084e100ae2ad41d983a90aea062c30d4085809a0be437284ad01da09741048457010a19243b386ff02b607a42bb42f98c7227cc026865504121c344ef89d2827f0b9c0e382df06c6240406c8177056e043a063c30d065e0c8417185ed0772031c220840305fd031e063830d065e0c8417185ed0f0600643a681e1027e2044200820f07ee0bf401b85c1089e1df42228776827f0c34197832105c600643a680c702ee009c3be842b0f0604fc23388530692170c240854b0e1e1dcc1ad836502d20be21b2c30d065e0c8450082e286b70c34197832105c600643a680c702ee1e0c09f846710a60d242e184810a961c3c3b9816305f306b404c81c70186240428287af021e074c0c58594827f0c340df82e70b1e0d92063c30d037e163c1b44019818e0d24186801906b6170c2338311065a0b3c16280d9013625f416c877f095204fc3be41938b62280a09fc47307b1031e22d8019861a0d240d484ab0326083c1948301003204fc15780c5018e276c17e82c500b216cc5f485c3058e07ee610877e80330c34255820f06520c0420081a9037e0d2424885ed027a00641a383b907a60b142e185d1058e1dfc144877d1172152c01ac247006a090a0d9cb7908650236427860d10aa02340bb81918f122de4425417189e213dc261847a811b0234162816b8c1a2152046c08d0c1a21543c4895902e21f5c5a18b3b0ff61d240b5843282e3023430688550ff61d24236884e82b32d240ac81b282d705ac5a4815905f21ce2046c08d02e2)) (q (ReplayFast.packedGroup 6 0x25d42c48087006e026c1fe856f038e0654116804b0a0a183c062871b0f96217c3e640c5960208a2045c08b0bba00f404a80510fda021c25483fd188e26dc3e481c6813715fc0738598810f00f401885dd03fa021a045c03d006217740fe8409010f140c41c8a48807b00f418f81d7038e152c480803d8aca00c402885dd03fa31a42048503040e2052018c05100620ff420482770aca0c7c5488c47003a0e6c4db8807007a071a018c0510bba07f40e3808707f2105c04d808b08ea00c405c82070c4615bc2c2857f149202442d7816d0926311c1518c68807b00f463440b98bba189c31485a90b0a228a04dc5cb02c1022e0fe85dd010e133404d856f0632022a04dc5dd010e071c1d583f900a2026c3e88a290f8a1414580821d0f99026e2ee808707560fe4028801d043a021c0fe85dd099a022e14c85910129021e2ee808703fa189c31485a90b02228a043c1fd0646022c27b8071829e0062028c5dd03fa0a0a025c4310f8900f61c38054806f07f42b285990b1225d40738152802f08ac1488366802b16c42e082ad055e005400b885b0e2200f4011803710261c8201bc2af055a005401e80230b62005c02585c110b61c440ce86b106de0a6c2b98349006d012e1e483d507a61dd4432804a807b005415782ad0b7a16c401e8c530ee900f600b819d0bde00f41868309046206fc05c403d855a0abc00a80170b62170442d8711033a1ac41b785bd0b720f341cf834d028e04bc2c34037829208e200bc2af055a00542d8803d055e0ab400a82a70e661ac41b783c907aa0f4c01b805100460b1c38480170e42012c1198774802f0abc156801506f60f4c15387330b8216e40cd801705da03dc195843e80a300dc15782ad002a1ac41b785bd0b62079c3ba80510e420cb400b40518612220a01bc2af055a005415387330d620dbc1ea83d30b7a16c414d85730eea0e2400987210c0a0c1c5208a2e802b005401b863d018a1aac01bc08700a10056062803701e2031404d85c117c6053403880148137031407880ed0046026c074854b0ba21b0406640e9820a03142de85bf0a920bdc0a3409b813603a404383bb0fa9026e0748105018a033407880ed004616f414d85bf028e0bdc2a4854b020220d404d884c8203174445c8305106103a606280cd010e0a6c08080e90215041615680cd04d20314043829b02022fdc07483ef04c6272a080c7c10e361f542b987ca81db16f42dc80ed0af618b2043c0f1018a17042de85b90b62041c043885b023a008c07683cd0c4d021e0628087006f22ec01b814c810f041c08280c5010e2bdc647801501da18bc080408781e2033406285bd0b72021c08f802301da217208fc813106a1cc43f1806a810f0a9c06680f1018a021c0118129058e0c5c08f84730de5047e01187e70e6a01ac41f4087990e16f42dc80ed0c4e18b42c1858d0af60054038808681e303c461180c5029903c615380f10692033408f83eb053604e409d813f1482213209fc8250e521cf41cf413b86920fac41a8b73106104e638b87a90f7a15cc3d941298e2e1ea403587bc823f03c406285bd0b62041c57b8c8f002a157c1bf86050c5e041608e802281e3031415782a701e20142074c0e9012d03c6176805d01e1014606682a700a20fac3d38a410fa1014606685bd0b62014430587d10a96075c11b87c4820316f42d885410c0903c6094811f08c60412076c32301d30bc45ce40cd80de03140a182f7197a031e0aa81e10481031631f80c5018e06740cd82a7038e03343e887b90e7a1fbc111884c819b0a9c1f581d702022dfc3de40c78b62334a062c06f015f07841fb40a5812e0c02035c30b00d5027e011843510261f141c3843510261c6c3e081d712ca2f4429189370a3e153c2ab80d50dea166c28481b70906193430c8c050fe5026e0098023086a204c04d8c170fa9026e1dd801303ae2de43a283db1019024e1988c688073207c014c3d1015e112c1be806f078e11240a7803904c1008e0148022811b0c1c03940298052016430688550322213a02fc05f01e100a6014816a80e7014400c4029909e006401481b30fad00a6046884f101e01cc00c82c50ff61d2440c8b7f02a2173c1e881cd06222bc437e806f17ca00a2046c84f058a2dca039c019109e02343b580730c1a21543df880f058a1fec3a4881916f2173c1a6809e80e718340118855109e2de400c819d109501660ce8018804702343b5401f834600663c1801f069203a43c480cd0bde056c0df80930b6216a42d78401014a064c063805900e600643a6802301da04fc3b78659013607ea011c0cd0bde024c03980190e9a16ac0ad80a50772064c2d485b10f06007c01180c510a5031e1dd8811075901ce0748789019a17442fd854b02b6024c2d585b1014a0bf410a83b90326007c20081bf018e092c09c870500ce01cc09d8090818f024c2d5815b014a0ee40c985a90b62007c0e681e1057203163828467018a080a049c01f02b606fc0748789019a0294049876f10420b9c03c8c0d02ea0a340d680ab02f6152c06381b482f707dc1254093814a007c0ad81bf01d21e2406685d10f060d24049877d0ee61c3c04d829d0efe10a40bd81ab0e9a214c3bb8819018e03b452380c3113207345ed824a8357024c3be80e90f12026c144877e82f7024c3be80e90f12026c019877e814b) (ReplayFast.packedGroup 6 0x3f426484688053006403d8043010e003c01d81070bd20f4403b80290e05021e03d80430032003c01d8015030621dc1ac831104e20f4463b80870e06078403782410496150c1908c68810f179c1e88c7717f22f946118702808701ec00c8049010e0ffc0c1801506b20d4c18882710112012400c85e900860e845bf806f039a0f3c1254087809201ec0448019001e00ec08385e907a20ffc208877500530f1c0a7833f01fe16c4014407b80320414024807b010e0f4403b80f50ee9021e0828049010e01ee011801503060d4c18883170166010e00c800f00761ef41e882a707ea01dc3ba807b00860bf2082c02300320054080818306b209c405983d1109a06d403b854b07da1c0a080c01907a201dc38180f580de0f1c057814e8113003c01d85dd0111031e018884c8167003c66a803a81130c7c1bf401584ba00641848307011200541a683f507a204cc0978775012201bc10780c681130c1c00c83d10612111c03b877500de0f1c0a58163018e010e1e880770eea01ec17b82f3008501ee2d582fa80ef0abc21b404387ba101451f401780fa02cc00b807b03ae1fbc01d8041060e29a40e58089069203d403b84388083010402189690e2d01ee080807c802f02cc01d807d002e01ec080c03b03f2022203dc307039629a415c8b7f053e1ea438b864901921b3403d817d0fc213a420783db0f7102ce03e80170076003c04480b305d6019447b80d90a71032618382b9053e27cc32486670f020d641a881850236095c117407d802e00ec00c807d001e1da43a287f701920c1c0e5881314d2008c00a80f502021ef207ac30715f603d2080c5cb067a0bac0e48064819301f401d800f0ed2040400c401780fa005c01d800f0ed20064064810190260f4400a80231182104c07f87750c7e0f1a064c7f70e8a00ec18381cb102629a406487bd05a203d65bf817302022112064c8c1004612a42e5833d01e9005e254803b0bc6022400b85cb002621f200bc07d0076022400c810505a20a740648aa70ff20c4c00b4105802600641a48439002a04ac5c1860880ef006400987b903ae0c7c03b840b082608ac03f87328193010c04481c700320b440f58017820a042c0648377002e0c1c5348172802f073400985e3002d042e0448375083e05cc0fc40c9853a0b4404485a70916042c06488708217073400980890c1e178c00c82b7019e005c0b981b90782176a00bc31f002e079a082cb7f01930c1c0fc408990ae008a036c06d07e60324125407f8112055403381e1049501f6184803b093a2aa440985fd167629444cb88e30ba60f9408286550d52042c03e807f123a0c92085c49d1552220a082c49d001e17f459d8a51132e167c2e9892306e20f941a983510caa05f433d81031636220c022870b154e26540324103923a0b34128811a82032e643c0403b838e20c401d8731035e00ec418803716f220d207fc20f022500ee41881010ebe071c28280ff051600641e8871100ba078403783ed177a00ea07fc0ff0046104c00c410181fe008c08081f910690406024883081ff03fc4188049023903de2e885fb0bfa0f9c080831b0d8618ec22886db0dde03dc25141018ba217f41a982d702f2082207fc80b002620d207cc3cd004503de1de83c30ab5012618485ef01ee0dcc38f837106ee0efc024887703060d641298b790fb2045447a8b650a360ad465c8a570be20f8207bc0490612060c540846c81e317442d340498612041c5bc804901e2167c14e85fb0f52152c07b82c1039a0a2c00c8189071a0ebc2f6801c81ef0dc415a8b6481e3012418481070d4e2de42f782b9197207340118019051606241d7801d0812321a024c04906122dec007859f11c617ec2a9865709020c242fd80190a962de4083828b07a21044237404986122dec5bc8959001e0ae442980490b36175411281d30b8e2bac0e3404996f617f42fd85530a2a143c32b402987a200a42f48c7700920f1c0a784ef09da083c4ec8626817f0ff40114005803202fc0cd85d100f21ee41768295181a2d6418883bb000a2d5441d8831085211cc3ee88ca817f008c31b80be81db16f44b0407381a601ca073c3490ba2039a074c1dd0c09039e11d8018819b1cf43f781ce818b0a541dd803c81732874090409f829a006204dc6b7186d023e2e88ad2809f08442a4404b882e06842784037803207f401b85e10062181c2d785a903461824025804f02e2105c2c9814706d212440988135076a0a6407f8c20809700c40d482ed006200dc0fe860906da023c2c980f8806300c4011809b0096013c04f811d020e11ea04fc087009e1f2c0188023013e0142025c1fd006e178445a81fd04ca02e4018802304ee152c0258050817300c401181fd006e2244028811d0f96027c132409b806e130c2f0842f0926025609b8018811705940198102810f07f413240518fa2204c4184037806e07f46044037806e09da01ec1a9133d00de0e38a2f047a0c7a018c051006200dc2a58565063e00f423b8409011e28bc0eb804b036206a417489b71706290411b808c8097075c593869d116e023201ec03103fa09ac28b80b8806f00c401b81fd017d00de01885dd012a07f40258037102200f2025c031082e0b842ee81fd149202e42d484770e7d00f613584f107fa11ea01bc28513d500c62ee81fd006200f404a808b07f2))) (q (q (ReplayFast.packedGroup 6 0x1ee4008884d006a0c3400287ef0e7a056c3e8405d8f72004442680350fde1cf402e8765021a1d9401487d1003e041434f405d8f7200d402f87d100ba1ee43f78011109a1cf4111405d811e01641cd8449155a162427a8a7d073a02fc00c805d0171017e09980d105da0a541b5831100be042a047c8310022213401a87ef0e7a02f201ac03500521d940808011109a1fbc39e80af02b61ee403285d1002a023c2fe8b3b013502be01a8101002e00a43b280af026a04ec048811704fe054a057c08900e603a2052c0f506a900d60a687d1006a0d741b08137027202bc04840358fa206340a281bf18d217ac10a832f0036091c01a8069014905363e8814d026e04e40488393012e02be1078301025604c405783570e0505363e881290fa20da40748393042605320a9c0890772083c0b18301055e04c445d8631048104be0998363072604bc18082350031053e0df89dc8253054c04b40e98282027c0958188814f0e6c0944093803e054c04b83ac8023004c00887d1006e005c2f7803f010e17140ac80e8802318f40084073855a053a008c0730f720b9c008813702720ed4434407381260d2414e827d0eca01cc15d40938126029c3dc40938c12063c418808d02b2082c049418f84fa1d9414e86090fde034c44c818f03aa07740e3809505ca064c1af418f97be182208fc5d1092e12b4031409d8112047408f80c70139063603a809e831301bc38141838e6e04bc048417f83da04e409b8393054905ee09b809082f302cc07a82de82eb022408a817482c7022408b8162806b02540958c690e06085401a4175825e0bfa0b8c0150ff21b3c1a840f380d20242076c471124206f206ec4bb096e27541c785530e76065a031c04d01b9008e01180290ed1008e282818b0756018c01f83110fee1d1408380f310be2ebc1d181e5129215bc01187bd059607a400a845f08462f3433a8870804702cc17580ed05b60e5401140f3807e20fc063874500ca1ef418a801500fa11cc4eb80f3095205cc0bb817102ca1dd20b9c35915ca1e520b8c7bd06220c5c04483b882db2884011416b874a25220a1c06f03c20a2c12082f70285059e01487cc82cb01bc04f4163841e0bf208cc2a703e604645dd41238266116c40680790f7a0a74176874506220b3c06c8123018a0f6c163883508e620fa0afc06900de025c1dc8775055e04ac39b4157853a1414229815f0cda014c0b08181081a2eac0e0815682c311c400f812882bf114c14e8505179a0eac3d782cf00a603640af81c50b5200ca0afc6e51756055e1c2867081430a4c09b8362807f055c3a287f7109a0054014876910da1ef403282eb007e071c2828611101900fe0148769002a1d143fb886d0f7a0bac032835306a202840e3850516ce203401f8ced09761e520aec063038d04a6094844882af178c0ab803a816300a4058415b802a21b2094ca7d013d044e05f80c70251042e089810b0121007600e8a2882b3171457f4155806e1f520a9c069013d053e109801b012a0c0a0a6c12f0601052e1098720828b02540a040d585820ae406a829f0f8d03de1978426806300c43e885ab0b5204a42b780f7038e28a4282853108e21f1458087cc80631f442d585a90062051409484710ade071c3e282a30f99052607e811e828f15bc15181c6828b16ac2d481290a06048427a80fd02cd00660a280188287052c00c4141828e006209fc1a1003104ee0c680188273063c00c406980d20062037c06f003104de0cf8018826b066400c41338336006203ac075003104be09780188263050400c412b82660062011c62d004504a631180228243189c011411f8c4a008a08ec6290045046e0f18022822f0cfc01141158682008a089c3370045042e19a80228213133c0114105865a008a07fc333004503f62bf802281ef15ec01140f5867a008a068c637004503263178022818f172401140b38b96008a044c5e90045021e2ee8022810732d40ff408186160e7a03dc505022d00e61f58038807f09d401f407786e209e2033c41d0431016e2e8861a80370ab400d405780ce016a025c01516fd00ee409803a809300ec3e540318812008a014c0150052012c05485a30692015c018800f0076075c0248077107e11c4521844880ef00a4025891101a201241a4805700621d143fb8015015227cc03b835106a605e43c040778052012c48880d100920d2402b80310e8a1fdc00a80a913e60a7c2d289a90f7a0c4403b835902fe0424361845d0046230425483cd154101de13a82730f021b1451d405780960124007803b00ae33543fb4057802a00a402580a9053e24440688183150225641a9835904ea075c064897907f6057c32d805709d20ec4423404b8052003c01d80150e7a1fbc025818306b20d4c4ac87e501a2056466a884c80970d24063800f0fde1cf4014801508a22d240258023051e17444c887bb07d2120c1ac83530c3209d4124404b8c1e1cf43f7804b0052114437d80151692003c01d84711076202404081c716020e8c2cd82bf0bf9012e00c8029069200c4426807700462ab42f4804b010501de014807704e609d41a48031109a1fbc39e800f002a03da03bc3490062213401489ef069200c442687ef0e7a00a400c801508a20d24018884d0e7a0d640bf83e90d861acc0118aad0f7217a4025c15d0096172c2c340438b9a) (ReplayFast.packedGroup 6 0xfc3ea8037001e01242e282890f9a0b1c33287a6801f000c0eb8bd10f89001e18e858a800b001c00781bf020a034400283ad0b7204dc0394017827205ea007c007001e0a540688105011200141b485b9113a04dc17e809d0306085c134400581a20224082800506d204840b4817a802307a40e14007801e005c00880070006075c04380c9006201242e286028063075c38d83db0f89005e0088017001d0046003800f000600445bc815d10190096014875080231f5400180070aaa0fac0eb8918800f003c0038011002f032404386070b8a005a011c38700ce2b4424d805c8023001c18f8a6b0c1100361c881db1101002609a813b0121001e00880290022003c00180070ed200243de8065002a071c40685050e8a008c580835306a209540c2817d0f2900263fb8745038e00cc011880c800f0044007800300fa001c0048435002a00342f887d90043115433c80210e4e1fd2010c2b904020b041508c94801b00242a580150516238c15c81cd001a00d412582af0095003600485530a9a1f6400a88e3123a2cec32a80330db20d2c01288b0801310d400a89050c0217ec0ed849f092e166c2e980770a35001e0108435002a00c4030800106e6001c006837106ee0142000c45500ae197c33c80450002002463f80d70a320b02030c5f1053a247452b8056809701a40394031976a154c2a6854b002a26342fe88e30b360ae45e681cd0a32074c018804b08aa0dcc028c16f038d012e145867901ae02d401ac051049601a40378073054e1cca018c01516762bec48e8171062619ac31a83731901008601880510e16291c49c8015120a074c5bd8bef122e00840e681db0f8e146c3a880b507020a9c3ab807300de316a018c4350062005448b851b070211242398b7b002a17ec2cf82bb0b3a24140ed849f148e24e431c86430cf21abc01a80d7016e113422e84df09660d641a98253064900d61618939148e0f1437f86530dd218e434786790caa0054482887103a60a7402086d915f6245c0ed80d702a2009414382530e8e05cc0f78b01098100c600a8600804b0d3c0814011801e000c3ea8011004a00443ea88850f8a02243e0871b006a015c02580a5054e00c40398a2906421054036404b8e361f04083803500ae125c177804a80af17dc2f888188097041c3d3829d10a6022438d8055039a071c0258321065e00742158095092612a408487cd01c62d0202acb270186307201ac051011200d42a5805501ea0294153803105fe01cc514812b00fe0f2202ac0510112041c3e087a705de0a7442981c70096078439082af025601cc41982fe8097092c121806900de07d40304025801e0124442802680231d4c0088049004a050c1f840118faa221411c81350276024407e813b026a02440bb87d5093a022400881170b7205b2018c0f50061009600880248063025417f4021806618042fd8313062a127c24b859b0ba6146c3358381013222ec0394011826a01ca007c021001e0a5408d8010804304140074011803e0da2007c037001e00a4018400f800600843b4800f0ea22de402b400f80620154010870b0eaa00c400180f9002a003c21a8759002202ec02588710066051c0e981db062219d408e84a901c901564d480028043017c007401188922ba453e806b00e5003e01b80310022000c0248021001e026c0478430802300840248011000600c4040880d107e0e1c02a81c6810300c40408002811f0e1c4fd40818aaa075c11b87270fb20202010c0310092003c0018021011e026a019c01502a1008600180310066004607c80bf08ea00440d380208067012400780330e1608a40e3885f0861023e007870b0eaa00544248499094229a446f8b7b01aa074c3e34033809200cc64f8065038e217c0934033806620fc4068125038d01ce0ba8163012100ce00a804114d22dec56780330aa6071c047885f0f5a1f64039408f8f6a1f9c039c70d009500ce5348939164e18042fd824d09420a5a018c0370062000c5bc87d4802302fc063808902260044090403182aa02cc00180bd0ea603e43e280310f9a051c01980570f4d00ce14e894f01c60c4408e88f3038d00c607c80bf006200ca02bc089068e0a9c0474035811201cc3e0871b12a62c942fc8689039a074c0ed8381070a17543e380b50e4201bc45d805707ee00d205ec05f0167000c02480b30ea602e622287c4816717bc3e0871b00b21f14293838712ca29145b281a5070e291402e84a10bfd02be15885f50b4d029e07b827b00390286190801c813706c43b4408f82ea0244034806b827e027a02fc059014d01761c38c150dea146a028c08900e500d60ba8090804b05d40b180f3013d004613681150121001604481170291000e0028035002221343f7873d00ba000c02887d100f20092028c00300ba00d4008884d0fde1cf40354003800a2084008884d00ba001416180350fde1cf43e88051005210d43b2806505d620240e3800319d90096012876480bb0014059805d01fe0b9c04482a7177602840c1405d800a1f44014876500ca0bac0e3880901660a9c07a817905ba03640f285a0800b0174008884d0f7200d43f7873d000a04343b2405d80ba00444268035061a1fbc002876500521f4400f805f086a26445e0869f07ce15441888ac30cad017e002876500521f4400f8011109a0334418400580ba)) (q (ReplayFast.packedGroup 6 0x15c410640178032127c24b80050ba20024001854d00ae17dc09e86388023006400280090962137c01684e28017002c006800f801e041c17383270056053a005c0030016071c282800d037e000c00e83cb041e005c012400b801e0d2402085c3000f001400c85d10006002416380df053a214c00385050046169c0dd800b092e127c03089010186074c27180db1872043c47381eb09be2394335400b853a00142e88003003214142d380090046214c06f88e90d1200442a980db1872109447381eb0cd5001e001800500320a7442980df058e00240dd80070016004424b849f0bee01543bc81d3049a006a008c003000a00642e8800d11d21a242a9808480170064002800b01b6004418e87fc800f0a7400280030376006442980df003e125c24f85f70186001c02a401f8006001400c829d10a6174400688e90d12154c042811f0196036c32a810f04ce1ff2003c1d3000d006e3288670800f0064002801b01b6043c3fe81110302001a00dc00900061de45b6851a801f003c006801f05ce0c9c00d802b004d007e03c800f801a0e0c0e380030a0a003400781bf0036009c09c81370122025c107830102620f2a00dc1bf07ae0cbc2f582150036090c12381e100d21d5c157883c801f071c0078005001a0064099821b058e007c14e883f05da0e5c2398311139d007e00285d100060034099818d0a0a0a742d3841902ca027c034839d003e113a007c009001e1d7a013c18d004e0502007c00f0031009e04a8c6c801310d40048018803f16c42d584010305006600c801f005e012200ec0750039007e0028027003200ec00f800d0006221411c805901720aa2013c005003200ec0aa801f800a009c00f8280804f003400181bf077600f404d802701a624cc0184027801a0eec0df803d0136034c001802701d600c2013c0370fee1d141f3880d070e28dc22181d303b6107420f824e803717ac00d4025813e063400ecb8502bd006602f802f004e007400c81c7000a0aa40018505005200ca00cc037038e000c002850515d60eac23885d1006a009456c84a90c9603b41ec85a914fa19640458018806b10a423880050ba2000c3e087a7053a06ec01c85b10b5216ac33988cb0cb222aa019c7c50f9a1e9c1d18b0101c600ca00ec02f004e00341458035038e0b0c00282a90ba2000c21a850515d600740b380290f821f145808bcd074615d42b882bf11d2154c02184b701ba18e405189f30e81010e1d1897d08b2118421080e1041900760218005075611c462084a9098625f4188800d06aa063400e4043875613bc2638c41008a0ce40384035804e00bc0e380050552003414585d1000610d428283ab15d600d4021816700521f043e283a3175e2c0412d856f0ae20afc474854b0aa6166420383b700a603740414043800a003423884290b9a1624021846b08ca12a42618619003a15bc19780f7082e231452f85ad0b56013a01ac00500060eac282800d0516174401a804506220cec19c805b0c3a02442b784a9082e02ac053842b14020bcc1e540458006001428282a9001a059c01487c5175e2c040f2856f00e2083c1374035801a001423884290b9a010c23284a90996130c30c856f0b3203dc050403388c2185c59e402f877600340494027800a00fc0aa80c51042071c00180370ed21ef4002880d053a14140b0883f01c60e8c580894f0c2e1182011c00500060a7442985050376008c24b849f0bee2404061851b03a601dc5b6857101b624ec5d04023853a00142e880030a0a169c47486890aa6047c031863915da07c44a48617059d003e004804905da00340998129025d0026004800f000a00340734009801e001401d800d110a002401382a88013127400285d1001a000c11c87c5087622e40e6854b015a0022007c00d001e20d41c18048801f0014001803b001a003c01a838700ce2594017847f0d4e01142e182e702fe004c3a287690046034c5a887b1110e071c51b80fb0066106441f83ab0e1a17342b8846509521862022c00d03b21f52017c107048a008c2a5802f00f2170a01ac00f001a001401d87c50b860b9c0bf8013101900ce00680050bae1aea007c00d000a00ec442800305860a7402086bd001e0e1c1ed896503a6008c2a5802f00661a9c32686a3006a0c3c5a84035801a0e0c3b440238046000a019c003058601041ed81cd001a00bc176813306c6092c0348096805f04b43ea400f80661a9c0e3829d0006001435e82c300820b1c282875901a622dc07d8a5503a600bc007403380660e244064033800a00ec3e24031806e2032016c0c1021d00ae08c8016802330e406d81ef11ce00aa007c25f0c921f1c35c857102d500360068005182e000a006c1c7001e001401f8003001a00dc04d87d5002220842e14011803e00dc3fb81d7053a2034440838b05ca1a7a006c003001e001401f81d7006200342e182e7064e046400b8c0c801b00140018505007e075c161829d058e240444c88810aae00b41b8804101520884006808d0ed220fc41a80cb00222db432486510c9a055a006c29d0006075c45b800c80630014001803f0faa24040098b70801f071c002803f001e01e423385c3018a000c0838005007e075c00680a9011a048a006c00303ae00144408371001a141457589010a9e155c14e88991482033c21e8221030e00443e3400f800a) (ReplayFast.packedGroup 4 0x900320014005804900020dd41bb87c1007e000c078829b053a1ea417587251981000e002800b000202c43e040018012002c024800d000a004c0058005001e000461b8001000a002c00780070586006438380030cca0b22001c0050552004447440018016003c00b8003003200240148005002a17444c880010041005e00180070016003c0e38505001a0064145871b0aa6153400285d105861f1400b8bcd00360aa407782c880370034005871b0a9600640028003010a02d415080cb057a0734125824300de052a003c009001601240068005000e004e2f785c5007e004c3e140078036000c0e385050016003c00c8005001201240038c3705521e9c16387cd08e62c5c224401b8016003c00181c70a0a00142e880190012012400d82a90082005c4c8801510ea0b1c14e87cd0b4e10a423987c5179a0eac026801d031614942548bc913ad00760028019058e00243fc87fd0dca07a406084e28037002c003800f800a00fc3ea40078052010400387a68017002400587e306ee0dc4001800f0a36152c11f400f80161fdc006800f000a174400587a906ee0dd414e85a68017002c00683828023000c00280190a0a2bac2e88497093e005c2fd890100f6030c0e980af008e004430c897d180a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h110 h116 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2691 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u145 := (R Z3477 u205 205)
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
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4104 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z314 7),(R u84 Z1213 84),Z2276,Z3430⟩,⟨Z541,(R (R u93 Z1497 93) u94 94),Z2486,Z3825⟩,⟨Z776,Z1712,(R u120 (R u116 Z2886 116) 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4122 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1085,(R u57 Z2076 57),Z3251⟩,⟨(R u7 Z342 7),(R u57 (R u26 Z1245 26) 57),Z2346,Z3551⟩,⟨(R Z594 u74 74),(R Z1574 u29 29),(R (R Z2566 u58 58) u178 178),Z3912⟩,⟨Z799,Z1765,(R u57 Z2926 57),(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4146,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1123 u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3310 120)⟩,⟨(R u1 Z402 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2408,Z3663⟩,⟨Z680,(R u93 Z1595 93),(R u101 Z2729 101),(R Z3929 u115 115)⟩,⟨(R u1 Z828 1),(R u37 Z1883 37),(R u121 Z2944 121),Z4065⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1163 71),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3357⟩,⟨Z500,Z1391,Z2444,Z3746⟩,⟨(R Z728 u143 143),Z1652,(R u120 Z2783 120),Z3952⟩,⟨(R u84 Z902 84),(R u37 Z1908 37),(R u121 Z3137 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4108 u100 100) u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u84 Z1017 84),Z2022,(R (R Z3208 u94 94) u110 110)⟩,⟨(R u71 Z320 71),(R u84 Z1220 84),(R u37 Z2287 37),Z3488⟩,⟨Z547,(R u26 Z1513 26),(R u57 Z2497 57),Z3868⟩,⟨(R Z780 u14 14),Z1727,(R u120 (R u116 Z2891 116) 120),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1093,(R u121 Z2093 121),Z3261⟩,⟨(R u71 Z361 71),(R u121 Z1276 121),Z2382,Z3608⟩,⟨(R Z598 u74 74),(R u93 Z1581 93),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3916 u100 100)⟩,⟨Z803,Z1791,(R u121 Z2930 121),Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1127 u94 94),(R (R Z2165 u74 74) u110 110),Z3319⟩,⟨(R Z436 u74 74),Z1355,Z2414,Z3670⟩,⟨(R (R Z702 u94 94) u110 110),Z1606,Z2748,Z3937⟩,⟨(R u65 Z856 65),(R u101 Z1890 101),(R u121 Z3037 121),Z4069⟩⟩,⟨⟨Z287,(R u71 Z1171 71),Z2219,Z3382⟩,⟨Z514,Z1426,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3754⟩,⟨(R u71 Z740 71),(R Z1656 u94 94),(R u120 Z2795 120),Z3958⟩,⟨Z932,(R u37 Z1915 37),(R u121 (R u93 Z3144 93) 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1053,(R Z2035 u56 56),Z3225⟩,⟨(R u71 Z328 71),(R u120 Z1224 120),(R u101 Z2317 101),Z3503⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1553,(R (R Z2537 u114 114) u115 115),(R Z3898 u14 14)⟩,⟨Z788,Z1732,(R u120 (R u116 Z2897 116) 120),Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4134 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1100 u150 150),(R u121 Z2106 121),Z3293⟩,⟨(R u71 Z369 71),(R u26 Z1293 26),Z2388,Z3613⟩,⟨Z629,Z1585,(R (R Z2620 u59 59) u179 179),Z3921⟩,⟨Z808,Z1831,(R u121 Z2934 121),Z4040⟩⟩,⟨⟨⟨Z156,(R Z4160 u115 115),Z156,Z156⟩,(R u7 Z1135 7),(R (R Z2169 u74 74) u110 110),Z3323⟩,⟨(R u26 Z454 26),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2427,Z3699⟩,⟨(R u7 Z710 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2762,Z3943⟩,⟨Z871,(R u101 Z1896 101),(R u57 Z3106 57),(R Z4073 u114 114)⟩⟩,⟨⟨Z291,Z1182,Z2250,Z3388⟩,⟨Z522,(R u93 Z1485 93),Z2470,Z3813⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2817,(R Z3965 u14 14)⟩,⟨(R u84 Z945 84),(R u101 Z1941 101),Z3166,(R Z4092 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1064 93),Z2064,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z334,(R u120 Z1228 120),Z2335,Z3545⟩,⟨Z579,Z1562,Z2560,Z3906⟩,⟨Z795,Z1756,(R u120 Z2909 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,Z2124,Z3300⟩,⟨(R u1 Z395 1),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2395,Z3644⟩,⟨(R u93 Z637 93),(R u93 Z1590 93),(R u37 Z2710 37),Z3925⟩,⟨(R u1 Z814 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2938 121),(R Z4044 u114 114)⟩⟩,⟨⟨Z178,(R u7 Z1146 7),Z2188,Z3328⟩,⟨Z493,Z1386,Z2434,Z3706⟩,⟨(R u7 Z720 7),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2773,(R Z3948 u100 100)⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),(R Z4079 u100 100)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1206 u56 56),(R (R Z2270 u100 100) u124 124),Z3415⟩,⟨Z529,(R u93 Z1493 93),(R Z2482 u110 110),Z3820⟩,⟨Z764,(R u101 (R u65 Z1692 65) 101),(R Z2830 u56 56),(R Z3969 u14 14)⟩,⟨(R u84 Z1001 84),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4105 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 (R u84 Z1011 84) 116),(R u101 (R u71 Z1999 71) 101),(R Z3205 u110 110)⟩,⟨(R u7 Z316 7),(R u120 (R u84 Z1215 84) 120),(R u37 Z2278 37),Z3449⟩,⟨Z544,(R (R u93 Z1498 93) u94 94),(R Z2487 u110 110),Z3854⟩,⟨Z777,Z1723,(R u120 Z2887 120),(R (R Z3974 u14 14) u114 114)⟩⟩,⟨⟨⟨Z35,(R Z4123 u115 115),Z35,Z35⟩,Z1087,(R u57 Z2080 57),Z3258⟩,⟨(R u7 Z343 7),(R u57 Z1250 57),(R Z2351 u14 14),Z3601⟩,⟨(R Z595 u74 74),(R Z1577 u29 29),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨Z800,Z1773,(R u57 Z2927 57),Z4015⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4147 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1124 u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3313 u124 124)⟩,⟨(R Z410 u137 137),Z1341,Z2409,Z3665⟩,⟨(R (R Z699 u74 74) u94 94),Z1597,(R u101 Z2736 101),(R Z3930 u115 115)⟩,⟨(R Z833 u145 145),(R u37 Z1885 37),(R u121 Z2945 121),Z4066⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u71 Z1165 71),Z2203,Z3359⟩,⟨Z503,Z1392,Z2450,Z3749⟩,⟨(R u71 Z733 71),(R Z1653 u94 94),Z2788,Z3953⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 Z1910 37),(R u121 (R u93 Z3138 93) 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4109 u100 100) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1047 u5 5) u29 29),Z2026,(R (R Z3209 u94 94) u110 110)⟩,⟨(R u71 Z321 71),(R u120 (R u84 Z1221 84) 120),(R u37 Z2290 37),Z3495⟩,⟨Z551,Z1515,(R u57 Z2499 57),Z3895⟩,⟨(R Z782 u14 14),Z1728,(R u120 (R u116 Z2892 116) 120),Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1094,(R u121 Z2096 121),Z3262⟩,⟨(R u71 Z362 71),(R u121 Z1277 121),Z2383,Z3609⟩,⟨Z599,(R u93 Z1582 93),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3918⟩,⟨Z804,(R (R Z1814 u100 100) u115 115),(R u121 Z2931 121),Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4153 u114 114) u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1128 u94 94),(R (R Z2166 u74 74) u110 110),Z3320⟩,⟨(R u26 Z443 26),Z1358,Z2415,Z3689⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1608,Z2753,Z3938⟩,⟨Z859,(R u101 Z1891 101),(R u121 Z3038 121),Z4070⟩⟩,⟨⟨Z288,(R u71 Z1172 71),Z2220,Z3384⟩,⟨Z515,(R u84 Z1428 84),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3756⟩,⟨(R u71 Z742 71),Z1657,Z2799,Z3959⟩,⟨Z935,(R u101 Z1932 101),(R u121 (R u93 Z3149 93) 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1054 93),(R u120 Z2051 120),Z3226⟩,⟨(R u71 Z331 71),(R u84 Z1225 84),(R Z2325 u110 110),Z3505⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1558,Z2547,Z3901⟩,⟨Z790,Z1734,(R u120 Z2901 120),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4135 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1102 u150 150),(R u121 Z2109 121),Z3294⟩,⟨Z386,(R u26 Z1294 26),Z2389,Z3632⟩,⟨(R u93 Z631 93),Z1586,Z2700,Z3922⟩,⟨Z809,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2935 121),Z4041⟩⟩,⟨⟨⟨Z159,(R Z4161 u115 115),Z159,Z159⟩,(R u7 Z1137 7),Z2170,Z3324⟩,⟨(R u26 Z456 26),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2430,Z3701⟩,⟨(R u7 Z713 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2770,Z3945⟩,⟨(R u26 Z873 26),(R u101 Z1898 101),(R u57 Z3110 57),(R Z4074 u115 115)⟩⟩,⟨⟨Z292,Z1184,Z2253,Z3390⟩,⟨Z523,(R u93 Z1487 93),Z2471,Z3816⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2821,(R Z3966 u14 14)⟩,⟨(R u84 Z948 84),(R Z1957 u110 110),Z3167,(R Z4093 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1067 93),(R u57 Z2067 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z339 7),Z1235,Z2340,Z3547⟩,⟨Z581,Z1563,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3909⟩,⟨Z796,(R (R Z1759 u100 100) u114 114),(R u57 Z2923 57),Z4009⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4141 u114 114),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1109,Z2126,(R u120 Z3304 120)⟩,⟨(R u1 Z396 1),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),Z2401,Z3645⟩,⟨(R u93 Z641 93),(R u93 Z1591 93),(R u37 Z2712 37),Z3926⟩,⟨(R u1 Z821 1),(R u37 Z1874 37),(R u121 Z2940 121),(R Z4045 u115 115)⟩⟩,⟨⟨(R u84 Z179 84),(R u7 Z1148 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3351⟩,⟨Z496,Z1388,Z2435,Z3742⟩,⟨(R u7 Z722 7),Z1641,(R Z2776 u56 56),Z3949⟩,⟨(R u26 Z884 26),Z1905,(R Z3129 u29 29),(R Z4080 u100 100)⟩⟩,⟨⟨(R u7 Z304 7),(R u84 Z1209 84),(R (R Z2273 u100 100) u124 124),Z3424⟩,⟨Z535,(R (R u93 Z1494 93) u94 94),(R Z2483 u110 110),Z3821⟩,⟨Z765,(R u101 (R u65 Z1698 65) 101),(R u120 Z2834 120),(R Z3970 u14 14)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4106 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 (R u71 Z2000 71) 101),(R Z3206 u94 94)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1217 120),(R u37 Z2281 37),Z3469⟩,⟨Z545,(R u93 Z1499 93),(R u57 Z2490 57),Z3866⟩,⟨Z778,Z1724,(R u120 Z2888 120),(R (R Z3975 u14 14) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4128,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,(R u57 Z2083 57),Z3259⟩,⟨(R u7 Z344 7),(R u57 Z1251 57),(R Z2353 u14 14),Z3603⟩,⟨(R Z596 u74 74),(R Z1579 u29 29),Z2606,Z3914⟩,⟨Z801,Z1787,(R u57 Z2928 57),Z4016⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4148 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1125,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u65 Z424 65),Z1352,Z2411,Z3666⟩,⟨(R (R Z700 u74 74) u110 110),Z1598,(R u101 Z2742 101),Z3935⟩,⟨(R u65 Z845 65),(R u37 (R Z1888 u5 5) 37),(R u121 Z2978 121),(R Z4067 u100 100)⟩⟩,⟨⟨Z284,(R u71 Z1167 71),Z2217,Z3372⟩,⟨Z509,Z1393,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u71 Z736 71),(R Z1654 u94 94),(R u120 Z2793 120),(R Z3954 u114 114)⟩,⟨Z917,(R u37 Z1911 37),(R u121 Z3142 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4112 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1049 u5 5) u29 29),Z2029,(R (R Z3210 u94 94) u110 110)⟩,⟨(R u71 Z322 71),Z1222,(R u101 Z2313 101),Z3500⟩,⟨Z557,(R u26 Z1518 26),(R u57 Z2503 57),Z3896⟩,⟨Z785,Z1729,(R u120 Z2893 120),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1097 u150 150),(R u121 Z2100 121),Z3263⟩,⟨(R u71 Z365 71),(R u121 (R u93 Z1279 93) 121),Z2385,Z3610⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u93 Z1583 93),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3919⟩,⟨Z806,Z1819,(R u121 Z2932 121),(R Z4038 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4156 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R Z2167 u74 74),Z3321⟩,⟨Z444,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2418,Z3690⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1609,Z2758,(R Z3939 u14 14)⟩,⟨Z864,(R u101 Z1892 101),(R u121 Z3041 121),Z4071⟩⟩,⟨⟨Z289,(R u71 Z1175 71),Z2221,Z3385⟩,⟨Z519,(R u84 Z1437 84),Z2468,Z3757⟩,⟨(R u71 Z745 71),(R Z1658 u94 94),(R Z2804 u114 114),(R Z3961 u14 14)⟩,⟨(R Z938 u20 20),(R u101 Z1937 101),(R u121 (R u93 Z3150 93) 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1058 93),(R u120 Z2053 120),Z3227⟩,⟨(R u71 Z332 71),(R u120 (R u84 Z1226 84) 120),Z2330,Z3506⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1559,Z2548,Z3902⟩,⟨Z791,Z1735,(R u120 (R u116 Z2903 116) 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4138,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1105,Z2117,(R u120 Z3298 120)⟩,⟨Z387,(R u26 Z1296 26),Z2392,Z3633⟩,⟨Z632,Z1588,(R u37 Z2703 37),Z3923⟩,⟨Z810,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2936 121),Z4042⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4167,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1139 7),Z2183,Z3325⟩,⟨(R u26 Z460 26),Z1381,Z2432,Z3703⟩,⟨(R u7 Z714 7),(R (R Z1630 u64 64) u160 160),Z2771,Z3946⟩,⟨(R u26 Z881 26),(R u101 Z1899 101),(R u57 Z3111 57),Z4077⟩⟩,⟨⟨Z293,Z1196,Z2256,Z3412⟩,⟨Z525,(R u93 Z1488 93),Z2479,Z3817⟩,⟨(R u71 Z751 71),(R u37 (R u1 Z1677 1) 37),Z2824,(R Z3967 u14 14)⟩,⟨(R Z969 u115 115),Z1958,Z3168,(R Z4094 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4120 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),(R u57 Z2070 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z340 7),(R u57 (R u26 Z1239 26) 57),Z2341,Z3548⟩,⟨Z591,Z1571,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3910⟩,⟨Z797,(R (R Z1761 u100 100) u114 114),(R u57 Z2924 57),Z4010⟩⟩,⟨⟨⟨Z88,(R Z4142 u115 115),Z88,Z88⟩,Z1112,Z2135,(R u120 Z3305 120)⟩,⟨(R u1 Z398 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2404,Z3647⟩,⟨(R u93 Z644 93),(R u93 Z1592 93),(R u37 Z2714 37),(R Z3927 u114 114)⟩,⟨(R u1 Z823 1),(R u37 Z1875 37),(R u121 Z2941 121),Z4048⟩⟩,⟨⟨(R u84 Z181 84),(R u7 Z1149 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3352⟩,⟨Z497,Z1389,Z2437,Z3743⟩,⟨(R u7 Z723 7),Z1642,(R Z2777 u56 56),Z3950⟩,⟨(R Z887 u20 20),(R u37 Z1906 37),(R u121 Z3132 121),Z4082⟩⟩,⟨⟨(R u7 Z311 7),Z1210,(R (R Z2274 u100 100) u124 124),Z3425⟩,⟨Z538,(R (R u93 Z1495 93) u94 94),(R Z2484 u110 110),Z3823⟩,⟨Z768,(R u101 (R u65 Z1703 65) 101),(R u120 Z2836 120),(R Z3971 u14 14)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u37 (R u7 Z1974 7) 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4107 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u116 (R u84 Z1016 84) 116),Z2011,(R (R Z3207 u94 94) u110 110)⟩,⟨(R u71 Z319 71),(R u84 Z1219 84),(R u37 Z2284 37),Z3472⟩,⟨Z546,(R u26 Z1511 26),(R u57 Z2493 57),Z3867⟩,⟨(R Z779 u14 14),Z1726,(R u120 (R u116 Z2890 116) 120),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4129,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1091,Z2086,Z3260⟩,⟨(R Z360 u136 136),(R u121 (R u93 Z1274 93) 121),(R Z2354 u14 14),Z3604⟩,⟨Z597,(R u93 Z1580 93),Z2613,(R Z3915 u100 100)⟩,⟨Z802,Z1788,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4151,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1126 u94 94),(R Z2164 u110 110),Z3318⟩,⟨(R u65 Z431 65),Z1353,Z2412,Z3668⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z1604,(R u101 Z2745 101),Z3936⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),(R (R (R Z2998 u90 90) u114 114) u124 124),Z4068⟩⟩,⟨⟨Z285,(R u71 Z1169 71),Z2218,Z3375⟩,⟨Z512,(R u84 Z1425 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u71 Z739 71),(R Z1655 u94 94),(R u120 Z2794 120),(R Z3955 u115 115)⟩,⟨Z928,(R u37 Z1913 37),(R u121 Z3143 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4113 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u93 Z1051 93),(R Z2034 u56 56),Z3211⟩,⟨(R u71 Z327 71),(R u120 Z1223 120),(R u101 Z2316 101),Z3501⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u29 29),(R u121 Z2532 121),(R Z3897 u14 14)⟩,⟨Z787,Z1731,(R u120 (R u116 Z2896 116) 120),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1098 u150 150),(R u121 Z2102 121),(R u120 Z3292 120)⟩,⟨(R u71 Z368 71),(R u121 (R u93 Z1280 93) 121),Z2386,Z3612⟩,⟨(R u93 Z628 93),Z1584,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3920⟩,⟨Z807,Z1822,(R u121 Z2933 121),Z4039⟩⟩,⟨⟨⟨Z141,(R Z4157 u114 114),Z141,Z141⟩,(R u7 Z1132 7),(R (R Z2168 u74 74) u110 110),Z3322⟩,⟨(R u26 Z450 26),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2420,Z3696⟩,⟨(R u7 Z707 7),Z1614,Z2760,Z3941⟩,⟨(R u26 Z869 26),(R u101 Z1895 101),Z3105,Z4072⟩⟩,⟨⟨Z290,Z1177,Z2222,Z3386⟩,⟨Z520,(R (R Z1443 u90 90) u124 124),Z2469,Z3810⟩,⟨(R u71 Z746 71),Z1659,Z2806,(R Z3963 u14 14)⟩,⟨(R Z940 u20 20),(R u101 Z1938 101),Z3158,(R Z4091 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1060 93),(R u120 Z2057 120),Z3231⟩,⟨(R u71 (R Z333 u69 69) 71),(R u120 (R u84 Z1227 84) 120),Z2332,Z3519⟩,⟨Z577,Z1560,Z2551,Z3905⟩,⟨Z794,Z1737,(R u120 (R u116 Z2904 116) 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4139,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1106,Z2122,(R u120 Z3299 120)⟩,⟨(R u1 Z389 1),(R u26 Z1305 26),Z2394,Z3635⟩,⟨(R u93 Z635 93),Z1589,(R u37 Z2706 37),Z3924⟩,⟨Z811,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2937 121),Z4043⟩⟩,⟨⟨(R Z164 u20 20),(R u7 Z1143 7),Z2185,Z3327⟩,⟨(R Z462 u14 14),Z1384,Z2433,Z3704⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2772,Z3947⟩,⟨(R u26 Z882 26),(R u101 Z1901 101),(R u57 Z3116 57),Z4078⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1205 u20 20) u56 56),Z2262,Z3413⟩,⟨Z526,(R u93 Z1490 93),Z2480,Z3818⟩,⟨Z758,(R u37 (R u1 Z1678 1) 37),(R Z2829 u56 56),(R (R Z3968 u14 14) u100 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u37 (R u7 Z1962 7) 37),Z3178,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4121 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,(R u57 Z2074 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z341 7),(R u57 (R u26 Z1244 26) 57),Z2343,Z3550⟩,⟨(R Z593 u74 74),Z1572,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3911⟩,⟨Z798,(R (R Z1762 u100 100) u114 114),(R u57 Z2925 57),(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4145,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1121,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306⟩,⟨(R u1 Z401 1),(R (R (R u26 Z1313 26) u58 58) u154 154),Z2406,Z3661⟩,⟨(R Z647 u69 69),(R u93 Z1594 93),(R u37 Z2716 37),(R Z3928 u114 114)⟩,⟨(R u1 Z825 1),(R u37 Z1882 37),(R u121 Z2943 121),Z4049⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1158 71),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3353⟩,⟨Z499,Z1390,Z2439,Z3745⟩,⟨(R u7 Z725 7),Z1651,(R u120 Z2781 120),Z3951⟩,⟨(R u84 Z891 84),(R u37 Z1907 37),(R u121 Z3136 121),Z4083⟩⟩,⟨⟨(R u7 Z312 7),(R u120 Z1212 120),(R (R Z2275 u100 100) u124 124),Z3427⟩,⟨Z540,(R (R u93 Z1496 93) u94 94),(R Z2485 u110 110),Z3824⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120),(R Z3972 u14 14)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u101 (R u71 Z1988 71) 101),(R (R Z3183 u58 58) u190 190),(R Z4103 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
