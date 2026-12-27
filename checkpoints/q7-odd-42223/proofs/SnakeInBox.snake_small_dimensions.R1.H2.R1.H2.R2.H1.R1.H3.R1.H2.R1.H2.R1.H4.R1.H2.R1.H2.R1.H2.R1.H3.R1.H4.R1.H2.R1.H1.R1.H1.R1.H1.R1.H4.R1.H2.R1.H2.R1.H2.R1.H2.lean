import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (lf 155653) (lf 96218610196643) (lf 7896134315035445444742) (lf 770110)) (node (lf 253969) (lf 7449468971) (lf 47834326425623) (lf 3252619)) (node (lf 118209782161559) (lf 30239992635415) (lf 1004422578034032798) (lf 126454307012636)) (node (lf 35736342700049) (lf 4362592287) (lf 15638257833) (lf 126456722931776))) (node (node (lf 2483101701) (lf 57727649128487) (lf 8560262142083443753096) (lf 3326223)) (node (lf 3288604689) (lf 35737416622125) (lf 6510288983) (lf 12483354682)) (node (lf 10805780617) (lf 9076653868811560468630) (lf 6778806307) (lf 102266124582956)) (node (lf 106113677861009) (lf 864796144030826654) (lf 16846250155) (lf 123158724870216))) (node (node (lf 1237127) (lf 8560118009301034107016) (lf 1695823) (lf 3195187)) (node (lf 5570224147) (lf 11879686313) (lf 15101272217) (lf 15301927012)) (node (lf 846764701413228684) (lf 34088820293674) (lf 1044961022799544484) (lf 13423247432)) (node (lf 24741763391523) (lf 106115288670369) (lf 16040730801) (lf 24741763391523))) (node (node (lf 110512261177481) (lf 3288703019) (lf 15101206673) (lf 3195219)) (node (lf 1286277) (lf 12148170915) (lf 745501) (lf 123155503644696)) (node (lf 12819095707) (lf 103916399599773) (lf 9076870068535266164902) (lf 105565599039546)) (node (lf 99517145063557) (lf 1613893) (lf 2056419) (lf 99517145063557)))) (node (node (node (lf 9518817198302440767492) (lf 127005338443943) (lf 3837319128084159971396) (lf 3187075)) (node (lf 1302673) (lf 11879702699) (lf 396364601467912214) (lf 10201653272)) (node (lf 6715326495144419672198) (lf 30239925518358) (lf 6510223393) (lf 102265856147496)) (node (lf 87046200935750735069642768) (lf 4228341807) (lf 128108474212521) (lf 1597519))) (node (node (lf 11074084997) (lf 468396903785332744) (lf 1679555) (lf 3326235)) (node (lf 9731940489) (lf 35737416605713) (lf 5973401625) (lf 1105987)) (node (lf 50031738724379) (lf 106115288719529) (lf 15504023779) (lf 109962706092076)) (node (lf 7084274890716363292816) (lf 4362584112) (lf 876589) (lf 14362992726))) (node (node (lf 13745036271621) (lf 10994736874783114616866) (lf 909391) (lf 3227973)) (node (lf 1466515) (lf 106114751733905) (lf 1794139) (lf 92369177608216)) (node (lf 4228128799) (lf 138001528610971) (lf 61029942616103) (lf 15302295652)) (node (lf 55528088969221) (lf 9445602264933595480224) (lf 130857454665904) (lf 55528088969221))) (node (node (lf 7379454313395251101828) (lf 103915460059301) (lf 6107586579) (lf 3342685)) (node (lf 1237015) (lf 12282388627) (lf 53332690034775) (lf 94568469331996)) (node (lf 8191210140627843104918) (lf 103915996946589) (lf 57731273498697) (lf 13893058618)) (node (lf 125906229502117) (lf 13758963909) (lf 1859763) (lf 125906229502117)))) (node (node (node (lf 1597573) (lf 127005875364007) (lf 3837319128084159954952) (lf 3285391)) (node (lf 1433735) (lf 12819226795) (lf 9076798002144061571270) (lf 11275395112)) (node (lf 48380189523976) (lf 135802505339063) (lf 1013431976446263456) (lf 109962437656616)) (node (lf 106113677910169) (lf 106115691405495) (lf 909419) (lf 15033172035))) (node (node (lf 1613957) (lf 97318121824393) (lf 1925327) (lf 3211559)) (node (lf 11879456905) (lf 97318524526761) (lf 5973286937) (lf 1695751)) (node (lf 120407194837147) (lf 106115288703129) (lf 15504007331) (lf 123156845821996)) (node (lf 2886000675) (lf 106115691421873) (lf 7449960551) (lf 15435874383))) (node (node (lf 22541666230281) (lf 129204227498147) (lf 1958095) (lf 3162443)) (node (lf 12147990675) (lf 3959873587) (lf 6107586587) (lf 102264782405656)) (node (lf 4228112407) (lf 9224227824150619963546) (lf 495453140528414758) (lf 12214362166)) (node (lf 99517145063587) (lf 565315) (lf 811091) (lf 99517145063587))) (node (node (lf 95117487743109) (lf 846773498580123788) (lf 1728659) (lf 3342687)) (node (lf 47830836387863) (lf 103916265447589) (lf 6510338079) (lf 105563585773596)) (node (lf 35736342749209) (lf 35738356244535) (lf 57731273269289) (lf 126456320278586)) (node (lf 1368103) (lf 15369543813) (lf 16577650871) (lf 1368103)))) (node (node (node (lf 1597587) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 3162383)) (node (lf 1187857) (lf 16040583343) (lf 9076798002144061472918) (lf 1474695)) (node (lf 10268893321) (lf 9076653869361651925158) (lf 1153045214162190496) (lf 125355600674856)) (node (lf 123705863938201) (lf 106115691372703) (lf 7449960491) (lf 15435874371))) (node (node (lf 188423) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 3309867)) (node (lf 7674638256168252833928) (lf 11879702697) (lf 123709622509769) (lf 14362402902)) (node (lf 981871590655615122) (lf 833265998702641304) (lf 6778560549) (lf 12483723322)) (node (lf 15235080355) (lf 141300197744825) (lf 16040943791) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 1053937981860438178) (lf 15101206733) (lf 3293515)) (node (lf 1286297) (lf 3959840787) (lf 14698569883) (lf 109961363914776)) (node (lf 10805829783) (lf 106115557187757) (lf 9076870068535266394310) (lf 117659958689846)) (node (lf 125906229436579) (lf 1614019) (lf 2056439) (lf 125906229436579))) (node (node (lf 112711552966797) (lf 3288719403) (lf 14497235140) (lf 3260783)) (node (lf 100615582834835) (lf 846777897163571364) (lf 123710025195735) (lf 13892812828)) (node (lf 35736342732825) (lf 35738356211759) (lf 15638257893) (lf 13893107776)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 138004414546106) (lf 56628003282983))))) (node (node (node (node (lf 286725) (lf 100616656707747) (lf 8486430125394151096454) (lf 17248821441)) (node (lf 385041) (lf 4228243495) (lf 52232641372183) (lf 3187075)) (node (lf 100615985488019) (lf 34638307581975) (lf 1843297) (lf 94569274638376)) (node (lf 53328528744465) (lf 34638576148527) (lf 128108608430249) (lf 13422362691))) (node (node (lf 4630585349) (lf 57727112241161) (lf 876635) (lf 3211543)) (node (lf 5436088337) (lf 35737416622121) (lf 53332287348761) (lf 12885426183)) (node (lf 14563877001) (lf 106115288719541) (lf 7181492323) (lf 105564659515436)) (node (lf 123705863905425) (lf 860289795624386718) (lf 1126030764498763946) (lf 125357748158536))) (node (node (lf 1368199) (lf 1400875) (lf 663631) (lf 3350935)) (node (lf 5570256915) (lf 106114751766673) (lf 14564270233) (lf 15435874311)) (node (lf 1302559) (lf 34088820293658) (lf 125909249589412) (lf 1695924)) (node (lf 55528088969251) (lf 7121298999747529801888) (lf 17248886993) (lf 55528088969251))) (node (node (lf 110512261243017) (lf 3288703013) (lf 8265082710607389065360) (lf 3227987)) (node (lf 1482909) (lf 12148170899) (lf 794653) (lf 125354526933016)) (node (lf 14966579355) (lf 106115557138605) (lf 9076870067985174806694) (lf 12482797626)) (node (lf 125906229469349) (lf 55530236715013) (lf 2056403) (lf 125906229469349)))) (node (node (node (lf 1106053) (lf 127005875314855) (lf 3837283095438648967176) (lf 3195139)) (node (lf 1433745) (lf 11879702695) (lf 423386749323493398) (lf 10469212167)) (node (lf 7895918115861830975622) (lf 34088551759894) (lf 436900846807679008) (lf 105564391079976)) (node (lf 87046201075363972919820304) (lf 4228341791) (lf 15638012073) (lf 1695939))) (node (node (lf 1155205) (lf 468400752277372936) (lf 1794253) (lf 3178785)) (node (lf 10805715085) (lf 35737416572945) (lf 6510288969) (lf 1597575)) (node (lf 50031738707987) (lf 106115288719513) (lf 15772459235) (lf 11543371820)) (node (lf 1335331) (lf 4362584096) (lf 827437) (lf 15033172047))) (node (node (lf 22541666164741) (lf 96218878664867) (lf 1712335) (lf 3211591)) (node (lf 10403111059) (lf 12953460905) (lf 778331) (lf 94568200896536)) (node (lf 6375612447) (lf 7010609527555859234970) (lf 61029808365639) (lf 15436513382)) (node (lf 10773096719422698307588) (lf 9445602264933327044768) (lf 140753461969072) (lf 10773096719422698307588))) (node (node (lf 7379454317793297612932) (lf 6936768500368374268044) (lf 12470404365078690807826) (lf 3211615)) (node (lf 30238247673875) (lf 12550824099) (lf 6510338139) (lf 12080873500)) (node (lf 1318945) (lf 864795044787617948) (lf 57731273498665) (lf 117660227125306)) (node (lf 125906229436549) (lf 15369576645) (lf 1126035161941164210) (lf 125906229436549)))) (node (node (node (lf 1204359) (lf 6715398561535624495238) (lf 114912455614661) (lf 3326211)) (node (lf 1433759) (lf 16040452267) (lf 8191327264458147414166) (lf 11543085063)) (node (lf 396334361072549896) (lf 105015642841255) (lf 1153045214564909216) (lf 13892911144)) (node (lf 123705863954585) (lf 106115691405487) (lf 876643) (lf 15033983072))) (node (node (lf 13221798021) (lf 128105521160359) (lf 1794243) (lf 3309863)) (node (lf 14026940553) (lf 106114751783085) (lf 15101272279) (lf 1105999)) (node (lf 120409073885339) (lf 101716973658265) (lf 15772442787) (lf 125355869110316)) (node (lf 11208532131) (lf 106115691421857) (lf 7449927727) (lf 15436734566))) (node (node (lf 40133852274697) (lf 129205167038635) (lf 1712209) (lf 3195211)) (node (lf 1286291) (lf 3691405347) (lf 14967070931) (lf 105563317338136)) (node (lf 6375596055) (lf 9224218816401005428890) (lf 468430992672604198) (lf 13087719478)) (node (lf 125905424130211) (lf 581699) (lf 811059) (lf 125905424130211))) (node (node (lf 95118293082253) (lf 846771849111306380) (lf 14430134419) (lf 3342691)) (node (lf 47832447000599) (lf 12685090997) (lf 6376087639) (lf 10469531676)) (node (lf 53328528793625) (lf 35738356244527) (lf 7047258185) (lf 12885450816)) (node (lf 30239321546787) (lf 8412634141899923931268) (lf 135805122822326) (lf 30239321546787)))) (node (node (node (lf 1597603) (lf 1384489) (lf 8560226109437932765320) (lf 3211535)) (node (lf 2214731785) (lf 8781505959783715651750) (lf 9076798001593970114710) (lf 12214255623)) (node (lf 88520954929289) (lf 9076653869361651925142) (lf 1859683) (lf 126455112319016)) (node (lf 106113677893777) (lf 105015911309487) (lf 16846282987) (lf 15436636262))) (node (node (lf 319495) (lf 8560081976655523119240) (lf 14027432133) (lf 3178801)) (node (lf 1204243) (lf 12953460911) (lf 123709622509721) (lf 15033171975)) (node (lf 1286173) (lf 864792845495894168) (lf 468429893160960036) (lf 12886376512)) (node (lf 15235113123) (lf 141300197744817) (lf 16040911023) (lf 125359358771296))) (node (node (lf 92919001325701) (lf 1053944579064430763) (lf 15101206729) (lf 3342667)) (node (lf 1253509) (lf 11289668611578869858322) (lf 16846119067) (lf 10201194520)) (node (lf 12819112095) (lf 106115557187741) (lf 9076870068535266394278) (lf 123157516910646)) (node (lf 99517413531813) (lf 1630403) (lf 2023651) (lf 99517413531813))) (node (node (lf 918820095555379332) (lf 3288719399) (lf 1761367) (lf 3285391)) (node (lf 118207768879251) (lf 1499191) (lf 123710025195679) (lf 117658213859356)) (node (lf 53328528777241) (lf 35738356211743) (lf 128108608659657) (lf 117660629778496)) (node (lf 56628540153895) (lf 98531217785703672605851654) (lf 7449862207) (lf 56628540153895))))) (node (node (node (node (lf 286739) (lf 127004935774371) (lf 8486466157489704943750) (lf 17248813248)) (node (lf 9961593105864873607174) (lf 7449468967) (lf 423386749323591750) (lf 3219847)) (node (lf 118209782145171) (lf 34088551858214) (lf 6510338129) (lf 12080971816)) (node (lf 53330676293657) (lf 34638576148511) (lf 15638241481) (lf 13423370312))) (node (node (lf 4630814725) (lf 26940786647049) (lf 1486246157188972610) (lf 3277079)) (node (lf 5436219409) (lf 35737416605737) (lf 5973401673) (lf 12886007872)) (node (lf 7969822190145161576584) (lf 101717107974313) (lf 6913024035) (lf 11543273516)) (node (lf 123708011454617) (lf 1581121) (lf 876645) (lf 126457259802696))) (node (node (lf 1630343) (lf 32438613270563) (lf 647239) (lf 3178821)) (node (lf 369322658980085779) (lf 12953460909) (lf 123709622395033) (lf 15436144742)) (node (lf 2214846491) (lf 32438948806682) (lf 127558718357668) (lf 14362771542)) (node (lf 24741763391493) (lf 9445602264933595545776) (lf 140753462165712) (lf 24741763391493))) (node (node (lf 6198790635083801870468) (lf 97318390292645) (lf 6107619411) (lf 3277139)) (node (lf 1482885) (lf 12550856883) (lf 191321466421276) (lf 126454038577176)) (node (lf 12819095703) (lf 106115557138589) (lf 1908841) (lf 13087752250)) (node (lf 125905424130181) (lf 1459205866317692932) (lf 2056371) (lf 125905424130181)))) (node (node (node (lf 1204357) (lf 100617059360931) (lf 3837319124235667931144) (lf 3227907)) (node (lf 1695889) (lf 12819243183) (lf 122610110881991) (lf 10470088732)) (node (lf 1253401) (lf 105015777091751) (lf 123710025113761) (lf 11274838056)) (node (lf 106113677910173) (lf 4228309039) (lf 1049465172316979368) (lf 14362001475))) (node (node (lf 13221601413) (lf 468400752277356552) (lf 1925325) (lf 3178789)) (node (lf 14026940557) (lf 11215841098488869093392) (lf 53332287234073) (lf 13422362631)) (node (lf 10404368998033204142098) (lf 101717107875993) (lf 15369789603) (lf 13892943916)) (node (lf 2617548835) (lf 35738289045536) (lf 200118230614060) (lf 15034081376))) (node (node (lf 40133852209157) (lf 102816082665643) (lf 1695943) (lf 3227975)) (node (lf 12147957907) (lf 11879653521) (lf 745555) (lf 12080840728)) (node (lf 2080595991) (lf 9224227824150620029098) (lf 61029808136231) (lf 102266795671606)) (node (lf 10773348923200854310916) (lf 9445602263833815416992) (lf 1153052362061512880) (lf 10773348923200854310916))) (node (node (lf 1206988891270258692) (lf 846773498580123812) (lf 1761491) (lf 3277151)) (node (lf 47830433718291) (lf 12550824083) (lf 6510338135) (lf 100066027552796)) (node (lf 18144022470681) (lf 851282596235411612) (lf 7047274569) (lf 123157785346106)) (node (lf 6641602578041397330052) (lf 13490495621) (lf 16577781975) (lf 6641602578041397330052)))) (node (node (node (lf 1335431) (lf 8486285992611741450374) (lf 128106595147973) (lf 3350935)) (node (lf 1695903) (lf 12819226791) (lf 9076798002144061571222) (lf 11543830572)) (node (lf 48380659310600) (lf 105015642742935) (lf 1153045214564843680) (lf 117659019165736)) (node (lf 123708011454623) (lf 106115691405471) (lf 876587) (lf 15301640259))) (node (node (lf 1105927) (lf 128104984289445) (lf 1925315) (lf 3326247)) (node (lf 11879587985) (lf 11879702701) (lf 14564384969) (lf 1695879)) (node (lf 120409073901723) (lf 106115288604825) (lf 8634112179769926238370) (lf 126455380754476)) (node (lf 11476967587) (lf 141300197744829) (lf 13503516619794991923246) (lf 123159664394326))) (node (node (lf 40134926016521) (lf 102816082649251) (lf 53331750363153) (lf 3244363)) (node (lf 1482899) (lf 3691405331) (lf 16846151899) (lf 10201096216)) (node (lf 3468267126628559306774) (lf 9224227823600260169882) (lf 495453140528185382) (lf 109963377180726)) (node (lf 99517413499043) (lf 680003) (lf 679987) (lf 99517413499043))) (node (node (lf 112711552868493) (lf 846773498580074636) (lf 1728709) (lf 3178861)) (node (lf 84022336846697872777953286) (lf 12416622757) (lf 6376054815) (lf 13087506460)) (node (lf 53330676293663) (lf 35738356244511) (lf 7047258153) (lf 13087801408)) (node (lf 56627600613411) (lf 1630279) (lf 16846250171) (lf 56627600613411)))) (node (node (node (lf 873787397950718084) (lf 22542605918217) (lf 8560262138234951729288) (lf 3244303)) (node (lf 3288473609) (lf 1450033) (lf 1777753) (lf 12214919222)) (node (lf 119307817394327) (lf 9076626847213796245654) (lf 6913040483) (lf 12081004588)) (node (lf 123705863938193) (lf 105015911309471) (lf 16040943787) (lf 13893173320))) (node (node (lf 581639) (lf 8560118005452542083208) (lf 13758931085) (lf 3211569)) (node (lf 1812127763) (lf 106114751766697) (lf 119311441666201) (lf 15033491552)) (node (lf 2214830107) (lf 864792845361676440) (lf 127558718603460) (lf 1474627)) (node (lf 8338730055520019054755) (lf 106115557105825) (lf 1076488969238724782) (lf 126458870415456))) (node (node (lf 110511187370117) (lf 1053944579064422562) (lf 123709085524113) (lf 3178833)) (node (lf 1482905) (lf 12282405043) (lf 1126021967331868826) (lf 13892780056)) (node (lf 14966595743) (lf 103916399665325) (lf 8781695141208057757862) (lf 125356540198966)) (node (lf 95119098552453) (lf 1728707) (lf 2023635) (lf 95119098552453))) (node (node (lf 918828891648401540) (lf 4228259887) (lf 52232775720983) (lf 3309935)) (node (lf 100615985504407) (lf 34638307680295) (lf 123710025162911) (lf 123155772080156)) (node (lf 35736342732817) (lf 4362592311) (lf 128108608659625) (lf 123158187999296)) (node (lf 88858040197222780681601030) (lf 98531217821735768159698950) (lf 901214) (lf 88858040197222780681601030))))) (node (node (node (node (lf 548899) (lf 100617059377319) (lf 1646665) (lf 3162371)) (node (lf 1187975) (lf 7449600047) (lf 423386749323591702) (lf 10200743943)) (node (lf 118209782210711) (lf 34088551858198) (lf 6510338081) (lf 100066832859176)) (node (lf 53330676293649) (lf 4228341815) (lf 15638241449) (lf 1695811))) (node (node (lf 1122437) (lf 468400752277372964) (lf 1695949) (lf 3326231)) (node (lf 2951695242168969035784) (lf 26941055115281) (lf 48934106505241) (lf 1597447)) (node (lf 32437539397651) (lf 101717107974297) (lf 106993846205060452603936802) (lf 13087637548)) (node (lf 123708011454609) (lf 35738356162593) (lf 7181475885) (lf 14362001487))) (node (node (lf 1122313) (lf 58827831877675) (lf 778319) (lf 3195205)) (node (lf 1237139) (lf 11879686289) (lf 1008925627905540248) (lf 85772107743256)) (node (lf 2214846487) (lf 138001528627387) (lf 1892455) (lf 15033860192)) (node (lf 55528357437477) (lf 9445602264933595545760) (lf 140753462165680) (lf 55528357437477))) (node (node (lf 7379382255801213173892) (lf 103915728511147) (lf 5839151123) (lf 3277149)) (node (lf 810733705035399300) (lf 12282388643) (lf 1826911) (lf 92369446043676)) (node (lf 14966579351) (lf 106115557073053) (lf 7047274597) (lf 109963645616186)) (node (lf 99517413499013) (lf 1459221259480481796) (lf 1859795) (lf 99517413499013)))) (node (node (node (lf 1335429) (lf 127005875298467) (lf 3837319128084159971336) (lf 3252619)) (node (lf 1302663) (lf 11745452199) (lf 122609976533143) (lf 11274616839)) (node (lf 48380659310614) (lf 105015777091735) (lf 1153045214564909264) (lf 13087604776)) (node (lf 123705863954589) (lf 4228309023) (lf 1925227) (lf 14362894422))) (node (node (lf 1351813) (lf 92919941079177) (lf 1794255) (lf 3326245)) (node (lf 10805715081) (lf 11215908654132681342992) (lf 6510288921) (lf 13422878792)) (node (lf 102815008792731) (lf 106115288703145) (lf 15772475619) (lf 117659287601196)) (node (lf 3422855203) (lf 4362469408) (lf 1957999) (lf 15302516836))) (node (node (lf 40134925950981) (lf 102815948431523) (lf 1827023) (lf 3342663)) (node (lf 1253523) (lf 12953460881) (lf 745499) (lf 100065759117336)) (node (lf 6375596059) (lf 9224227824150620029082) (lf 495453140528414790) (lf 105565330604086)) (node (lf 95119098552483) (lf 1597507) (lf 140753059315888) (lf 95119098552483))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 1794259) (lf 3318163)) (node (lf 30238650343447) (lf 12685058227) (lf 53332690001951) (lf 102265050841116)) (node (lf 35736342749213) (lf 1564735) (lf 7047274537) (lf 125356808634426)) (node (lf 8412490009117514285188) (lf 15369609413) (lf 16577781943) (lf 8412490009117514285188)))) (node (node (node (lf 1335443) (lf 8486322024707362447494) (lf 110514274869385) (lf 3178765)) (node (lf 927837191354318982) (lf 16040452263) (lf 9076770979996205891734) (lf 1474567)) (node (lf 10805780631) (lf 7010591510958326464662) (lf 9445746397715736690848) (lf 123156577386536)) (node (lf 106113677893785) (lf 106115691372719) (lf 7449960547) (lf 15302418532))) (node (node (lf 73735) (lf 6789194545579406164104) (lf 1925339) (lf 3195179)) (node (lf 14027202705) (lf 106114751783081) (lf 14564384921) (lf 14362001415)) (node (lf 120409073868947) (lf 864792845495992472) (lf 1876069) (lf 12215287862)) (node (lf 11476983971) (lf 106115691389089) (lf 16040943847) (lf 125358687682646))) (node (node (lf 40134926082057) (lf 129205167022243) (lf 1513262256791076880) (lf 3260747)) (node (lf 12147990681) (lf 3959840803) (lf 14967070875) (lf 13087473688)) (node (lf 10805829787) (lf 106115557187765) (lf 128108608413863) (lf 13893025846)) (node (lf 125905692565667) (lf 811075) (lf 6577340466) (lf 125905692565667))) (node (node (lf 95118293049477) (lf 1433647) (lf 1777861) (lf 3211631)) (node (lf 84023517546408279781031942) (lf 12685058213) (lf 105784551419033653416149022) (lf 109961632350236)) (node (lf 18143888220177) (lf 4362592315) (lf 7047028777) (lf 109964048269376)) (node (lf 30239724216359) (lf 56630687899719) (lf 16846119099) (lf 30239724216359)))) (node (node (node (lf 1089541) (lf 26940786663433) (lf 8560262142083443769480) (lf 3293455)) (node (lf 5435957257) (lf 26941189365801) (lf 53332287348809) (lf 12482723847)) (node (lf 119307280507017) (lf 9076653869361651826838) (lf 7181475939) (lf 100067101294636)) (node (lf 123708011454621) (lf 864796144299262110) (lf 15772442795) (lf 117661166649416))) (node (node (lf 1122439) (lf 8560118009301034123400) (lf 114362968211596) (lf 3309873)) (node (lf 3422740499) (lf 97318390276241) (lf 15101272265) (lf 15301640199)) (node (lf 88521223397517) (lf 1531963) (lf 127558718603428) (lf 1597620)) (node (lf 1351717) (lf 141300197728433) (lf 16040927441) (lf 126459138850916))) (node (node (lf 92919001391241) (lf 1417261) (lf 14027399313) (lf 3211601)) (node (lf 12147990661) (lf 12550840499) (lf 794715) (lf 117657945423896)) (node (lf 10671579287) (lf 103916399665309) (lf 9076843046387410583718) (lf 126456051843126)) (node (lf 125905692598437) (lf 1859779) (lf 2023603) (lf 125905692598437))) (node (node (lf 918828892453707908) (lf 7449485359) (lf 52232641470487) (lf 3342703)) (node (lf 118208171548823) (lf 34638307680279) (lf 1008928926708908190) (lf 125354795368476)) (node (lf 53330676293661) (lf 4362592303) (lf 15638257865) (lf 125357211287616)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 901182) (lf 88859811084653856798556166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b7a3e0c3eb08f1 0xc1a3e1c4a1095e 0xc123e2c4870baa 0x7ec2a887c78ba6) (w 0x10d621a801c8f93 0x1f2e2c0820b047d 0x1f360ed81e90b19 0xab430c86830c75)) (q (w 0x185430947cf810a 0x1a0432a47d18012 0x1f4e00484250c1a 0x1836004860f0c19) (w 0x21430586850c35 0x2cc2e7460f8012 0x1f562c382cd0482 0x1f523ebc4610a29))) (q (q (w 0x6141d547d583c6 0x9c40da825c8fb3 0x7a429f47db84ea 0x1f7e0fd83048fbb) (w 0x1f860ca81a7012d 0x18823f1c1b70431 0xc2230ac0850c2a 0x1e92310c5510ba6)) (q (w 0x3743a047e58ade 0x1fa623684908fcf 0x15423f5c4a90f3d 0x11b424a47ed83f6) (w 0x1fc627385fc8fdf 0x4223f9c179075d 0x125a3fac15f0196 0x59408547f788da)))) (q (q (q (w 0x194a3fcc319063a 0x214212861b0d0a 0x1ff61c386008ff7 0x1c2a3ffc1630271) (w 0x1e8a199c3310666 0x171a400c7110b0e 0x1a8400e48038596 0x159c29d47658eca)) (q (w 0x1a1431b48058a3a 0x201e06e873a8c6f 0x202616082cb0e45 0xaf40ed832f046d) (w 0x203617082f89017 0x25a407c1d105f1 0x81c11f4811856e 0xe5c18b4813856e))) (q (q (w 0xa340ad8096902b 0x80c1738316851b 0x20662ef831e902f 0x20561038815072e) (w 0x107240dc395012d 0x207600e83d907b6 0x207e10182e70639 0xd3a410c3eb0a81)) (q (w 0x17b424b48238bb2 0x162c3a0482587fe 0x20a61be85fe904f 0x25a415c5290a79) (w 0x77c120482d8522 0x93c136482f8582 0x8fc0d982409063 0xd4c0ad882c9067))))) (q (q (q (q (w 0x18020adc157069e 0xe4c40d482d89da 0x206e12783528727 0xd3a41ac39b0699) (w 0x194c212483786ba 0x20ee296853e9073 0x8fa41ec3eb0a79 0x93441a4295852a)) (q (w 0x4bc1ce834e906b 0xc1a41fc835012e 0x27c2044841870e 0x6b40fe4843881a) (w 0x179c2af4845843a 0x1092423c3ff104a 0x25a304c6090ca2 0x1072424c2cf0576))) (q (q (w 0x14f2425c05d07da 0xae404b484d8a56 0x213e1be83a88573 0x1502428c16b0755) (w 0x1502429c1e507e2 0x215629483eb0af6 0xbe242bc3ef08f1 0xcc442cc35705be)) (q (w 0xb2419a83ca90b7 0x15c4114485d8342 0x57c09c485f83f6 0x21861a6834b0bee) (w 0x157a431c57d0471 0x14a42f683ff0af6 0x15c258811090cb 0xa3c0db825c90cf)))) (q (q (q (w 0xfa425a847884bb 0x7c42a948698bc6 0x1094308865690d7 0x8b232bc6670c23) (w 0xfbc2a14667838a 0x21be101831890db 0x14fa08dc11b046d 0x15c08a48718afa)) (q (w 0xc6a43ac17b10e7 0x5e41d548778202 0x195632a842490f3 0x14fa43dc1050639) (w 0xcbc17c487d8af2 0x22062f2887f83c6 0xc620bfc17f075d 0xa941d748838416))) (q (q (w 0x221e28e854e910b 0x43a30dc61b0109 0x12b443a488981e6 0x222e1b182f890eb) (w 0x25a446c5af0b95 0x154a159c2c30566 0x3cc183488f87ee 0x3bc075860e9123)) (q (w 0x2256074810e9127 0x103a44bc5e70ac5 0x177423c489988aa 0x196e32d84249137) (w 0x2bc013812100cd 0x4861948814815f 0x192240ac0f30221 0x181c00446498d02)))))) (q (q (q (q (q (w 0x13a424246078d06 0x18411f44e988ca 0x227e12781bc913b 0x22860e7824f04d5) (w 0x16f22cec59d04b1 0x25a451c5290a56 0xd6c1a746a18d42 0x17c05c48a585ca)) (q (w 0x22a61fb8488914f 0x1c42408c2c91021 0x15b438d47e58fca 0x25a3f2c7e50aee) (w 0x1fc2455c399072e 0x16bc2ff48ad8b5e 0xc62458c36f115f 0x11c20f48b3840e))) (q (q (w 0x22de19a83cc916b 0x180245cc36f0791 0x17941a548bb86de 0x120c2a9434b86a2) (w 0x124c2ee849886a3 0x17fc2d785c68927 0x22f60ef85448933 0x18ae30c86830c55)) (q (w 0x21245fc0e910cd 0x13cc3fd462b8c56 0x4e41a748c189ea 0x17d4129834c9187) (w 0x1da435048c585ca 0x7e00f860c8d43 0x231e2f881070635 0x16d432986850ced)))) (q (q (q (w 0x139c3004653884a 0x232e2fa834c9193 0x19ca466c24f0699 0x2429386130c86) (w 0xb1c15a80968c27 0x116c25c850e856b 0x1a0c33a85ac919f 0xc6a2d6c4250ca2)) (q (w 0x14b40de4651820a 0xa3605a828c8ceb 0x8a2128c25104d9 0x182c00448d183f6) (w 0x826104829a8013 0x1562305c0f30611 0x1542469c5ed07fe 0x1043fa48d58a3a))) (q (q (w 0x2be01f80ae8feb 0x1aa2cec2930b39 0xf6c201406b807e 0x16f622885bc8807) (w 0x1012200c3db0801 0x113c280440587b6 0x14d61ef85348a03 0x13fa1f9c3d907e5)) (q (w 0x10c10c44ff889e 0x84e02182128433 0x85a10ac0430429 0xa3c3f142178086) (w 0x4260208108851f 0x118a085c0410215 0xfc03344638896 0x19601f806480cf))))) (q (q (q (q (w 0x228a034c03f00d1 0xe407b47e388a2 0x115e221845681ef 0xfea1fcc03d07f1) (w 0xf41fe43fb807a 0xf961e883e487fb 0x13da1f3c3d107cd 0x11242da44f7888e)) (q (w 0x149e1eb85268b6b 0x7fa235c3d508d5 0xe407a41ff8076 0x7f601d81fc81eb) (w 0x20ba409c3291025 0xb44420482f8b0e 0x20d617288349083 0x212a422c0371089))) (q (q (w 0xe44452484b8986 0x211e2f688469147 0x194a0adc09502b5 0xb9441f46538892) (w 0x224e01c8892907f 0x21230ec61d0109 0x187c04246198c32 0xb6e32082da810b)) (q (w 0x11aa212c6590849 0x1994235461f8cc2 0x11ae331846a8c83 0x1862293c6730a4d) (w 0x1a1432346198d06 0x2634280088c8f 0x187a32cc6851071 0x1a1416d461f8d0a)))) (q (q (q (w 0x1936340864c85b7 0x19e2235c68108d5 0x19bc04246618cf6 0x10963378424810b) (w 0x18a2313c6430c4d 0x190c31746298c86 0x18d632186348c5f 0x721efc3df0039)) (q (w 0x10a400e43d987b2 0xf761ee801c8853 0x721e7c3cf0039 0x10cc00e43db87b6) (w 0x190e353801c8867 0x72331c7890039 0x1e1400e46658f16 0x19ce393801c8cdf))) (q (q (w 0x7233cc70f0039 0x1bd400e467b8f2e 0x1a0e3cd801c8d03 0x72342c78f0039) (w 0x1dd400e46a78e7e 0x1c3e3a9801c8deb 0x7236bc6d70039 0x6421c401d8f26)) (q (w 0x4600884388033 0x10e200dc01b0871 0xf4c1fc44398d56 0xfee1e983fa87f3) (w 0xfe21fec3d307f9 0x11141fd43f9888a 0xff622283fc87f7 0x100a332c6b50cc9))))))) (q (q (q (q (q (q (w 0x11342004403889a 0x101622684048803 0xf3a147c043051d 0x1141ed43cf8d52) (w 0x190e01a864287b7 0x10e2331c6b30cc5 0x1abc33744398d6a 0x19ce34a86728cdf)) (q (w 0x19ea33cc6910cf1 0x1a34340467b8d82 0x1a0e36286828d03 0x1a9a342c6b90d09) (w 0x1a9437a468d8d32 0x1aae34e870e8d4f 0x7235ac6890dad 0x23c0ad401d8d7a))) (q (q (w 0x1b5e1b0883e82b7 0x10ca37ac02d00f5 0x176c2b0470f826e 0xbac1a9455d8aba) (w 0x1c9e29085d68ac3 0x196c30886410fa2 0x208a320c4eb09da 0x16405c473f8bbe)) (q (w 0x17dc387834e8ea7 0x4cc2fb88a28eeb 0xbb417584328f0b 0x1e2e29585ea8f13) (w 0x124c24a85ed0805 0x12bc25586d88f1f 0x1b8425887a08f27 0x12c436f47938f26)))) (q (q (q (w 0x1fac36c4797894a 0x12c436747978f2e 0x17dc26e479b8eaa 0x1ed425486e08fa3) (w 0x12a434247c38f86 0x12ac3d647eb8d6a 0x12bc36e48238f3a 0x180c1e448398f5a)) (q (w 0x232c00d483f858a 0x185433848a3849e 0x52c26584f70142 0x229630083ab0752) (w 0x232e16881f70609 0x235e0f981c10451 0x224c0fb829f0455 0x236e0f9889291b3))) (q (q (w 0x13da1c1c3831195 0x7dc46d48cb8cda 0x6c00c868091b7 0x6c00c876491bb) (w 0x210446d83048ecb 0xea246dc38705a2 0x179c24848df854a 0x6400d867291c3)) (q (w 0x23961fa849291c7 0x239e17081d505f1 0x6c00c80110d4d 0x64008868c91d3) (w 0x4447148eb8036 0x23b6025822891c7 0x45408780511125 0x225e44b849a91df))))) (q (q (q (q (w 0x23c602881830229 0x23ce27584f10ff5 0x154a3b2c0110ec9 0x7ec2b588f58a3a) (w 0x187432683fa91ef 0x4400c86aa91f3 0x1bf247dc7570036 0x42a47ec18502f2)) (q (w 0x1d0c47548ff818e 0x24061bb882c91d7 0x240e01c80370221 0x23a246ec01111b9) (w 0xddc43c48e98ef2 0x241e1c58600920b 0x1802484c3991091 0x16bc2ad490b86ee))) (q (q (w 0x243e2788906921b 0x24461ea83d70bad 0x112622484470bf9 0x18020c5c62b0315) (w 0x241a489c1490296 0x6041d6490782a6 0x241c08749158556 0x19ac27b49179226)) (q (w 0x12c012822c9233 0xf741ef85ea9237 0xe401b8112923b 0x24862928552923f) (w 0x1d4648882d10ea1 0x1eea491c0570451 0x8aa492c73103d2 0x452493c2270042)))) (q (q (q (w 0x43a494c0510302 0xc8c17c492b82a2 0xe3430d492d85ba 0x6141d7492f871e) (w 0x24ce22d85149263 0x24d602881770229 0x1fca49bc2a70459 0xe141834939854a)) (q (w 0x24ee0bd810e870b 0x24f611681ad0455 0x24fe02581c90459 0x7324a0c52d0a85) (w 0x7cc11341cd8c5a 0x12c333462d8382 0x250e316860d0ccf 0xc8c1e68909078d))) (q (q (w 0x251602981149213 0x1cac34987250ff5 0x1aae17186aa8e57 0x76433980d10dd1) (w 0xb7417c81eb03d2 0x15c20749478646 0x5360a683429293 0x252e1b283630dd1)) (q (w 0x103232bc65709c9 0x3bc089494d80ae 0x6041d7494f82e6 0x1fea4a9c2ab12a3) (w 0x4524aac6bb0f22 0x18fc15749578142 0x17fa4adc08512b3 0x3dc089495d870e)))))) (q (q (q (q (q (w 0x18fc157893c92bf 0x18fe30d80850012 0x156a445c1e91115 0x25862f78531041e) (w 0xdfc1d449638afe 0xa9449842a38546 0x1954290860c92cb 0x73630381cc92cf)) (q (w 0xe12303c5d10aa5 0x194a1c2c2d101de 0x5141a1496984fe 0xa1413f8226828b) (w 0x1c9e16b872692d7 0x13dc2da86610cd9 0x18dc33b85b48cc3 0xdd40a283aa8c6f))) (q (q (w 0x16e62dc85ca828b 0x2552336c5290fb9 0x16bc2fe46778f56 0x251e4a5894692ab) (w 0x1c724b6c1eb0ce5 0x196a4b7c6eb06ce 0xd0c2ca812d0c52 0xd0c05e812d8682)) (q (w 0x18a629687dc8b2b 0xf324b8c1e90a89 0x224a4b9c2c506c6 0xc2411581c5054e) (w 0x15c40fd885f11ae 0x13b42fe485f80ae 0x25de1be860092eb 0x1bba4bcc1fb0455)))) (q (q (q (w 0xb54004497b86ca 0x3b4307497d85a6 0xba41ec497f81e2 0x95c0de498185ce) (w 0x119423387d29307 0xb74193831c930b 0x26260258114930f 0xfca4c5c4590a31)) (q (w 0x564084498d8062 0xfe43268654931f 0xb7c1ae82f89323 0xb3415c499383b6) (w 0x233617588cc8573 0x2656004864b07f1 0x10424cbc1750755 0x139c3c7499980ae))) (q (q (w 0x14a42af499b81d2 0x182e0fd860a933b 0x153a4cfc2c90799 0xfd424549a187ee) (w 0x26962e8854e9347 0x269e023829d046d 0x11e24d4c0e90925 0x31c08449ab88da)) (q (w 0x26b624b849102ce 0xb9c2f7820f0641 0x26c61b1892c935f 0x26ce1bf83810ff5) (w 0x26d61558187075d 0x12224dbc97d0611 0x25f430d49b98baa 0x26f610e81109377))))) (q (q (q (q (w 0x183e0fb81f30c1d 0x137c32d85a90559 0xdec30a86190c76 0xb042e342ad86f2) (w 0x26fe303848486f7 0x27e04f809b0a15 0x17324e0c02307cd 0x1fa24e1c60308b6)) (q (w 0x21943b549c5896a 0x16dc297855a938f 0xb2c19782389393 0x16dc29788d29397) (w 0x19b62bc866c91a7 0x104420584a507f9 0x9fc13d85508817 0xcb407e8124939b))) (q (q (w 0x274632283e4939f 0x4042f884b70fed 0x25c07e831e93a7 0xcd416482b71156) (w 0x147e28f8966863f 0xc224b3c1b7046d 0x76440649bd937a 0x15c256811493ab)) (q (w 0xc5e40c831693af 0x20da37cc6f911b9 0xf6c2af481985be 0x20de29481e503a6) (w 0x8f243dc2e910f5 0xf6a46ec2390162 0x155c20149d985ce 0x276e01381248aaf)))) (q (q (q (w 0xc72034c0690249 0x158a4eec2e7041e 0x4524efc52f0b6e 0x57c08549e1809a) (w 0x278e0c289d682bf 0x9024f2c0610481 0x40c18d49e780c6 0x27a617488ab012e)) (q (w 0x186c4f5c4f10c01 0xa4412c49ed925e 0x11e406a83d893df 0x19ec06886fe93e3) (w 0x203e170880e93e7 0x17fa4fac1e50481 0x27e61bf89f78b66 0x1222065c0cb02bd))) (q (q (w 0xb9c437415f8c0e 0x8e4014823e8c0f 0x104021831c90df 0xc740b2831893f7) (w 0x27fe1f187d293fb 0x223e2b4851d111d 0x280623981050935 0x156a47ac56911e9)) (q (w 0x902501c531040a 0xf7a02cc2c900b2 0x281623c8031018e 0xb94103839b0631) (w 0x2374033823c940f 0x22ac46380969413 0x22c03388129417 0x10060228400941b)))))))) (q (q (q (q (q (q (q (w 0x8e23fcc9fb0ff1 0x81c15b8a0d0052 0x15f44ce40299026 0x384069868c933b) (w 0xb9c174868c941b 0x13b42758990941f 0x28462f880ca9323 0x284e10585ef1339)) (q (w 0x122250ac5db0a7d 0x27bc1a949a5934a 0x5c00684370eea 0x24ea09bc13705da) (w 0x192251c0f30946 0x12c4dd47758166 0x75c128493b80a2 0x100e02284029377))) (q (q (w 0x1bd2202c0450809 0x10c2ab46f5887a 0x1d963b487648aaf 0x25ba3b4c72d11c5) (w 0x15fc46948e39296 0x252e2f88a0091a7 0x56a43dc5f110f5 0xbac4c1415b8112)) (q (w 0x21f6294887c92df 0xa209bc5f7026d 0x15f441b40298652 0x228e17588a2906f) (w 0x27a24c1c3d51309 0x179c50249858026 0x2646223899093d3 0x2302479c44711e5)))) (q (q (q (w 0xe44bf48c1888e 0x183e01d860e92ff 0x22624f7c3d113fd 0xdc49d49ff895a) (w 0x111e22386409277 0x4da320c53312dd 0xf4c4c841378026 0x264602989fe92df)) (q (w 0x14f2223c911088d 0x4cc3e849ff8bce 0x94c2db85a29403 0x24360f8890c84a7) (w 0x227a502c46d1359 0x227e1758531039e 0x17e20c4c62b0311 0x18ae48e84350866))) (q (q (w 0xc640de8291073d 0x137c3fd429193fa 0xdf43ae4a178b4a 0x17dc099834e9433) (w 0x15862fa85609437 0x44a50ec0570ea9 0x28860c18a1f80a2 0x288e30082870bf9)) (q (w 0x1cda355c2e10d55 0x139c45d4a2581c6 0x27fe2c289fe944f 0x206a514c09d0229) (w 0xd8409985f70f12 0x206e1c383048f13 0x168a44cc0551131 0x58436b83a10532))))) (q (q (q (q (w 0xe4c29985610bea 0xd8403c80730036 0x93c00a800f0f12 0xe861b081408533) (w 0x9c22b0c1d710d9 0xa6400a86d7856a 0xd841a6835302c2 0x9c2436c2eb049e)) (q (w 0x541278299051a 0xd24436428d86c2 0xa3614c828d0742 0x228c03c824f04e1) (w 0x540078789051a 0xd2c09782b506c2 0x93c00a8361051a 0xa66102889e851b))) (q (q (w 0x206a145c28b042d 0x138c37c434985a2 0x109c0d281970f5a 0x225a1d0c42f0862) (w 0x3ac18447898bda 0x1992436c2d51037 0x227e06a889781ca 0xbe2032c02700c9)) (q (w 0x78c4e548a3864a 0xaa43fd4a2b8b0e 0x28be1928992945b 0x1ea4518c5f10fd1) (w 0x28d6152884e9467 0x1be251bc1fb0691 0x35c37c4a3981c6 0x10bc218842709c6)))) (q (q (q (w 0xdbc1d083c29477 0x28ec3a143a1905a 0x69428a4a3b8f5a 0x112c2278a3b0c06) (w 0xbe41de85149477 0x6fc3a1832305ba 0x16143ce8057045a 0x112c22785ab0f5e)) (q (w 0x180c162872d053a 0x172c51d86dd0aca 0x28ee22584510c06 0x113c24e84a91465) (w 0x138c51c4a33889a 0x10bc2188427147b 0x1de451d87ad0e86 0x1ea43c487b29477))) (q (q (w 0x20b43ef81f101d2 0x11441c383491082 0x1d5c168844d089e 0x7c40748788947f) (w 0x1f7c18283070f66 0x1e26226844f08a2 0x216c3ce80570db9 0x71c3d787430b0a)) (q (w 0x1594113822b037e 0x71e162872d053a 0x15e442dc5ab0f5d 0x1cb40e381fb0f66) (w 0x65c4614a41858a 0xdbc2b183c30bc2 0x2ec3d487890bda 0xcc44be80090742)))))) (q (q (q (q (q (w 0x15c02a86dd13da 0x10bc04a8451009e 0x1e1c358844d0882 0x1cb204ac2df06ae) (w 0x2164066866503ce 0x17b42b185310b56 0x114419883a10f52 0x227a0cbc357089a)) (q (w 0x113422885630a62 0x119c00f83f2913f 0x288424384790c3a 0x1ea426384ed01e6) (w 0x253c44f85dd0bda 0x109c04a81970dba 0x1d5c3c386b10882 0x140c411879d0f5e))) (q (q (w 0x1ecc2bc857f0e86 0x7c40f981fb03ee 0x109c51f87651482 0x28ec3ab8431085e) (w 0xcc41d0401f8ef2 0x12042a9409586ae 0x290404a8742832f 0x12dc24940958ef2)) (q (w 0xf0a1d0c44d089e 0x3a4185836f022e 0x1d0c1ab83310742 0x1d9452080950f52) (w 0x10c42178427147e 0x2563bc8a3b0eae 0xe341c7893b0221 0x1e1c22083090616)))) (q (q (q (w 0x714478895a8743 0x131e3588441124e 0x1ebc02b85850f39 0x224c0e081c30c7e) (w 0x15943c386b10882 0x131c47880eb01de 0xe841c680ef098f 0x16ac15745dd8aca)) (q (w 0x18642c2863b0f5e 0x89c02b80510f3a 0x11041c685dd0452 0x20e41d080ef0d62) (w 0x28ec3ab85650a06 0x8a22eec0950dba 0x1e1c220893b098e 0x1e72263c0ef0aca))) (q (q (w 0x1ecc115857f00ae 0x1e2426385b304fe 0xe843d485dd0bfe 0x25436e85031072) (w 0x3cc2b28a3b0eae 0x25436e88390742 0x140c51d8757003e 0xd240e38764803f)) (q (w 0x7ec2178431084e 0x216c3ab85790f66 0x180c2e582c50e5a 0x114451d801f0f5a) (w 0x1cb200fc7790896 0x71e1b180958b56 0x71c06a880f112d 0x1c4c3bc8743065e))))) (q (q (q (q (w 0x7c38985870f5e 0x109c0bf8a38803f 0x5fe14e842f0862 0x172a0e3c1fb0615) (w 0x112c228860502fe 0x5fe281801f074a 0x28e21d0c1870c29 0x144426086dd0fe6)) (q (w 0x113c21383af02d6 0x131e21784310896 0x17fc45285911181 0x1e1c35884410c02) (w 0x1e744d087b28bbb 0x16943d785850af2 0x18fe2b285930b22 0x164431f84f70bf9))) (q (q (w 0x38c37c84e10ff6 0x17741c086150ce2 0x10c421384c70556 0x1e1c3588441085e) (w 0x252263c2a30f5a 0x2562c387af0582 0x19c332896704d9 0x35c06880df06d2)) (q (w 0x9ba1b4c1db011a 0x1ec3328237036e 0x37407280d500ce 0x16ac39681db06d2) (w 0x162c19287af012a 0x109c26387130b0e 0x2360bf801f011a 0x132c48980a10ff5)))) (q (q (q (w 0x17fc1d5859104fe 0x11041be884f0c02 0x158a04ac7870d62 0x2543ab417f91c2) (w 0x28c200fc01f011a 0x236226844f0966 0x6f200fc01f0e85 0x17c443b40958bb6)) (q (w 0x11360fc822a86d3 0x1442263c0dd0e85 0x112c22783af02d6 0x12141fb85b4889f) (w 0x132c3d4879d0bfa 0x23425f8423099a 0x19a433f850309ca 0x1d5a046c7570c2a))) (q (q (w 0x232211ca33109e 0x5c41d4884f06fe 0x113c1d781790302 0x110430187790846) (w 0x17142e4829d0d62 0x1b74228844b003e 0x28f43a1401f898e 0x10c4213801f0f5a)) (q (w 0x3a4245401f885e 0xc645088316811b 0x108e307830882e3 0xc5a213c3f70909) (w 0x19341fc442f81d2 0x11061b883a88863 0x1f02225c3770755 0x17d4129444f896a))))))) (q (q (q (q (q (q (w 0x13542f542538a5e 0x2cc05b823e88a3 0x20dc4298a08898f 0xc423c44e58a52) (w 0x13962be84e48bbb 0x9e0ee80270475 0x20f20eec83710c5 0x7c04b463f8a52)) (q (w 0xe4e00f8392812f 0x2122332c01f0fc1 0x7c15a4669803e 0x19fe00f88aa856b) (w 0xaca00dc01f0035 0x7c00c42b3803e 0x4600f80108033 0xae2358c01f1211))) (q (q (w 0x7c50542b9803e 0x1be600f89848dbb 0xa3218fc01f063d 0x7c408428d803e) (w 0x7e00f86d68e27 0x6f2227c46d089d 0x14a429f45a18b42 0x6cc10946d783be)) (q (w 0x7c41b783168427 0x1d0e0a881128e5b 0x1d5e0208043062d 0x1d960208045092d) (w 0x44a3bcc01b0cdd 0x83c3fc478781d2 0x1e7606380e68f13 0x1a0a3d4c52d0bd5)))) (q (q (q (w 0x1eb600c801b0022 0x1ebe00c801b07b1 0xfc41f787b38872 0x1fe600881ec8fc3) (w 0x20462bb85750f45 0x1502411c2e913b1 0x81c04b48378fc2 0x82c411899c9073)) (q (w 0x14a442985eb1093 0x21bc411485b8afa 0x208e2f4820b0abe 0x214a431c59112d1) (w 0x1e2c3f0486f8afa 0x225e107855e90ef 0x2de2e280b70b8d 0x19ea44fc2b90f95))) (q (q (w 0x22ae00880190036 0xdea461c0190d69 0x114c208437b8b02 0x6840c8809691c3) (w 0x2426105831e8323 0x230a4a7c055081d 0x1bb2461c0110036 0x21bc424495b944a)) (q (w 0x36c1ed48498bd2 0x24724b3c9d310df 0x1e2248ec0d501ca 0x14c444b4789802e) (w 0x5360a68594912f 0x17f22cac46f1401 0x27724c2ca230ca6 0x138c375499d8bde))))) (q (q (q (q (w 0x2776005868493b3 0x265a222c44511f1 0x5f430a48f98702 0x16a4442865b02de) (w 0xf4245499789c2 0xfdc37b49ed8072 0x282e04d81889403 0xf543c684ed0909)) (q (w 0x3644ec43d587a6 0xc5a4ecc0dd0e8e 0x154a41cc7571072 0x12142e886010e5a) (w 0x28415081888e5b 0x25a508c3ab0752 0x73c11b82b1057e 0x28860d68552857f))) (q (q (w 0x142a225c44b0e71 0x240439c4a25814a 0x28e627186fa9467 0x28ee1f585850831) (w 0x8aa51ec0dd0e8d 0x90c0de409f813e 0x290622f841e947f 0x1072046c08d0e59)) (q (w 0x1cb603183eb0b12 0x2362b683f70119 0x207e40f80cf10dd 0x274a437c8510249) (w 0xcb42f88101103e 0xdf41bb874c903f 0x7ac0ec86788e9b 0x16bc0f8855c9487)))) (q (q (q (w 0x28960508a24948b 0x18040e387c706a1 0x6221a8c1fb0ade 0xb41f94a478146) (w 0xe860ba83a0805b 0xfce155817d0759 0x5fa524c1fb111d 0x18042ff84e70b5e)) (q (w 0x5fe2f6830b03e2 0x1a0a525c2850609 0x5fa526c1d903d6 0x754418417f81d2) (w 0x293e13f85fe9063 0x26a246ac1fb11a9 0x15bc2aa862107ea 0x58409c49a983f6))) (q (q (w 0x20941ff817e82c3 0xd340b0835282ff 0x266e4cd860082c3 0x127c2b883f7137d) (w 0x26fe0ef8a14893f 0x2082443c567110d 0x26344d54a518a5a 0x73c102823a931b)) (q (w 0x229614288a494a7 0x180252ac0550c1d 0x269c1d64a5789d6 0x11c11d43ad822a) (w 0x16a451649a783e2 0x29661418550945b 0x8b252dc2e30ce5 0x125252ec0570aee)))))) (q (q (q (q (q (w 0xf7a52fc473020a 0xa343ee80df01a2 0x1ccc14689f294c3 0x7a417c49f38dfe) (w 0x76441d4a6386ba 0xd2448685fe9077 0x28b61508a2c921b 0x1c0c0f381d50cf1)) (q (w 0x7440f0867294cb 0x220a532ca6503b6 0x78c52148838bde 0x1b9c0f086809487) (w 0xfdc2fd855483c3 0x153a533c08d0ada 0x8e2534c3d307ae 0x279404b4a6b8406))) (q (q (w 0x8e24f2c58b0572 0x162c15c89e5040e 0x29b602b822a93cb 0x622537c0f30e5d) (w 0x3444ee4a718296 0x1bec3978a610c52 0x64008877881a3 0x277601b8a0a8ef3)) (q (w 0xc1a158c2b1012d 0x5f41d74a0b92fa 0x104083809694c3 0x1aae16e86aa94e7) (w 0x225a016c43d0059 0x17c452f48978bde 0x27a602089e894bf 0x18fa2b0c52d0ac1)))) (q (q (q (w 0x15e436b463f8af2 0x21262ef88488daf 0x1112418c35d1061 0x177c4114445807a) (w 0x1e2617387889047 0xafa484c5ef1211 0x15ac46a42bf802a 0x216e2f7885a8ad7)) (q (w 0x291a28fc3d70a3d 0xb9c14844438886 0x291e16f8a6291ab 0x29c23c4c5ef0f11) (w 0x298e1d583a90142 0x18020f0c80f03c1 0x271c3b3414f829e 0x14d24e3c7710ede))) (q (q (w 0x220a29ac59f0376 0x1d443b1459f864a 0x17bc105832094e3 0xf401d855294eb) (w 0x15b42b387a294ef 0x39406a86b494f3 0x168c14b821694f7 0x1ad2320c2570c82)) (q (w 0x295253ec0d301c2 0x1f8423c4a55809e 0x29fe2f185f50bee 0xf6207ac12701e9) (w 0x14f444b8a818066 0x2a0e294857910fa 0x14fa530c2ab14c1 0x29141854a858a56))))) (q (q (q (q (w 0x1212522c0f30bfe 0x1a0a543c4cb08ca 0xf62544c0e501aa 0x2a2e23c85dd01a6) (w 0x27c2546c0e50d01 0x26e44484a8f8bba 0x266e4cd88409373 0x19aa4dcc0f31371)) (q (w 0x153a30fc4f70c3e 0x1f82548c5910a46 0x17dc2f54a938bee 0x39406a801c952b) (w 0x2a660f8830a952f 0x2a6e30c865d08ad 0x1e2a54ec8ff102d 0x16a432d4a9f8bea))) (q (q (w 0x2a8e2d486569543 0x218a552c4df1541 0x14c20748638996 0xd7c1ae86e8954f) (w 0x1bac1b0871c9553 0x14c454743619552 0x2cc0324aab8bce 0x1961f5841d0832)) (q (w 0x177423c83e90f65 0x1784296891c8f67 0x16240f185410bb6 0x24644c2491d87d6) (w 0x1ad2556c4490cb2 0x1fea557c0130016 0xeac15184e102de 0x2792558c3f30b4a)))) (q (q (q (w 0x8040de49e5864a 0xb5c12283408403 0xb5e28f853a848b 0x147e3c686b70ff5) (w 0x1ade00a8255012d 0x1fea26bc4d70ffd 0x1ffe2d48a2d12a2 0x147a085c0930215)) (q (w 0x524495451f8f4e 0x24ae19e831a8f4f 0x228e16e81db1145 0x8e2030c0610835) (w 0x1f8429e441b83a6 0x2374158823892a3 0x77c1f585448563 0xba432848dd8b16))) (q (q (w 0x2ace06a8a648ca3 0xebc15482ad0fb1 0xa841d442ad830a 0x38c37442a186f2) (w 0x2ade07188fc956b 0x5fe23684b502fd 0xc623a1c1490e85 0x154a55cc2dd0646)) (q (w 0x276255dc3f70ada 0x9843e741a38346 0xd040a283a904f2 0x7640f583da84c3) (w 0x7641ee427990aa 0x13844d949d983d6 0x2acc4964abd94c2 0x2afe46485169567))))))))) (q (q (q (q (q (q (q (q (w 0x161c2e74ac188c2 0xafe10182be9587 0x75439185ab0efd 0xbc06a86a703b2) (w 0xa042ff4ac58e76 0x1b1a140c3890682 0x2b262718ac781c6 0x2b2e1c5814f0685)) (q (w 0xc141a081f1147d 0x2a442d64a3f85a2 0x2b360a489dc9523 0x2b3e365828d14f9) (w 0x2b463668ac90dc1 0x1802569c4ed0915 0x11f61be830708fa 0x2b5642a81d914f5))) (q (q (w 0x11b42f582e1151d 0x2ac43644ad78bda 0x38c53d86c70532 0x16ac16886cb0da2) (w 0x1a1c56a86e308fa 0x5fc36f86db0daa 0x5fe36686cf06fa 0x1e3c07488a50615)) (q (w 0x11b430085ff09ce 0x5fc36c8797094a 0x1b6c34386cf06fa 0x2b4424e85030d12) (w 0x17fc43183a882ff 0x151c36a847d8c02 0x93c4cb86ca914b 0x83c18c82f310c2)))) (q (q (q (w 0x1a1c53d80d5135e 0x4ec2f786db0daa 0x1b4416e859f0d92 0x22941b7837f06ee) (w 0x5fe3668ac702fe 0x2a4a36dc37708f9 0xd7c37848a58bea 0xc24143893a86bf)) (q (w 0x26be0fd81c70ad6 0x2942536c57114d9 0x12342004a518b0a 0x14c0c18112891b) (w 0x266e1c3899a9527 0x641ec83dd08f1 0x10e621c801b0022 0x1ebe1f683e90f5d))) (q (q (w 0x263e08b80c7131d 0x1a20bfc17f0dc9 0x22643fd406993b6 0x11cc07d84969133) (w 0x1604411888281f7 0x1660f2805888e7 0x7060e081c50fa5 0x2262411c52910e1)) (q (w 0x13bc29187c7050e 0x127c55d84e90aaa 0x127e2bb81fb07ee 0x1c02274c0e30e75) (w 0x2af41d544ef81c6 0x37437281790f8f 0x1ec43cc86c30b4a 0x21c63df874b09de))))) (q (q (q (q (w 0x1cd244cc0dd0dc9 0xa0c4ee4ab18b56 0xea4113822d0292 0x27762f385428293) (w 0x1eb246cc8d711b1 0x1cd23d6c5f70bea 0xdf42d5875f145e 0x233a517c79908fa)) (q (w 0x18dc1244ad189ae 0x79c0ea86828c6f 0x133c09e812c83cf 0xd0c0a283ab017a) (w 0x2f61b882d1060e 0x4b630088630bfd 0x1cd42d58a4d0f7d 0x221439a413d83ce))) (q (q (w 0xc341a6414583ce 0x291c12787ad037a 0x1dc439a835d0ac2 0x5e416e8905110a) (w 0x11d44ee41e78a5a 0x5140f38870861b 0x5e407286830e36 0x37437280e30e02)) (q (w 0xdbc1d641458f02 0x12c408780e9062e 0x1dc20f3c6e50f4a 0x24743df8905145e) (w 0xc940e8820303ce 0x1c043728179028a 0x39407180dd0d06 0x3543c082dd0d8a)))) (q (q (q (w 0x79e2718700828b 0x2e21d6c8c90935 0xecc2018413082e 0xc6c3fb867f0762) (w 0x16ac3df44138be2 0x17e410185a0882f 0x1fa443384d50e36 0xfac2f584030f4a)) (q (w 0x105c23685f10a5a 0x1a0c06e86e505ba 0xbdc07480e501aa 0x5141b1873506ae) (w 0x105c39a44cf9356 0x51419188e713aa 0x105e07280d50d06 0x17ac26a8ac109fd))) (q (q (w 0x19fc1da83b30372 0xc7424a836f0732 0x1a0c20b84cf0636 0xb7436280e501aa) (w 0x11b42f881450646 0xc7607181e68373 0x6e425984178f7a 0x133e07286828373)) (q (w 0x238209ec0d50279 0x1e9428786e500ae 0x11dc06e860309ce 0x26142b2858507c2) (w 0x1efc270883b1282 0xd942d485ab0e02 0x1e644d8892d0e6a 0x20ea26ac13d028a)))))) (q (q (q (q (q (w 0x1cd42d587bf0b0e 0x135438d81451362 0x4f418e87bd1512 0x4f42548898827b) (w 0x1c4a09ec1b90f72 0x5161e683c70732 0x6e6132828904b1 0xf3212cc2df10fd)) (q (w 0x133a132c19f0c06 0xc7655880d511ce 0xc743df89d51511 0x133e2d48aac863b) (w 0x79e18e836503cd 0xd0414082470ca5 0x1e6430084f30bfe 0xd8c39a838705a2))) (q (q (w 0x1d7c18e83570ee2 0x4a433044d5827a 0xd0c30085ff048e 0xe1c1a08acb0502) (w 0xd9438081e709aa 0x1d7c16883630e6a 0xc741ab8771027a 0x91e43487ac83cf)) (q (w 0xc76077816d021d 0x111432581f7136d 0x119c211444587f6 0x12c22284890baa) (w 0x24d418e88670222 0x5dc50f442381e6 0x1e9c0a587c4888b 0x2b4226ac0ef021e)))) (q (q (q (w 0x91c330c34f01aa 0xe1c3b882df06ae 0x180c09e875f06de 0x1ee425887a501c6) (w 0x79c19886e50952 0x38c30186608d07 0x12c43d2824705be 0xcc437284a90f72)) (q (w 0xedc55f466183ce 0x194a3dec45b0c06 0xd042ff84e10b32 0x1efe168834903ee) (w 0x1e6433088638ee2 0x38c380832f0e36 0x12c43d286830f7a 0x1d7c24e83310dca))) (q (q (w 0x218a330c1e7027a 0x1c04341866106ae 0x4f43af879901c6 0x19860f3832f0e36) (w 0x116c25c83c10a2d 0x180c2b287e51386 0x1e643df84ee8d07 0x4f43af832f0e36)) (q (w 0x1dc41c3877103ce 0x19a23b8c13d0ebe 0x180c1e4851709fa 0x172a3dec4b908b6) (w 0x116c123834d0526 0x21cc3d2424785be 0x5ac1e08665048e 0x1c6c19886e50d8a))))) (q (q (q (q (w 0x1dc41ab8603065e 0x91e1b781e70cc2 0x13f41a787f50925 0x1ef433487ad0806) (w 0x12cc12383c91316 0xcc409e86c506de 0xd5c16f860303ce 0x4bc38042478ee2)) (q (w 0x3a4449816902ee 0x8ac0fb8867022a 0x1e94333862d00ae 0x1ef439a829d0cd2) (w 0x1e64362883f0792 0x1c6c19886e50f62 0x139c34183570c06 0x91c2ff85af0c02))) (q (q (w 0x1dc409e875f0cc2 0x124a332c1e7065e 0x15c08980e90966 0x5ac46784030f4a) (w 0x1c6c19886e50cca 0x18042738603065e 0x19960f38661048e 0x19941db87d70725)) (q (w 0x1dc4123860109ce 0x91e30181e70d8a 0x199622d84bf1475 0x1ee407184230e01) (w 0x1e643618661048e 0x1c6c19886e50f62 0x4f43af81e7065e 0x91e275865283cf)))) (q (q (q (w 0x20f20f3c1e7082d 0xdf41d544178b0a 0x1b94341c1790cc3 0x1e0409e875f01ba) (w 0x106a09ec4ef03ce 0x16c4fa41e78406 0xf3416783928837 0xb0c1c944ef878e)) (q (w 0x1cb2361c3cd078e 0x47409046c58986 0x26c207411d8322 0x1c0624188668dcb) (w 0x1a6209ec13d0e95 0x1a6238dc69d0646 0x74271868101c6 0x1cb600a800b0026))) (q (q (w 0x1d5c34483270d31 0x7a42d286c08e6b 0xeac14e82751366 0x1acc01a8953075e) (w 0x5e444286730d52 0x1ec00980150016 0x206409c842b0992 0x5e4442867306ba)) (q (w 0x5400580130d02 0x1a44071808f010e 0x4c3538699064a 0x1d5c2ec80150016) (w 0x180c28a41398e6a 0xfdc02b840f08a6 0x180c499474b833e 0x1cd4254874b0d5e))))))) (q (q (q (q (q (q (w 0xca4348856f0d72 0x67c2f7813d0eae 0x4e42f887850a02 0x244350872d0d3a) (w 0xc8c073808f010e 0x1d5c39a810d0272 0x244350800b0026 0x4e634e808f010e)) (q (w 0xfc02084c110dd 0x13cc2d886568e6b 0x1aa435986010bfe 0x1d2e09d85030d72) (w 0x1d7e00a8879155d 0x4c3a586810e6a 0x1cd609e80150016 0x1a9c39a882d0039))) (q (q (w 0x4e41b783910622 0x4c2f785f10d72 0x24435080150016 0x4e634e808f010e) (w 0x1aa4359813b0cad 0x16c430084f3105a 0xb94190836f0bfe 0x1a0423e80410086)) (q (w 0x1ae41b786a90ebe 0xb9419083910d4e 0x10c00a80130016 0x261c34c47358082) (w 0x10402187350e97 0x1cd423683ac8e6b 0xb9409c832106de 0x11402180410d42)))) (q (q (q (w 0x1a74048808f010e 0x1a74020874a8273 0x21e434043ad8086 0xc841b7873581c6) (w 0xeb455786990d56 0x5400580410026 0x27ea1d6c69d0086 0x1a7400586ab0646)) (q (w 0xeb61d686a50d32 0x1a744d885ab0d29 0x1d2e06e86988d57 0x126444d84bf0f99) (w 0x201435e83e10c06 0x10c18b836f09c6 0x1a742f7813d0082 0x1aac0f782c5037e))) (q (q (w 0xeb434c821b0d82 0x4c00a86810e36 0x16cc46041ef8016 0x16a430085ff126a) (w 0x4c3a58aaf0fd6 0x1aa401a80150016 0xc5c1b785f10d72 0x4f402080430e36)) (q (w 0x1a5434e83ad0bde 0x1a641d685df1116 0x5434081ef0e36 0x1b020f7c00b0026) (w 0x202c34a8a2b0b56 0xfc34c81ef0d22 0x2a8c34a41ef8086 0x1acc13282c50933))))) (q (q (q (q (w 0x1af4279813b0d52 0x18042f886b9105a 0x1c6c18b836f03de 0x1a741d680410086) (w 0x9941b3849884cb 0xdbc300882d09e6 0x7bc09d871b062e 0x10c35486b30082)) (q (w 0x1a741d685f10d72 0x996071868083df 0x1a641938735155d 0x4c00586a706ee) (w 0x7bc1cf8757002a 0x24409c833f011e 0xd5c1a741398d3a 0x1a6407184d703df))) (q (q (w 0xdbc1be86a10d4a 0x176427386010ffa 0x1fac3fb84930bbe 0x2c02080130e96) (w 0x23c0438045002a 0xd9e24e81390122 0xc221d6c4e30d01 0x15c46844998a9a)) (q (w 0x7427182648d2b 0x89c04e822884cb 0x139c4bb81388d3b 0x12cc02280410926) (w 0xd5c39f46ab8e5a 0x1a943fe86a11176 0x124c27384d70d56 0x38c23684b30eca)))) (q (q (q (w 0x4e402280410026 0x21c048808f0e5a 0x2abc30586908083 0x4e400a8331065e) (w 0x182e079884089af 0x37455780410d72 0x1a42355c139002a 0x199451586af10ce)) (q (w 0x11402185ab0d82 0x1cb406e8aaf01e6 0x10435c8139002a 0x24ec1438550808b) (w 0x7ec2b781c70ba6 0x108c08884d509ae 0x1aa43598035148e 0x37455780f306ce))) (q (q (w 0x10435c8139002a 0xfc021880b0d22 0x44426a89ae89af 0x1aa435980350846) (w 0x1b0409c80f306ce 0x19cc405869109ae 0x10c0058013008a 0x5401f80dd155e)) (q (w 0x1aac35080410d72 0x1a0404780870122 0x1a940058013002a 0x5e4087403581c6) (w 0x5400980e30d02 0x10435c80f30016 0x2e1b380350272 0x1a6400580dd0d11)))))) (q (q (q (q (q (w 0xf1c15e83388017 0x151c2f940138792 0xd62bc813c802b 0x100a01fc7cb0279) (w 0x151c2de40418a8e 0x1162a384048087 0x4f2043c5290279 0x156409e408f8a5e)) (q (w 0x4e62af813c8123 0x4f21b3c55b0279 0x158c09e44038aba 0x8662a38218880b) (w 0x85a10ac5470429 0x151c14742178a8e 0x108e2bf813c851f 0x4f226ac57b0279))) (q (q (w 0x151c2c644d78bde 0x14be2c1813c8a53 0x4f22acc57d0279 0x17b409e455b8b02) (w 0x82e105813c8abb 0x4f2298c5310279 0x16ec09e455f8b6e 0xffe1ff813c8ac7)) (q (w 0x4f2107c20f0279 0x84409e4205840a 0x15e6412813c8423 0x4f22bdc8650279) (w 0x215409e457d908e 0x16062a387e48aff 0x4f2104c2090279 0x258c09e458392c2)))) (q (q (q (w 0x16de43e813c8b1b 0x4f22ddc9c90279 0x19b409e45bd91a6 0x17be4ef813c8bdb) (w 0x4f214cc2990279 0x139409e425384a6 0x17ce31f813c89cb 0xa2a0eec1dd0279)) (q (w 0x225c09e428b8a8e 0x199642d813c8c7f 0x4f2336c82b0279 0x1b5c09e4689913e) (w 0xdee1bd813c8d23 0x4f234cc8490279 0x242409e46a18f12 0x1aa64ce813c8d4b))) (q (q (w 0x4f2355ca530279 0x220c09e46af9426 0x167e2cf813c8d67 0x4f235cca030279) (w 0x151c32046bd9506 0x1b0653a813c8c83 0x4f236bca450279 0x243409e471b9556)) (q (w 0x9e613c813c8e5b 0x4f2239c4730279 0x208c09e473595ae 0x14d62a38534827b) (w 0x2a3a209c5470825 0x151e00583dd0966 0x156c26b820b0271 0x162c22f80608e97))))) (q (q (q (q (w 0x19bc02b87ce80c3 0x3c404e84bf0ffe 0x4541d5801d04fa 0x138c3f984e1021e) (w 0x2a3c071868102f2 0xf743318643079e 0x9921e7c00b0d1a 0x1a341e786850a8e)) (q (w 0xf7424e8a8e84cb 0x996132800b0d1a 0x4421e7c4b50921 0x117e49a805711b2) (w 0x25a2a3c3f91241 0x2c1c940978016 0x190e00586688727 0x19fa15ac00b0569))) (q (q (w 0x2c3c746638016 0x10a600584288cd3 0x10d21eec00b07b9 0x2c40e44358016) (w 0x10ce00584328cff 0xf621efc00b07bd 0x2c15943d98016 0x1c3e005870e8567)) (q (w 0xae2358c00b0d61 0x2c4c042b98016 0x1b7600586dc8eaf 0xc7a3afc00b13e1) (w 0x2c315431f8016 0x1c4e00587128c57 0x1a2200fc00b003d 0x2c0c846898016)))) (q (q (q (w 0x1a9600586a48323 0x1af23b2c00b151d 0x2c38d46bd8016 0x1dc600589e48e37) (w 0xac23c0c00b1515 0x2c54042b18016 0x1e26005899a8f0b 0x1cd23c7c00b0f5d)) (q (w 0x2c4ec47358016 0x104e00584128f33 0x1b0a277c00b09dd 0x2c08e46c38016) (w 0x2e0058144823b 0x516236855d0bd5 0x5823d2c4d70641 0x58600b824f051a))) (q (q (w 0x802164c2c9114d 0x442100c2eb04aa 0x22c418c47ad81da 0x1aca3d7c20f0b06) (w 0x3f418b47b1865a 0xcd41dd87130f73 0xf3416786628777 0x198c1e547bd878e)) (q (w 0x11cc02f86628f7f 0x1f361c9834e8f97 0x4240b281590791 0x5960b783aa8213) (w 0x64409247d786ea 0x199423881dc8fcb 0x172a0eec4d70416 0x12d42bc46658596)))))))) (q (q (q (q (q (q (q (w 0x1ffe2ad84028fd7 0x9e240cc8fd1109 0xb8c00e427981aa 0x239c54b401d85c2) (w 0xb441c1885e903b 0x209607e80689047 0x20321efc52d07bd 0x2a5c3a3480d865e)) (q (w 0x8142ad89ca9057 0x1614410483d83a2 0x20ae41d882a907f 0x16ac3dd87470b0e) (w 0x98c53648478e62 0x1cc43d080570452 0x7ec51e86e10ade 0x21242c2882a9093))) (q (q (w 0x1c5c39885ab0f76 0x2a5a415c747108e 0x1cc42d587bb03b2 0x104c3da48498e8e) (w 0x44420680e907ee 0x1e843c9807f00ae 0x11dc41f83e107de 0x24b4007852d1282)) (q (w 0xb741918849152e 0x4ec2b7882b0eb6 0x1c5c39885ab0f76 0x1d1c51e86e1108e) (w 0x2a6c3a1812c8827 0x2974208827b054e 0xf842bb80570452 0x19b40df87a10f26)))) (q (q (q (w 0x21c01a85b7082e 0x1eec42387170826 0x1eac3c886bb0b56 0x4b651e86e10e62) (w 0x4b413dc0e30df9 0x14430e412d8e8e 0x11f2209c9430456 0x38c3a3482b86fa)) (q (w 0x21560f1813c9093 0x212442388190e2d 0x1df451e86e10e62 0x24143b6412d825a) (w 0x4b437e83251326 0x1cc4330875a8e63 0x1986424874711fa 0x279a398c25d04dd))) (q (q (w 0x28f437048198b16 0xa4c2e346618cc2 0xa4e0ef858704da 0x211e2ae83ff1359) (w 0x212612f83631565 0xd8c197880f152d 0x1d1c330877d025a 0xfe3e5803e8cc3)) (q (w 0x644103811b0241 0x1f2e1fa81388237 0x138453087d70ced 0x19de33087170b4a) (w 0x4b419183631039 0x5e42d287c68faf 0x38c06e86fd0dc2 0x1c5c3d587910d76))))) (q (q (q (q (w 0x1df43a386fd8cc2 0xfac4b887468f8f 0x19a240ec12d0b0a 0x1e4a42dc46d0fe2) (w 0x1df23c9c04113a6 0x1d1c09689b10dfa 0x218e0ea8a9690bf 0x1eec096885f0e8e)) (q (w 0x25f440d485f903a 0x206e0e481c30012 0x2014114804b07c9 0xfe432586471036) (w 0x1d6c323c1fb11ee 0x1e4435d86e110be 0x1eec203847b0ade 0x28f43308717103a))) (q (q (w 0x20c41a4876c8d77 0x29b414e881b952e 0x1d6c0fd87a10dc2 0x37409686610e2e) (w 0x45240ec7470d76 0x274c37080570f26 0x1e8433087170082 0x1df23c9c81d0d76)) (q (w 0x1b843c987d7156e 0x1aec020881d13a6 0x148c2d646bb8e8e 0x16cc2a8479389c2) (w 0x198438b856f03f2 0x1d6c0fd881a8f43 0x198438b82c51362 0x1df240dc747025a)))) (q (q (q (w 0x2a5c37e8831058a 0x1d6a37ec747025a 0x19dc3be89b1146e 0x1c5c09686fd0eda) (w 0x1e8443187470cc2 0x19de3a3812d0a3a 0x2a5c08781ab12fd 0x1df44a988fd1312)) (q (w 0x206c3d086e10f86 0x19dc4928793147a 0x4b412f87ab0f22 0x1aec3da86610e2e) (w 0x1d1c13d813b0e8e 0x9ec2f6874684f7 0xe1c3964661825a 0x1aee1c38a3e8cef))) (q (q (w 0x1b6c3be87d70eb6 0x14c4072801d0f22 0x4b454b81d504f6 0x1f1c3dd401d8e8e) (w 0x20c454b427b8cc2 0x4b413d82c50e8e 0x28b200ec01d0eda 0x27aa096c4df11f2)) (q (w 0x1294213427b8f4e 0x15dc25889488cc3 0x15741ff81388dc3 0x12fe25f801c8dfb) (w 0x720cfc19f0039 0x180c00e44c18982 0x6760ce801c8c07 0x720ccc1990039)))))) (q (q (q (q (q (w 0x13ec00e445988b2 0x13f627e801c89f7 0x7222dc45b0039 0x143400e445d88ba) (w 0x1186230801c8a1b 0x72262c4c50039 0x12ec00e44b98972 0x12ce259801c8977)) (q (w 0x720d2c1a50039 0x65400e44f989f2 0x64e0c9801c832b 0x720c7c18f0039) (w 0x146400e41a7834e 0x143e287801c8a33 0x72289c5130039 0x144400e45158a2a))) (q (q (w 0x7628b801c8a23 0x118a27fc50309fd 0x140c30244638a06 0x145e2c388bc8a07) (w 0xb22005c3290015 0x12b454941a18342 0xfe19a803e8593 0x254208dc3350235)) (q (w 0x15c434a44ad8856 0x13140d285188ae3 0x190c2b185cc8c0b 0x5740d38695812e) (w 0x173a0aec50f0a32 0xffc1e7471788b6 0x7ac06e87748e5b 0x15fc20e841903c6)))) (q (q (q (w 0x135425f827907d6 0x135622d850e883b 0xffc2de878f0831 0x16f622d84bf09f2) (w 0x167c10583b10471 0xb742ac81e310fe 0x11740d3801c8e8f 0x18a62c3862888bb)) (q (w 0x136626c84db0bd5 0x154a228c4d308a1 0x1fe2180c5d30602 0x4ec07344d38036) (w 0x1db60d386628eb7 0x1abc105887b0801 0x3400b81ec8eeb 0x7b622c8518802f))) (q (q (w 0x224a10ac1b30429 0x112446d477d8892 0x1e4e22488ee8f23 0x195230ec4490c39) (w 0x112430c46558892 0x21622480848c33 0x185230dc4490c35 0x112432d46158892)) (q (w 0x196622486588cb7 0x1822308c4490c21 0x112421246098892 0x195e2248656884b) (w 0x1fea2d6c4490b59 0x112449747a18892 0x62e224818a8f4f 0x5323d5c4491305))))) (q (q (q (q (w 0x1124307414d8892 0x1ed622489ee8c1f 0x24ea3ddc449142d 0x11240c447c38892) (w 0xe8622483a08313 0x28423e3c449132d 0x11243e747d78892 0x1fe62248a2c8f9f)) (q (w 0x29523fdc44914c5 0x11244d9481b8892 0xb5e22482d6903b 0x2a8a42fc4491535) (w 0x11243e948638892 0x21962248aa08fa7 0x702156c4490559 0x112455e41c18892))) (q (q (w 0x986224826090d3 0x2a42437c4491599 0x112424f48718892 0x2f622480bc893f) (w 0x52222fc44908bd 0x112455241498892 0x208e224882290f7 0x4b2209c4490825)) (q (w 0x26c0c5412d8892 0x112638d87348137 0x132c0a582ab0f41 0x52e30083a90756) (w 0xf9438dc6490ca9 0x1574236872c8e6b 0x69c16783c88e5b 0xb7426b85ea859f)))) (q (q (q (w 0xf3c21185bc90fb 0xf3e236855d07fe 0x20da2dec46f0f81 0x65434a4837950a) (w 0x209234ac603034e 0x3443b548258112 0x6d43c240d18e8a 0x17d42d18253002e)) (q (w 0x21c2af8a85109a 0x94e2d28868802f 0xe4a2d1c5910b59 0xd6436183c5034e) (w 0x1c5e2c587168d87 0x11041d580a104c1 0x220e1fb894e84c3 0x71414f82a70ef9))) (q (q (w 0x15c2b88a6d11ae 0x116c20f41c583f6 0x6540d380968ae3 0x225e15a85ca9127) (w 0x7ec2b780f30c41 0x227e12988789133 0x17fc23085af112d 0x22c61b783950726)) (q (w 0x82c2ad82c10471 0x2a45ec1db064a 0x121a467c663034e 0x203c0dc48d18f56) (w 0x55c2fa834b10b2 0xf141e3871302b6 0x2320abc32f05be 0x720adc4a509da))))))) (q (q (q (q (q (q (w 0x1e820dcc19509fa 0xe4c1a648d391e2 0x1184464851491af 0x25a46dc4e311b3) (w 0x114c287419d833a 0x15b44d048ef89ce 0x162c22d842091fb 0x242651487ce8843)) (q (w 0x17c433188b30db9 0xdbc44a88169167 0x24360bc832510f2 0x164e2c9859111f9) (w 0x77434c89fd0571 0x20820eec4d70416 0x158c10445898b12 0x247604383668413))) (q (q (w 0x22476c1c911d9 0x282c18280eb03e6 0x19342a3492192fa 0x3cc077861d0efa) (w 0x200e30188028a8f 0x232a492c0d51519 0x4420a9c1530c22 0x233a04dc10f0136)) (q (w 0x180c1e248cb8c06 0x232e19482cb1196 0x2492155c2ab12f1 0x39421448cf91ce) (w 0x13b4512442981aa 0x180c0d283ca925f 0x24ee1ab86ea9267 0x27e276892f013d)))) (q (q (q (w 0x19f44ba85910b69 0x15dc181809f010a 0x128434586f3093e 0x1bfa04fc38d071e) (w 0xabc01a822d0392 0xd42d386fe9293 0x18ec33e85b51292 0x1a2c30c80850c1e)) (q (w 0x1f4a2d3c6f31036 0x104411680250b22 0x100c2d38455125e 0x7c40f9881b0b5e) (w 0x119c232830912ea 0xe3404f84870baa 0x15dc276837d071e 0x128434586f3093e))) (q (q (w 0x20b423d84070802 0x1d043628748804b 0x25d204fc6cd0e0a 0x65c2eb44678a96) (w 0x17442338484832f 0x65c184448589da 0x175417f8486832f 0x121e043853e85ff)) (q (w 0x7c418189a30805 0x1b4c19786c8893f 0xbfc0cb454b8666 0x12840fd856f090a) (w 0x25d22d3c82d09da 0x3cc17f848b0932 0x11ec02285a7013e 0x17cc41684ed0942))))) (q (q (q (q (w 0x1b3204fc537080e 0xc24079849981b2 0xbfc2d88423093e 0x1534245449f8b5e) (w 0x12142b381970606 0x1284276882d05fe 0xe3424f8652832f 0x137c37581970e7a)) (q (w 0x13b4250897509c6 0x27e04f8749105a 0x1e820cbc2b70321 0xe341c782b78b22) (w 0x1262242c6970e7a 0x137c37584850306 0x12164ba882d09c6 0x12142858455056d))) (q (q (w 0xe3c1c684df09da 0x1d042508975105a 0x27e39e8697013e 0xd7a15bc97b0ec1) (w 0xf0a15bc2b706ae 0x38c378435f8596 0x1b9a242c82d06fa 0xcbc0718499804a)) (q (w 0x78442c449f890a 0x1bbc012849901aa 0xadc242849f01c6 0x138c416838706fa) (w 0x192c2c88658804b 0x786184854d07f6 0x165c1fd864d0ca9 0x78424085d708ce)))) (q (q (q (w 0xf5404f802509be 0x17f441682ff08f6 0x1bc2012c4ed0942 0x9456941e189d2) (w 0x128406e8ac701e6 0x1b1a012c4e3013e 0xd7a04fc6d1159e 0x84c50a435f866a)) (q (w 0x84e04384030122 0xf56262845b1475 0x16cc48980a10311 0x11f442783ab0bfe) (w 0x62634586f306fa 0x1bc437782b709dd 0x1ff4279814c87f7 0xfec1c382d11082))) (q (q (w 0x1bc419881a50c06 0x43437980250312 0x5ac08741898dd6 0x22c416283c907f7) (w 0xadc37886ef0c06 0x12a401280f31082 0x1ba2233c1890d8e 0x44a240c4670b56)) (q (w 0x15c14f82a70316 0xe34185418b94ba 0x4444de87c3043a 0x121634a8514843b) (w 0x114032c58500c9 0x62a24cc41d097e 0x44c489818b843a 0x1b9c24c86f700ae)))))) (q (q (q (q (q (w 0x1ba424086ff10fe 0x11ec37882b708ce 0x12a434586f3004a 0x3cc42086ef05be) (w 0x11f210ec1890d8e 0x26e42ff830b0a9a 0x12a4379821d06fa 0x1bac0c486c701e6)) (q (w 0x8760f883488313 0x12fc233c45b0a31 0x126627385128903 0x16bc2a4855d1239) (w 0xf7224fc1f10aca 0x17c3df43dd88e2 0x13a619682370236 0x1a1201fc6a5007d))) (q (q (w 0xcb4499815b103e 0x198c031866f007e 0xba4173805b00be 0x1524118831e8a93) (w 0xc43ab431f8bbe 0x36406d83ac8063 0xcb449982e705d2 0xc7c16582370626)) (q (w 0x48c12042e9865a 0x48e1df832d0b0e 0xc4e342815b0cdd 0x130406d831f819e) (w 0xed440b8369007e 0x1ca21d6c2e9065a 0x56c3d185498b56 0xc4c03780711472)))) (q (q (q (w 0x24cc04b85c3114e 0x8dc12082070406 0xeb407c80fd023e 0xefc01f811d0246) (w 0xba419683b506d2 0xb2c40c406f8986 0x274c18f4071865a 0x229c015811f8082)) (q (w 0x8dc12082030b86 0xb2c1af866300be 0x1bc01f811d065a 0x36c08f406f80e2) (w 0x1bc26040718406 0x198c08c831680df 0xcb41dd823700be 0xac2e18752823b))) (q (q (w 0x1c4c04b86850482 0x3e407e81010232 0x81c0c88203065a 0x33c3424123823a) (w 0x4944ed805f1166 0x80c174832d0246 0x1bc08e82070322 0xfc0ad86028247)) (q (w 0x19ba174c32d0246 0x276c03182e9019e 0x644101832d024a 0x1be037811d040e) (w 0x1141ec80610cdd 0x80c01f80db08f6 0x3f404b80f90246 0x18608e820700de))))) (q (q (q (q (w 0x1841fb84a502bd 0x46438982410aca 0x48c03780e901fa 0xfc08e81f1065a) (w 0xfdc2b6815e80c3 0x65c08d406f894a 0xc5442e80968237 0xcb4038411d81fa)) (q (w 0xec43dc4071807e 0x2c19684e90e26 0x472005c0610236 0x476005820700c2) (w 0x492038c0710015 0xcb403880630986 0x1efa038c11d0236 0x184196805f0462))) (q (q (w 0x1d22005c00b0236 0x1c426040618b0e 0x474196800b024a 0x198c18b400b8236) (w 0x2c196822f00be 0x46e09087e480e3 0x33c33781cf0a91 0x47600587a3005e)) (q (w 0x472091c00b03a6 0x33c091866f03ca 0x16ac397411d8016 0xbc00541238f6e) (w 0xfc196815a832f 0x198c230851883cb 0xcb4499822f8c06 0x13040d2800b046a)))) (q (q (q (w 0x74c09141e583ca 0x2c0f28685039e 0xfc02089d3023a 0x46a08ec197019e) (w 0x162c08e411b865a 0x19fc3898832823b 0xcb4261884b139e 0x11406788130322)) (q (w 0x1ba091c03f103e 0x8fc337868503e2 0x273c07487131066 0x204c0c8832d0236) (w 0x48c067803f103e 0xfc196811e80df 0xfe091806f0982 0x20cc38983990f71))) (q (q (w 0x1be005832d0366 0x1bc005802f007d 0x464038400b823a 0x2a1412d400b8016) (w 0xb0407e8317073a 0x19d40f382890572 0xcb4173820303a6 0x80c0e8823c805f)) (q (w 0x1be06e8744807f 0x1c621680750e61 0x1ba03ac4610171 0x46e51980b9903e) (w 0x494261815b0e81 0xe7404b805f0346 0x2e419686a90236 0x476067868c8237)))))))))) (q (q (q (q (q (w 0x28ca08dc0db0236 0x46e05c811b0736 0x1baa08fc5d30685 0x36c08e4123941a) (w 0x46c19688170323 0x1a3410184c68237 0xcb4261884b083e 0xb3411f419780be)) (q (w 0x65c3a0888f03e2 0x3e423d832d008a 0x17c3a480b90236 0xcb415c823e832f) (w 0x56c31f41a3840e 0x16c20087410d1a 0x11ec19681a300c6 0x56c413405b8172))) (q (q (w 0xb941cd81a38f62 0xcb402d89010e72 0x2e408d80fd01f2 0xb941b781a280b7) (w 0xcb448087390c02 0x1a220d1c0b909da 0x25c02f81a3032e 0x46c07e832d00b6)) (q (w 0xbc20d868c80b7 0x161c02fc32d0572 0x46c07c80fd00b6 0x18c262857080b7) (w 0x184017811c81f3 0x13044ed402f8a6e 0x18402f80fd0326 0x3429b805b065a)))) (q (q (q (w 0x16ac38e400d805e 0x18d432d402f857e 0x16cc2d881fd00bf 0x23427988f50a9e) (w 0x14742b483f7094a 0x18c08c87410d52 0x2e419682fb0436 0x6ac00687490e7a)) (q (w 0x46606d80cf0d1a 0xcb40928193005d 0x16c260800d0e92 0x46406d80cf0d1a) (w 0x16c07e802e80b7 0xcb406d80cf0d1a 0x3600687490232 0xc5c18d821509ad))) (q (q (w 0x16e2008404805f 0x137207cc58b01f1 0x1c4c44e411989b2 0x46e19483990cc6) (w 0x17aa08ec4b30891 0x720c9c5330b42 0x5c439f419789ce 0x68e2ee879c82e3)) (q (w 0x4140f2c4b30fed 0x180c44983ca842b 0x304079846a8463 0x13e02787d28183) (w 0x8d606a80e50ce5 0x8f612982a30295 0x28ea120c0dd0e39 0x116c25f841d008a))))) (q (q (q (q (w 0xa2444f87328513 0x1c0c392869308f6 0x1a4c44f42bf89c6 0x1cbc22787330e4a) (w 0x38c38e42bf857e 0x1ba415f8702859b 0x904365871d059a 0x203c11a42bf8e46)) (q (w 0x38c1b54235864a 0xba638e82bf046a 0x1cbc2f889fd0ee1 0x994101890d0952) (w 0xd8407280d505ee 0xafc192823505d2 0x904365871d05ba 0x14b42c442bf8e46))) (q (q (w 0xc4e0ec896c85d3 0x1c7218fc8791569 0x5e4439432d956a 0xda6196835f8962) (w 0x1c8a1cec3a710e5 0x1ca412086cb06d2 0x25143e74369857e 0xe041bf8179075e)) (q (w 0x8d4349831f1552 0x195a11ac4b10e06 0x17fc3ec84cb0b22 0x1c841bb89050c02) (w 0x9043658369046a 0x1c9438e82bf0e52 0x12cc4d542358e46 0xc7e17387a8857f)))) (q (q (q (w 0x95c0da87e10a85 0xda6301871684af 0x46a1d6c4b110e5 0x145208dc20b0a5e) (w 0xecc1da84e308c2 0xeee1b7860109ce 0x138c44986030d61 0x1ba433183bb072e)) (q (w 0xe5e38e823501c6 0x24c09088b311fd 0x2c19182310116 0x1ba427182dd072e) (w 0x202411a871d01c6 0x2742049c235074a 0x24fc40281f90c32 0x2ae426b844514ba))) (q (w 0x1ccc2ba822703e2 0x40c36583130952 0x6fc01780e901fa 0x1c0c07186e90d26) (w 0x50c15d829d0126 0xc8c32188c70e5e 0xe5c38e82dd046a 0x1fb))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019703812),(5,106115154387097),(6,824257699197952065),(8,128657491853445),(9,5192774760820905012537307820195992),(10,135804048818279),(11,71032952223036796331950182),(12,128657491853459),(13,128657491853475),(14,9445732883617782431840),(15,846771849111257228),(18,6510272567),(19,8560081978854747717765),(20,70125077104573321095487640),(22,125357748953229),(23,470472832268456844783858786454),(24,13221945523),(26,15638241382),(31,70124486763725866201800840),(32,13423403111),(33,131407344418919),(34,14362927207),(39,2150158269259479796238880205774854),(44,70126147015730145602445445),(45,74357719574409956944035942),(47,162185079373890),(48,128105185615972),(50,8449581673792694190232),(51,900803498022609028),(52,534850550051423522048869318800),(53,900812294652502148),(55,14362550358),(56,61964311236773818538426513),(58,6493974569610130817120),(66,1823983139865886726),(67,15369789542),(70,55617339674526364304334921),(71,15772442726),(72,9076870068534930620518),(73,100616858050604),(74,9113493306615820222627),(75,11678236816),(77,1947329218741984937039550105174022),(79,684579032150540312),(87,13423091849),(91,140753462165649),(92,100616656592982),(94,36288246276151),(96,14647120164125271072791),(101,117658147291287),(104,70126147110251854257553436),(122,688312495490894232518423412759),(123,10256777044239291965458),(124,905332388095271008),(125,9076770979995400216723),(126,824256050131935276),(132,633883637721706630220229042322),(133,963866537726501010),(140,75566940541934164793508018),(141,7416460417374965014630),(142,1126018116490149984),(143,54429986807834),(144,869295345141883030),(145,12080922652),(150,3578965623612476071942),(155,986391685037916307),(156,9076843043636752203878),(158,125905424121958),(162,1126024166086426726),(164,2109608302914132157939473117839384),(165,32038969482773466517413894),(166,27203266190802501937365015),(167,4161003547),(169,32040076422541273758973975),(171,77378373754336014912364713),(173,6789226034488282898505),(174,77379812717478350087307360),(175,31435871735624143372337174),(176,75565907353110007013286051),(178,35738288906269),(184,5010225646143304472153520015196312),(191,684603224426553368),(196,85767745888284),(197,8769991156147571426729995095115074189034535436294),(199,88521357631584),(200,12080922777),(201,74357608821868127157780643),(202,106113677910112),(203,9445705857618749947999),(204,88521223381088),(206,783714856452989024),(207,106113677893728),(208,7674714822310257369228),(209,7969939294730790830231),(210,106113677860960),(211,106113677795424),(220,77379222417164391754752096),(224,262470491594614849690409254918),(226,2109625636493197938334576721207319),(227,463904850170945558),(230,247607956756579826726766428164),(238,9224403462336795713638),(240,12885426204),(242,1108003719121911904),(243,70126146975197199670255779),(246,1153040265621274720),(247,75564985024913520991813786),(254,10846928735012546469922),(255,10847144907794660253730),(256,8338770590665645785251),(258,92919941062758),(260,7010555477762724143206),(261,100616656707686),(263,100616522457190),(264,100617059360870),(265,589329584846879257896546533478),(266,9076766467048917327968),(267,819750800968704103),(268,819750800901554279),(270,11207663671),(279,7969862739586251489376),(280,7121298997547969658976),(282,105565398597676),(286,32040260759363874745196550),(288,11543978028),(290,34088820252707),(291,33551602663470080704659502),(296,8670816488142069334179),(297,30527812208255729469202438),(299,8449626719134078558371),(300,8449478083853700997289),(302,128655344099495),(304,19647332230745482013769734),(306,729663412841750553),(316,1031434828942581862),(317,53332219781145),(320,3959832623),(324,1031441975902380128),(325,819752450236145767),(326,102815948365981),(327,100067035111527),(328,40878345170381785294732060724898857123),(329,77379701910895524870201513),(330,70124745022643749386526856),(332,842268249416818790),(336,35737819275309),(337,4362461225),(341,31435871632023757810442248),(342,240180317295711867015256023046),(344,70124486718683272657010846),(345,106114751766686),(346,11879686302),(347,851279839670779932),(348,11879653534),(351,14430011488),(356,436889297707253777),(358,11544010796),(359,9445602264933595226208),(363,257522056869024564400476962820),(365,14499402080404331839506),(372,1031434826929176739),(383,3468384250457588424755),(384,3837386676579804274711),(390,15369658532),(393,8449424031860602847276),(395,855785096552431766),(398,396347005858979865),(399,9224480048271284691107),(406,11543085084),(409,833265447134036008),(420,3959873574),(421,855787295844155546),(424,463918594536169513),(431,328798509677649945),(432,103916398542876),(435,9076870068534930358374),(436,905329639786094688),(445,1153052358101770342),(449,32439284391977),(450,32439284260889),(457,106115691405456),(459,105015642783788),(462,26599061548925217122099225),(464,15089873537195483340806),(470,40134926139417),(487,118210989703264),(490,1031434828875243616),(492,108312768168068),(493,109412279795844),(494,14161297540),(495,125909316288644),(498,178125716103172),(499,178127595151364),(505,292768063391244305),(508,179226167279687),(509,88516591820822),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,1071984267951915110),(517,98531291680770756681695240),(521,1159728594007875671700569129997916985918373894),(523,15369781449),(525,70126146975193350909665413),(526,1031434827733975136),(528,7969898771131109802080),(529,15638012006),(530,222658218901570),(531,3800452665933491224649),(532,13758800034),(535,855785096552431639),(536,218258830065735),(537,120407396073604),(538,129203489095812),(540,128657491951820),(544,35738087776304),(545,237708969987889299084955287558),(546,3246811620502199779345),(547,262473817284542107418527580164),(549,102266661511200),(550,3837386664484639416328),(551,15369691337),(552,1108009768114151602),(555,184724396580880),(556,14027432032),(557,14027399264),(558,77379443782593027605930080),(559,17281748978008222735780493291629518852),(560,14026940512),(561,941364485729419361),(563,1153040265352839264),(569,7010591510958192271462),(574,56079522734142),(576,140750978547808),(578,77379812744499947851530336),(579,127558718095462),(582,122610110759111),(585,999917878962077846),(588,1153040262600851551),(591,1031442519617773607),(593,436896996301971481),(598,1053969871523299533),(601,14564384864),(604,119311441666144),(605,119311441272928),(607,14564270176),(608,14563876960),(611,8560230603689764896913),(615,30831150580406446081810462),(617,70730204146705235658997925),(618,1153043564894691424),(619,16577388646),(626,4990039799489383772207118158020710),(631,9445602263834016809120),(635,12913153249393756520478),(636,122610245099616),(637,122610244640864),(638,122609976205408),(639,122610177523809),(640,122610177982622),(641,17248551009),(646,122609573568608),(647,1153043564894748768),(648,999917878492004448),(649,1153043564894355552),(650,1153043564357484640),(651,125907236135081),(652,1153040265822601312),(655,64681442464497535822315536),(659,15053020601789300105250),(660,1049464070926041191),(664,15235047526),(666,125359560679527),(675,1159778958623154567292196497280771460402561028),(677,833265441161150488),(683,128106528039079),(684,128108473950310),(685,15637749862),(686,16577650790),(687,16040943718),(688,125907840114851),(689,16040452198),(693,495452590638030889),(700,7969961829224621981798),(701,1031442525658071142),(702,70125667499472766603804774),(703,125907571605606),(704,109962437927015),(705,1071984266945257574),(710,1071967224515027046),(713,58830785011785),(714,122060489056413),(718,131403183644834),(719,7010587006259187490918),(721,499954540259852332),(726,477436542122999852),(730,1648378493627318318),(731,15369273446),(732,1153050711183196335),(733,1108014716520022118),(734,125908779991241),(750,14497235077),(758,125906229502054),(759,1108014714238320742),(761,15369576550),(769,17248559200),(770,9445669824975655346272),(771,9076653869361651851427),(772,213862125879362),(773,47832715681817),(774,14647012050793696116740),(775,163424709428498568361369796612),(776,220459195646018),(777,2150187987981889525463080228667396),(778,1841997538375368710),(781,1765436344710070278),(782,1783450743219552262),(783,29017724957496356041375762),(784,4058752127205888016406),(787,3350807),(788,1031423832081375395),(789,9076635851663198011524),(790,3837170491702391414819),(791,3350821),(794,3350823),(795,33551602663442039735410722),(800,5071184301042590444973633318445159),(801,12953460894),(803,17282053283482964967200102836309532678),(804,3252549),(806,3252551),(808,9076766462650938220691),(809,4095654622005155086382),(810,217710416576578),(811,477434343099744284),(812,216061149134914),(813,224307486343234),(816,463922444504809545),(817,106115691372688),(818,1153052360450777257),(819,3837138964855463813125),(820,8191327264458147430550),(822,127558718357606),(823,900808995714924616),(825,774708206148550700),(826,8449410519962276364451),(827,9076843043630308876343),(828,756693807639068712),(829,1026909785281298532),(832,729668911339962396),(833,35737819127833),(838,98966919331972),(840,125905692598374),(842,8560226105037402456160),(844,1031424931995656294),(846,468396903785332753),(848,7896035226495378194534),(851,864780198695960640),(852,828762947690086502),(853,70124191570778093102628966),(855,1031433178601300070),(856,9445602263833748349088),(857,7010591510958326489190),(858,729666712316706840),(859,842267149502496912),(860,9076870068531105128550),(861,8338730052221281984567),(862,1031433178601111654),(864,7010587004609315913830),(865,77378373740823016268734560),(875,70125002907716676024197145),(877,56079522734139),(878,64986884076261718724296848),(880,360328107062009881),(882,31435318297265438485389329),(890,108312365498509),(892,74356059178275094559613072),(894,8560307181928007909478),(896,3505273227309335519257),(903,986391133604241540),(907,1153032017337983072),(909,178677753790530),(915,55530840612899),(917,51987721358521939121127440),(918,122060220735590),(922,3911115107179937939460),(929,396351403905458184),(931,69218124444912921037054054),(933,1017922379719188582),(934,102266795728959),(936,12214362171),(939,108314177724548),(941,810731505609375773),(943,972892980380975236),(946,118761350144162),(948,1053962173263740972),(950,869299743725199456),(952,7416415375880193605790),(954,69218382699329952165290086),(956,1053962173263970376),(958,163424709612943488351884935172),(960,118761349988509),(962,108312969625746),(963,680091924392255496),(964,7969961829224554127415),(965,9224480051571094864050),(967,128657491828933),(968,19949452987162600281341956),(969,1785015469830959972325855796076548),(971,117661167190105),(972,1031440325292630162),(973,900819991233503286),(976,32039854930983807036293126),(978,7010587004609114587238),(979,1765445692236627974),(981,3911101602426020478980),(982,396364597642289160),(983,74357498024312844173205606),(985,1053962174069358793),(986,262473817026188621641226010630),(989,30528955910882552501633030),(990,9445602263833815474336),(992,125908578615497),(994,3468384250457521315862),(995,19949674307561288246730758),(996,4058752127206357917737),(997,9076843043634604195911),(998,75564985015906321535549584),(999,14811038588914364519153670),(1000,999919527893885082),(1001,32039854930977209161138180),(1002,9445764391221176115345),(1003,237704134874960694122490560518),(1004,53330676531225),(1005,70729097260993820904235148),(1006,1044961022799421613),(1007,463904850171019305),(1008,128658230165701),(1009,131407009308846),(1011,13423026248),(1012,1108007568621101254),(1013,968389382095683686),(1014,4058752127208773836841),(1015,1108007568621101206),(1016,1826926),(1017,35737349365785),(1018,100065961246871),(1019,1108004270018969750),(1020,27203266204307802925809670),(1021,237713201929364838273316487174),(1022,6308716599),(1023,1071965574308085862),(1024,1049448671051579432),(1025,1071984267616395360),(1026,56631627382820),(1027,12886155328),(1029,7121258459103539544200),(1030,7121289988698977632419),(1031,846777897163497635),(1032,125357748199465),(1034,396364599655604232),(1038,32039854930994254611349510),(1040,1044961022799585444),(1041,255037713424232263958923649049),(1042,534850550051491080441796223129),(1044,7382507575),(1045,56079522734135),(1046,6510272574),(1047,1031425481348817032),(1048,842272647933173923),(1049,8560118009301034098824),(1050,9224218816401341014189),(1051,1044961022799724708),(1052,57430765657765662059315344),(1053,127558718234787),(1054,869294245227552870),(1055,125909249630372),(1056,3959873558),(1057,3837319124235667931153),(1058,10846928735012479344649),(1059,65289927305008105422782566),(1060,869295345544568872),(1062,129208187396292),(1063,4362526768),(1064,10805059646),(1065,1044961022799323269),(1066,125906229469286),(1067,125908578615501),(1069,972895730435014766),(1071,3542139679012831756294),(1072,470474041341850409802881228946),(1073,432395046680371228),(1074,224306412404781),(1075,40134926082070),(1076,32038969482774015937585158),(1077,752158319288533062),(1078,30239120105491),(1079,29016544167688114276597769),(1080,31435871789668988168454188),(1081,396356902134743065),(1082,436889298781052953),(1083,75566940555442764048277682),(1084,35738288889881),(1085,224306882166829),(1086,9224389965831564861542),(1087,8449478083853298319529),(1088,9261296955432352784553),(1089,257522661258232988006093234193),(1090,35737148137504),(1091,60480052568134),(1092,396364599655661593),(1093,8449478081654275063981),(1094,140751448440943),(1095,463926292795432998),(1096,391847256133091353),(1097,106114550341728),(1098,83019033739289),(1099,1153052360450613406),(1100,4058747614810167648281),(1101,16577659076),(1103,30527812208243634035957766),(1104,56826413396899792099238028),(1105,846777347407716521),(1106,138004078829755),(1108,3800425643785635569686),(1109,1053967671761666148),(1110,1958111),(1111,1957950),(1113,64986884076261718724255888),(1114,8560262142083443769353),(1115,77378373745322217379725465),(1116,9445602263833278414911),(1117,1564766),(1118,824258249222332518),(1119,83018027180057),(1120,32040039493011132496609286),(1121,1053962173263577112),(1122,8670825501939333521581),(1123,7932955736791659724959),(1124,1826878),(1125,869298094457823328),(1126,9224227824150619988131),(1127,6936804533563641004060),(1128,262471701332280350897856364548),(1129,17614238560737495402583943610296901638),(1130,4990032369431370275235846451134627),(1131,75564985015906321535680656),(1132,1153009475268640830),(1133,1153009475268362269),(1134,125907571679401),(1135,35738289020969),(1136,7711207445555250233352),(1137,106115556016156),(1138,999917878961684551),(1139,846777897163530403),(1140,1053962173263904832),(1141,128657491853492),(1142,3837377653436489867269),(1143,1153040258305876049),(1144,436897545118228497),(1145,32040113316016224353779718),(1147,463926291654434857),(1148,6510092319),(1149,1053962173263822902),(1150,495452590436966473),(1151,117658348617879),(1153,5905784839),(1154,35738087563289),(1155,3959676951),(1156,1784973377149467383782599471341574),(1157,6308765755),(1159,6510043167),(1160,548914),(1161,270367),(1162,292768063391211537),(1163,48382471299097),(1164,14462679751585358856222),(1165,3837233542096906035205),(1167,48380659310599),(1168,973040820441976523113250209796),(1169,3837251552646923583513),(1170,99516675227676),(1171,468400752277372933),(1172,396352504088174609),(1173,4989948188904125261088249311592598),(1174,869298094457921700),(1176,53330676416537),(1177,7121298997547969486944),(1178,396339309143334929),(1179,3837125451857222836232),(1180,292758717542408217),(1181,869298644481966108),(1182,468400752277348360),(1183,3837377657284981891077),(1184,125907236061347),(1185,65965048824849939653355528919397318662),(1186,396356901530705937),(1187,8449478081104518152220),(1189,999917328065290387),(1190,31435318265738591692202009),(1193,35736879570961),(1194,1957982),(1195,396343706921345032),(1196,14905257468874591666192),(1197,12214255644),(1198,7382458423),(1199,5638727773255976118991888419274760),(1202,436884901003075609),(1203,968374536071487634),(1204,4095654622005155086385),(1205,499956736397221924),(1207,477434893191151687),(1209,9445602261634590810272),(1210,7382769751),(1211,6308765751),(1214,14499438109751106387972),(1218,477437641903259714),(1220,396339309344661509),(1222,1026939476726350024),(1223,12215132311),(1224,3837359656632313913361),(1225,842274297536159913),(1226,212947450041573385342862540804),(1228,31435318297265438351237145),(1231,77378373745326615426236561),(1234,33249297426088779860983830),(1235,8560081976655387877385),(1236,67103352950386161659338793),(1237,14497276100),(1238,74356907868128918665347224),(1240,869295345544568996),(1242,53330676359185),(1243,118779396995073917778444292),(1244,3247018808627530489881),(1245,8671001142324062691491),(1246,26598397398572473734340630),(1247,1112516666678681769),(1248,178127595151369),(1250,1108007568553877702),(1251,56221175390534871540105274),(1254,468430992672432175),(1257,118210789040281),(1259,436889298781077529),(1264,396356901530705925),(1265,436889300391763993),(1268,124809066594455),(1270,51682952798215),(1273,68915671615541537363296284),(1275,6912720943),(1276,6912745519),(1278,9076626847213796245663),(1279,125908242997444),(1280,7379400247656378327068),(1282,9076770979995400454296),(1283,9076640358562769789097),(1284,574464631308560197744541761668),(1286,12080922781),(1287,100617395003524),(1292,1026920777310019647),(1293,8080529691580627828893),(1294,7379517314305567694857),(1296,3837386691973973581859),(1297,770095),(1298,436900846807425041),(1299,1827007),(1300,396343707391172625),(1301,1031430429688012966),(1304,999917878962077879),(1306,35737819258921),(1307,56628808704041),(1309,1031443075883933894),(1312,8560262138234951311496),(1313,1031423831544315944),(1315,1031427131354554541),(1316,3800484190580187258921),(1317,499933647189983279),(1319,4161151023),(1320,125907571605667),(1323,6510305342),(1324,4058752127208773902383),(1325,6678527593585029709868),(1327,999917878961954963),(1328,35736879603729),(1330,815242252061605928),(1331,455617246613692954232652029990),(1332,60480119693379),(1333,70124486763723117422739619),(1334,3800358068347996520473),(1335,7895981112923118575639),(1336,12483739715),(1337,968374536876777616),(1339,57181517660167),(1340,125357748199527),(1341,99516675194904),(1342,89070979186712),(1343,138004078985403),(1346,129208187396260),(1347,50033685356614),(1354,9076816018191502762162),(1356,91813382119446),(1358,529895767579800523319220093080),(1359,9076856556085707235506),(1363,31435318297265438485323793),(1366,32040297787973757900963870),(1370,99517345398812),(1372,9076667383459068944550),(1373,463924643527991334),(1377,1153047412648313001),(1378,12886253632),(1379,99516003090456),(1380,99516003655704),(1381,3959832607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x219c1ddc4810e51 0xef41df831701d2 0x1b2c049870309c6 0x1ba4191839701ba) (w 0x1c7407e892d01c6 0x29b41dd4405846a 0x1a84271840503e2 0xefc1de86cb0ce6)) (q (w 0x24b406e80e501aa 0xa7432188c701fa 0x38c374832305ba 0x1c0c1cb82350e3a) (w 0x37436540938126 0x834271823081fb 0xc8c07280d50ce6 0x24c1cb80e30dd2))) (q (q (w 0x8c21ddc2350e3a 0x35427189330216 0xc5c04980e30dd2 0xeec55c85f10646) (w 0x24e38e8235072e 0xf1c1e281950c85 0x15dc491410b8c06 0xe5e2b787ec846b)) (q (w 0x22e21ddc4e70a21 0x90436543bf8c86 0xb8438e44058962 0x1c7a224c0c90ce6) (w 0x296a235c0931122 0xd433b44c385c2 0x1cbc24d8041010e 0x1ff423580e909ce)))) (q (q (q (w 0x101c16883871082 0x24c38f82410d96 0x139c2d185fc898b 0x17ac296870f0fa2) (w 0x1c942628721114a 0x11bc22484c90a6e 0x1fd4334444987e2 0x19a43fa87d0898b)) (q (w 0x136623784b309f2 0xe3c2d884550e55 0x180451185fd0a16 0x138c374859509ce) (w 0x24c38f84050992 0x139c45d8a1a89d3 0x1ba4391859506b6 0x1364274817b030a))) (q (q (w 0x24c12086cb080e 0x1c0c515872289b3 0x28dc05e871d03e2 0x24c38f87250692) (w 0x13a426c872089d3 0x5604985df002a 0x1ada26cc3570e39 0xd341678673026a)) (q (w 0x180c26c8137069e 0xe1c1be87210e46 0x100436b802506de 0x542ae80350e5e) (w 0x1f8422485df0bb2 0x904365840707e2 0x29ba00ac0930e3e 0x1c0c43a8867057e))))) (q (q (q (q (w 0x1b2c38e82df10fe 0x4d6049871f0482 0x4d409bc6830e45 0x24c38f82410d96) (w 0x1c7c26c8136826b 0x90436581350126 0x17aa09ac015065a 0x2ad209bc52d05d6)) (q (w 0x112638e832d89c6 0xe1c235872f057e 0x5409a872105a2 0x24c38f82410d96) (w 0x134029877c802b 0x224c087811504ee 0x4d6301851902d6 0x5e427089450f41))) (q (q (w 0x4d4391887906f2 0x6ac07186e9063a 0xafc3b2898d0876 0x1c94349846d0966) (w 0x9043658405080e 0x169438e80930e3e 0x20f209ac0150e66 0x6ac39187ab1152)) (q (w 0x43c374867302f2 0x1a4c07180e501aa 0x24c38f80f3080a 0x1b2c02b8703009a) (w 0x1ccc2d2871d0482 0x44409a872f002a 0x101409a872f01e6 0x24c38f82410d96)))) (q (q (q (w 0x16c42fe4015865a 0x103209ac5070f42 0xb4c30687b5009a 0x1934436830507fa) (w 0x17fc32a82850b66 0x94479838d09d6 0x18da026c4ab0ae6 0xa041a085990362)) (q (w 0x4520d8c2d112ba 0x552011c3e50046 0x53e077814f09e2 0xc2c27380e90cd1) (w 0x5560fd837d0c02 0x1ba2182c4bf0b79 0x90436582cd0d06 0x130a196c0930e3e))) (q (q (w 0x94397437981ca 0x12fc049871f096a 0xb3425186e888d7 0x1c7407e80930e3e) (w 0x1c8c27188e28947 0x26243c944d9865a 0x89c1cb827f09d3 0x1ccc2b781fb0a3a)) (q (w 0x299442381bf0356 0x35417c86730626 0x1c7c23680e50e4a 0x1b2c0bd84af0126) (w 0x151a13fc37901ba 0xa1c0e183090d3a 0x192c490800912fa 0x15ac47b886d07f2)))))) (q (q (q (q (q (w 0x211a189c57503f6 0x2624189437988da 0x19ca0bdc17b095e 0x1ccc06a82f514a2) (w 0xcbc381837902f6 0x1b2c16686e904fe 0x1cbc07284d901ba 0x1c7c39286930946)) (q (w 0x101c19687230126 0x1da20bdc71d08d6 0x224c1f484f90b72 0x190c24089ab0a1e) (w 0x1c8c301846b0372 0x9fe0bd845b065a 0x1202166c2ff0611 0xcb4391860307f6))) (q (q (w 0x1c7c39780f30952 0x3f40bd827f0126 0x190c2dc40fd8e3a 0x9fe0ca889302f7) (w 0x54196817b0e45 0x1c8c30181951126 0x180c28c8729065a 0x1c7407e832d0e46)) (q (w 0x58c0f7872082f7 0x14042ef85d9070e 0x24c38f84370bde 0x541b7832d0e46) (w 0xbfc1fb830903e2 0x24c38f87c50916 0x3cc39784e7080a 0x5ec259848d0e5e)))) (q (q (q (w 0x3f406e86cb0e52 0x58e049871f0e3a 0x1c8c301827f0a29 0x1ca400a8163065a) (w 0x1c0a0b1c71d01fa 0x1c841ab815710ce 0x1c8c30180f31082 0x55e049871f065a)) (q (w 0x29fc12b83570699 0x1d9426187210a56 0x12cc2ee8789131a 0x10dc0ab872f08da) (w 0x904365832d0e46 0x55e39480930e3e 0x195428e80c10bad 0xb4442083490362))) (q (q (w 0x17fc39084cb0b46 0x55c1b783930c02 0x1c942c782410d96 0xcb439180930e3e) (w 0x118422c871d01fa 0x1ca438e801502c6 0x210200ac44901fa 0xe3c0a74093829a)) (q (w 0x14c3d340fd82e6 0x53e3fa849a829b 0x1d120abc5f1063d 0x16a0b1c737004a) (w 0x14c410784d70b1a 0x5ce0c7819c80b7 0x7f20bdc4b30f11 0xa1c52c418f8506))))) (q (q (q (q (w 0x6c656386cc833b 0x186a05fc0bf0911 0x17f20bac175030e 0x12cc36f41ef89d6) (w 0xc943038a7a8483 0x9fe25987e884af 0x122c23280f10f41 0x44a078c3f7084e)) (q (w 0xa1e029840f0146 0xbfe1e8871b07cd 0x24920bdc46d02f5 0x10c430e4313901e) (w 0xf9e1ac8014865b 0x1392202c2c50029 0x1802218c7750416 0xa34506443789ea))) (q (q (w 0x227c00a86eb051b 0x1a5c22787490b56 0x1d0425487450e7a 0x24642fe44498962) (w 0x172427085af0cb2 0xeac2d2829d0702 0x5e422d858b075e 0x1d0425484af0e7a)) (q (w 0x16ac00a44658962 0x1d2423286eb051a 0x1d142248705089e 0xa3625887410952) (w 0x119438282530755 0x1a5c0bc844f0e92 0x1d0425487450e7a 0xa3439c42538962)))) (q (q (q (w 0x1694151814b06ee 0x1d2439e86970e0a 0x1d042548745089e 0x159c1e7428d8962) (w 0x172426589548893 0x116c160858b0cae 0xa342d580150b4a 0x94c22787490e7a)) (q (w 0x12a43a284b10e82 0xf3c3a04253895e 0x12bc25487450962 0x139c2f88490851b) (w 0x153c2fe873707ea 0x172c38285af0ad6 0x116c0dc864306d2 0x1124146851d0c06))) (q (q (w 0x12c43a084af093a 0x1cec254874508da 0x1f043a4425384a6 0x12c43a0849d04a6) (w 0x94e254874508da 0xa3616883870681 0x1fe21a0c73d1055 0x213c1d589130996)) (q (w 0x1cec39e837d0c02 0x5ac1dd44498d2e 0x119605186e48777 0x1f5c30a84e110c9) (w 0x1aca235c3a90552 0x287438344898d32 0x8664198218891b 0x118c263808b0166))))))) (q (q (q (q (q (q (w 0x77e0ef80148167 0x126e1be849f0bfd 0x6c008801907b5 0x88e1118110893f) (w 0x39a0ebc1d70029 0x100420140c98192 0x39e2dd855f0aba 0x3343368785090d)) (q (w 0x13ec32140cd9076 0x180c34a85cf0a2a 0x130e22d86048947 0x9e604382790271) (w 0xb7c0a288a50cd9 0x9e43cf8677138e 0x7c404385750aca 0x1e7a13cc1fb0aee))) (q (q (w 0x21c13c855d082e 0xd3a13cc1fb0aee 0xdbc2738357029e 0x25742ff85fd138e) (w 0x1574086857705f6 0x1bf42f485e70bc2 0x1edc1ff84030b5e 0x7ec13c88110aea)) (q (w 0x1eda0a7c1f10aca 0x9e62ba881107fe 0x5448884e3099d 0xe3c17e84cb1276) (w 0x17fc2fe835b06b2 0xd9c33b85af138e 0x7ec2bb85750aca 0x21c3a442fd83e2)))) (q (q (q (w 0xbf62ba81fb05fa 0x88a263c5750e91 0xdbc181810b095e 0x21c1b385af0bfe) (w 0x7ec2b282fd098e 0x4340a7833903e2 0x1d12111c21b05f6 0x7ec0a782230aba)) (q (w 0x28644578402829f 0x15d42b2877f04f2 0x237c43c80d08447 0x159424d837d0882) (w 0xbec0a782210446 0x1dea068c1fb03e2 0x88c06887770af6 0x7ec2bb82fb029e))) (q (q (w 0x3343a040d183e2 0x7ec2b280d10db2 0x7ec0f8857b0aee 0x33403786de819b) (w 0x290404b406f81a2 0x158c33d80ff00ba 0x100c07d857d0a62 0x9e425e855d0dfa)) (q (w 0x159440886e30f6e 0x7c4068806f0aea 0x20ec2ce405d83f6 0xdbc3b38357069a) (w 0x1ddc3ee85ff12ba 0x1be04385af1052 0x33616283590791 0x177c2ec806f0e81))))) (q (q (q (q (w 0x15dc20084030272 0x7c42b2805d08f6 0x17ca037c1fb010e 0x213a037c06f03f6) (w 0x180c24040d18442 0x3443bf8695004a 0x1bc408802508b6 0x7ec2b2857500ba)) (q (w 0x103c4e0840880bb 0xb4426f809280df 0x161c4df4093870e 0x116408b851081a3) (w 0x3439b40fb931a 0x45e56282f881ff 0x19d418882330675 0x29ea0a7c24f119a))) (q (q (w 0x88e36682219076 0x195a119c5f104fd 0x12744d542798996 0x29ec29a88d4858b) (w 0x95c137835d062a 0x1b340ed88a3064a 0x1043fb82c5005a 0x5fc29b849d074a)) (q (w 0x17c42d580150582 0x8e41018a7a84af 0x162c36681db064a 0x5416082570473) (w 0x8e43cb42578b56 0x16ac00a82c104ae 0x1b344188a7a8473 0x1b3c05e86d104af)))) (q (q (q (w 0x16ac00a82c10472 0x161c11042398daa 0x88611c86e30d9a 0x26ac23c89ff0f2d) (w 0x2a7c3684239893a 0x13e430088c306ee 0x1d5c2f887e909ce 0x12ac23681550d9e)) (q (w 0xfbc36c87970082 0x127411c83eb07e2 0x5560bf82210d92 0x1b3456385a50479) (w 0x1b2437186870daa 0x28220aac22102aa 0x29ec17482030b0e 0x5fe19281e301ca))) (q (q (w 0x1b32110c4bf0f81 0x5fe2d586e302fe 0xf840df894114f9 0x1b642bb84110292) (w 0xa942d586e30442 0x21bc1c084430d8e 0x221436a86870f8e 0x5260aa88df0546)) (q (w 0x100435e84270db1 0x11b423884170dbe 0x132c26681490bce 0x1b2415187c710c6) (w 0x1b8c34386d502fe 0x1fea0a4c1550b56 0xa841d5846b02de 0x524367837d12ee)))))) (q (q (q (q (q (w 0x1b620a4c6870daa 0x88c01a85850b26 0x164437185fd09ee 0x18543d086710b4a) (w 0x1a1c36a816f02fa 0x95c00a415589c2 0xa741bb86d10292 0x5560aa83af0756)) (q (w 0x5be4fc837f08f9 0x27a0bec7fb0c01 0x5540be809f86ee 0x52434386d502de) (w 0x21ec1d083ae8293 0x17f2096c16f025a 0x61c283881d0b22 0x18020aac3a9075e))) (q (q (w 0xeaa0bec3a70a0e 0x4b40aa817d013e 0x1a1c36a84e309be 0x7a400a409f8292) (w 0xb441b882608293 0x116c211869482ab 0x46e08d848882fb 0x194a0bfc09f0da5)) (q (w 0x61e2ff8a570502 0x1920f4c7f11351 0x9040f44221897e 0x88436c83f70dbe) (w 0x1b8c2aa83f51592 0x7ec2b7821b0ad6 0x249c4ca42218d9a 0x132c2fe422394da)))) (q (q (q (w 0xcb211cc5230b5a 0x9f411c81c5054e 0x1afc07980ef0446 0x1f2431085550a4a) (w 0x21b453483970ad6 0x8e611081fb0ade 0x21ca11ec08512b1 0xe7411e40a18142)) (q (w 0xe42b781c50142 0x255a050c27d01de 0x193c00486150096 0x3bc05083f90c96) (w 0x7ec01c822304fa 0x216c3cb40098ade 0x2424e8065093a 0x1f24074852507ea))) (q (q (w 0x188453483970aaa 0x7ec2b7821b10da 0x88444c82210472 0x137c4da87a08013) (w 0x37406c86ea8073 0x24050c4e300cb 0x8862b787c881b3 0x1d04111c3f70aa9)) (q (w 0x28dc3b542398e8a 0xdbc198810b06ae 0x15bc00480d90f92 0x95c1be877a84af) (w 0x95e3a2856f0f92 0x88c2b584c30f45 0x242b781fb04ae 0x24ca130c0d90c06))))) (q (q (q (q (w 0xdbc09280690162 0x174c18487df01d2 0x6940fd821b072e 0x364144800901b2) (w 0x130413080090662 0x8e2034c0d90012 0x98403480b187aa 0x36400481fb0ade)) (q (w 0x15bc0584069808a 0x11406c800903f6 0x2c406c82888163 0x88c3f380088163) (w 0x95c058856f03f6 0x15ac50c877e8163 0xbec03480b10442 0x1a425d81e880d3))) (q (q (w 0x1bea004c00901b2 0x154a034c6c701e6 0x19ea058c3d307ae 0x94c36640d981ca) (w 0x13f41df8600824b 0x15520f4c60309ce 0x9ac00a422183fa 0x33c2ee83d88447)) (q (w 0x5211cc46d1356 0x12dc11c424d849a 0x94e27386688473 0x5212bc8310029) (w 0xc0c0c542619326 0x98c115418b871e 0x24da131c057046a 0x2394180405180a2)))) (q (q (q (w 0x9ae3ef81c701d2 0x5213ec3630029 0x76c00a42818586 0xa86160801483b7) (w 0x52134c2690029 0x73c00a41d583aa 0xb061ae8014839f 0xdaa161c25f06d9)) (q (w 0x9d400a42c584be 0x9b6136801484eb 0x5203cc0790029 0x9bc00a427184e2) (w 0x9ce139801484df 0x96a174c7db0029 0x97c03e425b84be 0xaf615e801480fb))) (q (q (w 0x52127c24f0029 0x97c03f407780ee 0xb1e163801480ff 0x52133c2670029) (w 0x1cc00a424b8496 0xbf6405801480e7 0x52184c82f0029 0x231400a4311906a)) (q (w 0xad615a8014862b 0x52196c8a10029 0x222c00a42b38566 0xd764b9801486b3) (w 0x521b1c9b10029 0x158400a425184a2 0xdb6466801486d7 0x521b8c9bb0029)))))))) (q (q (q (q (q (q (q (w 0x7c00a4027804e 0xdfe3488014803f 0x521cbca470029 0x145c00a439d91ba) (w 0xac615880148743 0x521d3c8a30029 0xdec00a40138026 0xefe2f6801486f7)) (q (w 0x5214cc2990029 0x239c00a43d58d56 0x97e12f84d28807 0x52149c2930029) (w 0x58400a44099092 0x109e314801482c3 0x52220c8bd0029 0x1b0c00a4443919e))) (q (q (w 0x11f644b801488d7 0x52038c0710029 0x34400a40cd819a 0x560a7801481a3) (w 0x10f4160824f04e5 0x11e43b284390bf2 0x37453d414f8bc6 0x10f613286b48873)) (q (w 0xf72008c0190022 0x178c16080e502c2 0x39406a862a8033 0xb0413e87608913) (w 0x12ae2c38a848937 0x8fa008c01b0021 0x1f8c2e442198432 0xe4c0d384ee847f)))) (q (q (q (w 0x12f6259898c8977 0x8c2263c24d04d9 0xb2c2c383290052 0x133e22c85ce8053) (w 0x191a269c0ed021d 0x28c22b44d98aea 0x14641f088e08147 0x250215fc4b3057e)) (q (w 0x26dc31e44e583ae 0xdc02582af0a8e 0x25ac114869d044e 0xde2b781fb0162) (w 0xf601e88f70d7d 0x1a02275ca250479 0x180c2614501849e 0x15740c486fa8987))) (q (q (w 0x1bb40aa86ee8a2f 0x86c34584410582 0x14be23687ea8a57 0x1bc418982c50a55) (w 0x14d62d586fe8a67 0x14ac359834703ba 0x1bc4189853305be 0x77441586ec83bb)) (q (w 0x4620eec6f10de6 0x20dc452847508a2 0x6fc04380350a82 0xb7c2d582270dfe) (w 0x1bfc2f986f68233 0x7c408c85750aee 0x28d437684d70632 0xb7c15288df06de))))) (q (q (q (q (w 0x3941328a7a8233 0x237a113c0dd01aa 0x1bc408c86ef06ee 0x1b6a08cc1dd0dce) (w 0xb040eec6ef0de6 0x46637881190886 0x1bb2152c299044d 0x89c37843478a2e)) (q (w 0x19f42da85fc88eb 0xe0440e80850996 0x145c33b408582de 0xa942ad86ed0dde) (w 0x772295c531064a 0xcec10781bd049e 0x1bc40ea852b01ba 0x11d417085310232))) (q (q (w 0x1b1c4a9808483bb 0x16a451a86ed064e 0x1bc4379868b11be 0x1ae2042c1dd0232) (w 0x1bb428b837d115e 0x21437383250ab6 0x216378811908ea 0x1baa08cc4d7068d)) (q (w 0xc7c1134085810a 0x1bda0eec46d0be2 0xc9e37d82890cc2 0xc9c2598a7f03b9) (w 0x133430083770dde 0x21437988630996 0x195a0eec6f10dd6 0x25dc3764347950e)))) (q (q (q (w 0x1bcc43181dd0996 0x259437841dd8de2 0x77437580dd0d8e 0xc942c3803e88eb) (w 0x45402384750dce 0x89c3638185095e 0x1bc437581dd01ba 0x11d415686c6807f)) (q (w 0x774379868b01ba 0xfc37686f10dd6 0x14b411386ea807f 0x542f541dd8de2) (w 0x5241cb8361114a 0x5ac2298510802b 0x15c4f188730822 0x109c30084e70dce))) (q (q (w 0x12c400a86ef06ee 0xfac23b85650dee 0x14fc18686c707c2 0x37411382dd0a86) (w 0x1bc40ee86eb0292 0x1e2437742ad807e 0xb8400a83eb08ee 0x89c23685430a7e)) (q (w 0x1bac37d814901ba 0x1bb401f81dd0312 0x242200ac6f1055a 0x43c0ce81510072) (w 0x12bc0c287d91262 0x21428e85670d16 0x5437f86f10b4a 0x37437540398de6)))))) (q (q (q (q (q (w 0xe406e86c6807f 0x27e447940398dd6 0x67612b822682a3 0x2f419d86ef0542) (w 0x110c37886f305f6 0x11bc00c41dd8dd6 0x52e1bb814a855b 0x1a2c23780190dde)) (q (w 0x5437f85a50de6 0x1bc404289f905ba 0x77437683a70dce 0x52a00cc6eb007e) (w 0x1bfc2d286f30d16 0x1bc404289f9002a 0x77437683a70dce 0x21820a5c6eb007e))) (q (q (w 0x125452f830f0a02 0x230437d85f10966 0x1a2c48a860109ce 0x169422180390de6) (w 0x27e416e80150dfe 0x1b9c37886c7010a 0xfc0ee86ed074e 0x52c37780e50032)) (q (w 0x53c0b0430d8dd6 0xc3e221876505ea 0xc3c2fb836d0ec9 0x1bec5008346861f) (w 0xc3c24e84b3097e 0x1bbc186836f062a 0x1bb416e80190296 0x1bcc2d2803f03ba)))) (q (q (q (w 0x1bac00a86ff010a 0x132c48540198072 0xb042d286ef0cae 0x1bcc37580390032) (w 0x6600a86ff0de2 0x5600c80150a69 0x15c4eb85090821 0x15942c383e10dce)) (q (w 0x14b40ec883b0a86 0x1bac06e86c7124a 0x249437540198dee 0x6600c84170a5a) (w 0xd40a285f7106d 0x15dc4338069038a 0x20fc49686f70dda 0x1bcc492852d03b2))) (q (q (w 0x37436382590dce 0x1b1a01cc01505be 0x6600c84af007e 0x229446b828104d9) (w 0xf9c4a0824f05d6 0x14fc056823e807f 0x9d41d085870dea 0x12cc1294085857a)) (q (w 0x1bb40c580690c02 0x219c0ec80e9125a 0xe94379868b124a 0x12c444086e70bc6) (w 0x1bdc00a80dd0d8e 0x1b1c2bb83bf04c6 0x220406e86f70dce 0x1bac00c8015083a))))) (q (q (q (q (w 0x52e170892480d3 0x1e640c4892d0dd9 0x5142f586fb08e2 0x5403486eb0296) (w 0x1be2034c0870232 0xbc43c28ab90422 0x1bb433680b71076 0xd42db836f0b5e)) (q (w 0x18042fe87fd0c06 0x9f415b88630996 0x6400a83a50de6 0x1a637580690232) (w 0x1bdc07484b10135 0xc8c2f8831b0d8e 0xe2c37680dd089e 0x288c3fe832706de))) (q (q (w 0x195c26584cd0c02 0x9f415b85a90296 0xe94379868b0dd6 0x2de0348019002a) (w 0xc8c37788230dd9 0x113c08580390dee 0xc9c37386c706de 0x133443f80dd0c02)) (q (w 0x1bcc431814b0996 0x2dc0348019002a 0x180c25d810a8073 0xe601c86ea8233) (w 0x1a020a5c4b314bd 0x62607280d504ae 0x62e00a84050dd6 0x28dc37689470dd5)))) (q (q (q (w 0x54373818b0dde 0x212034c0690072 0x101403481df0526 0x6405b80390c06) (w 0xcbc1894019802a 0x1a619184428073 0x9b437682430519 0x16ac20288e306c6)) (q (w 0x6437f86eb002a 0xe1c1688186810b 0xc8c37386ed146e 0x214471844303b6) (w 0x1bac00a85a50b56 0x21637980190dfe 0x132c19187fd0dd9 0x16ac32b88e30886))) (q (q (w 0x1bfc37580150b4a 0x21604286f30032 0xf9a01cc0390029 0x6437f80150b56) (w 0x14d205bc0850dde 0x1a400a40198032 0x1a63758019016e 0x6220c3c3310dd5)) (q (w 0x2143778015080a 0x1a410d83390032 0x1baa00ac015030e 0x5400c80b70886) (w 0x1b9c01c86ea802b 0x33200ac0b7002a 0x1c1200cc6031126 0xe61d283350666))))))) (q (q (q (q (q (q (w 0x52034c7fd0e71 0x5f42334085833e 0x35c00a40b7897e 0x834125867481af) (w 0x62614b823a830f 0x62e00a83dd0f01 0x520cfc0990725 0x190c49941998332)) (q (w 0x7760718014838b 0x12a411fc0dd0d91 0x2641068a7284a7 0xdcc3e7831b0632) (w 0xeac1d7836f06ea 0x5e40aa87070be2 0xbcc17782270d92 0x1a3c129871501ba))) (q (q (w 0xe940ee813b058a 0x24243f94155867e 0xe9409d82c502f2 0xdd41b98155067e) (w 0x55611f868f03ba 0x7740aa8879047d 0x16a4270881c82ab 0xebc1d582538552)) (q (w 0xa060bc868f0e1a 0xeba149c3810ff1 0xa0411f425384a6 0x55438482c103ba) (w 0x5e4129887882ab 0xa0627184c084a7 0x122214bc4e303b9 0x12cc35084d705ba)))) (q (q (q (w 0xd5c1408323052e 0xade0ee81550e16 0x172c00185af0441 0x20c42183bd05fe) (w 0x1bc22984570a2a 0x1824318865f0c8a 0x139c26585a90cb2 0x16041fb85ab011a)) (q (w 0x12743868603056e 0x1c5425f871104fa 0xc8c17d82970966 0x1c22001c1550e16) (w 0x20e38a80f31082 0xa5c25980030e0e 0xd5c0ee82810d92 0x57a001c1550e16))) (q (q (w 0x5ec041415f87ee 0xbdc2db40838e12 0x1c2c13e85ab0e32 0x12c411f422182aa) (w 0x1c1a140c711047f 0xd5c191854b0106 0xade0aa870b052e 0x64c1b7820d0461)) (q (w 0x13e432185f90c02 0xbdc083831f09ce 0x17c424b876504fe 0xb1616e835708da) (w 0xfdc04688ef00dd 0x1c1c32282c50e2a 0x1b242d480830c12 0x16ac38c84e101ba))))) (q (q (q (q (w 0xadc11085810082 0x1c4414b86030502 0xd5c13e81dd0e1a 0xe00181550e16) (w 0x55438585ab04f9 0x1c64227828880df 0xe14b800300de 0x22da037c4490e6d)) (q (w 0x15bc38c4155834a 0xe243d042218ace 0x135c360892a8503 0x1edc305875c8513) (w 0x14a42b142b78ede 0x171a177c5cf0b96 0x149451042f18ac6 0x934449801285ef))) (q (q (w 0x20ec2ab81928027 0x4942ee875f03b2 0x11b424e85e5131a 0x64e08680410aba) (w 0x11b42ee80c90289 0x4340478193023a 0x4ec02084af093a 0x43408e81a2811f)) (q (w 0x157423684950276 0x326257849d09f2 0x263c01a821106cd 0x158c06485e1131a) (w 0x13e424a85131126 0x12bc24e808f0ef2 0x1042ae846d0962 0x3260718124811f)))) (q (q (q (w 0x23e086808f002a 0x10a412a85ab003d 0x4342fc812506ae 0x12c43d1842d0856) (w 0x12bc24e85191126 0xfbc016843b0372 0x12bc24e808f08f2 0x26b4257860308da)) (q (w 0x4342ec846d093a 0x95c4828766803f 0x11b43b284fd056a 0x1e8c2d580e3002a) (w 0x1274092846d10ae 0x23e257810d0f2e 0x1d9a108c3291165 0x1c443cd8255946e))) (q (q (w 0x20341b1811d02c2 0x10ac13e81d5029e 0x11b43b282e1085a 0x12742578797024a) (w 0x215c3d185ab021a 0x1274086879708da 0x215c2d587a2829f 0x1274086879708da)) (q (w 0x1c41798318861b 0x7541cf82e90be2 0x1d9412b898f05c2 0x22c0ac842d08da) (w 0xc340d180ab016a 0x116428881590352 0x12740478669095e 0x1ddc086879708da)))))) (q (q (q (q (q (w 0x1c608680c9029e 0x13e43bc819310ed 0x19bc0d1814b03ca 0x11e43b287810062) (w 0x12bc24e898d0bba 0x1e5c2f8807108da 0x1041624031821a 0xc8c496883b006a)) (q (w 0x1d9c0ec89050eee 0x17c4018831f114a 0x127423c8071131a 0x494071801508da) (w 0xc6257810d0f2e 0x23e27c84c509b9 0x12ac400864104a9 0x4740478779106e))) (q (q (w 0xc43cd84af003e 0x1d9429681d90a6e 0x1c4092898d08da 0x7e0868797093a) (w 0x5400f86830eed 0xc43cd812501c6 0x974111401f821a 0x462018c2fd057a)) (q (w 0x38400a407186ae 0x2ae1728a94811f 0xde205ac0dd0dc5 0x1d7401287b7096a) (w 0x1d60d380748193 0x25c27d84770a25 0x224c3f084a308c2 0x180c33685630abe)))) (q (q (q (w 0x14b40ec882081c3 0x1ac43b6810a81c7 0xd3208cc3230c06 0x11842e7411d87ce) (w 0xb3a0a5c6630762 0x7a428a414f8c06 0x5663018461034e 0x17fa0c9c4530dc1)) (q (w 0x196415389690f4e 0xb2c30181548347 0x44c22988b482ab 0x15e427380e90a16) (w 0x11b4211872d07fe 0x179c42b41a9896a 0x28ec426849f095a 0x12fc1f5845b0b0a))) (q (q (w 0xb941444223860a 0x896112811484ab 0x12b212ec50704f1 0xe242ff4279885a) (w 0x13f424a42c592d6 0x52083c5f1020e 0x154155417382e6 0x1abc23d84008557)) (q (w 0xae429440b98172 0x7a15cc5cb0b8a 0xb742cf401f8962 0xba62f88650859f) (w 0xab212cc35704b1 0xf743af42ad85be 0xc161508ac285fb 0xda2186c3290e8d))))) (q (q (q (q (w 0xbac0b0430f8596 0x46e194811a82c3 0x1cd20c3c1d7030d 0x75c01f431387a2) (w 0x5e01a8016807f 0xa205cc0b90861 0xf5c309400b8016 0xc6e30184848053)) (q (w 0x293a0a5c3b50295 0x1294046431f871a 0xc9e2528a66811b 0x26a198c2e70f5d) (w 0x130407d409b9206 0x3c64f680f081f7 0x52199c4b50fdd 0x4bc00a413f827e))) (q (q (w 0x4c60988014825f 0x52099c1330029 0x34c00a407980f2 0xcfe1b2801481a7) (w 0x521a6c35b0029 0x37c00a419b8336 0x1de03b801481bf 0x52039c0730029)) (q (w 0x50400a418d831a 0x1ee09d807a802b 0xb0a03fc13b00fd 0x17840de413b8276) (w 0x59e0b384fe8283 0x205208bc2df022d 0x4cc1a942c3894e 0xd4e1b0824f02c2)))) (q (q (q (w 0xd6e1fb84a70819 0x19c044839f1539 0x92c39d8325046e 0x176c2f881bd049e) (w 0x2b14173800f100e 0xe7a1b1c2a10406 0x27f403383658116 0xc9413082370632)) (q (w 0x8de1738203001e 0x506127814106a5 0xa841b182370e75 0xa421b1cac5100e) (w 0x6d60dd81b5036e 0x6de19482cb08e5 0x59e29781670e59 0x104a148c2bb05e1))) (q (q (w 0xbc643687510706 0x22c04483a3029d 0xda619f81188113 0x23a21b6c08710f9) (w 0xcfc1e643738022 0x9f408c4375810a 0xe4c23081a086f3 0x7120d0c13b00fe)) (q (w 0x74453541c5904a 0xd7e1af81dc83a3 0xdbc1be82550e6d 0x5c45034255874a) (w 0x23a0b8c2e5040e 0x1ce41bb839f90f2 0xec61be87368747 0xb961d1839f05ca))))))))) (q (q (q (q (q (q (q (q (w 0xbb617682eb0d19 0x1cda05ec73d0179 0xbb439c80bd141e 0x221a172c2e5073f) (w 0xb8411343a387f2 0xbdc11442e585ca 0x3dc30683f703ea 0x1c1441680f881ef)) (q (w 0x72114c47b008a 0x144200ec1a50c06 0x139c00e873b10a2 0x12943a0845b0c02) (w 0x1b3200ec82d093a 0xfcc48a85110332 0x10142e54199897e 0x116c0cc873b0c06))) (q (q (w 0x17fc2d787490b56 0x1eac05f85d68333 0x210c0fa83e30f6a 0x6643a083f7111e) (w 0x16cc27384f31182 0x1cf42ff86010b62 0x1474416856f0d2e 0x7409240bf8e92)) (q (w 0x1d0205fc0bf003b 0x128425281998446 0x114c44142f7817e 0x130c28a88c10e82) (w 0x1a5c39e81a50c06 0x23021dac4e70ade 0x21c21e6c40f00aa 0x237c30084f307ee)))) (q (q (q (w 0xed439d81990ade 0x17fc30085b10b66 0x2fc29b873d105a 0x3b407b419985ee) (w 0x29414386231236 0xd6c46086590caa 0x1d041fb86e100ae 0x16c42d984f30446)) (q (w 0xd4441685ff0c02 0x15bc34b873d086e 0x66436682f7017e 0x3b63018512817f) (w 0x13041d5873b034a 0x16cc27388c108ca 0x20b42ff86010b62 0x8a43a0856d07ee))) (q (q (w 0x2fc00e86970e7a 0x114c3328704803b 0x14c27b840f017e 0x180c09286cd0102) (w 0x226c13f40818ada 0x182c39c40bf8966 0x1b3433183930e6e 0x12cc26084610e8a)) (q (w 0x180427385130a2a 0x3cc24540f786de 0x1b820ccc7370d9a 0x1b3438287450e02) (w 0x144c19583290966 0x17f44ae84e70e6e 0x180c1e580cd0e72 0xdbc2ff42298b5e))))) (q (q (q (q (w 0x1d042d784530452 0x1d242d5822988b6 0x17f42658862850f 0x180c1e4873d0276) (w 0x180c3f885148277 0x4ee2d7813b0452 0xbfc3d080a51235 0x1c1402b86e106b6)) (q (w 0xa0c1b787370016 0x17fc07987490a46 0x2694443854f0aaa 0xfdc2fe84f509e6) (w 0x1d0434b873d0ada 0x16fc07082868453 0x158c44985150b82 0x12fc26086cd0452))) (q (q (w 0x1d142d78603093a 0x158c44985128507 0x135411442878c06 0x3b40d286cd024a) (w 0x16bc3018283050e 0x3b62d787f10e8a 0xa0e30186430b8d 0xe7c39b82390511)) (q (w 0xcc141873b12ee 0x24442681b3091e 0x21c475883706ce 0x11b42598857006a) (w 0x16bc300836f0aba 0x139c27e84f90fe2 0x37448286e28067 0xab412b87648367)))) (q (q (q (w 0x1fcc14e819c8507 0x6cc3b780dd0dc6 0x2544fe419d83ba 0x80c0e882b104ce) (w 0xb7419283a7044e 0x41c3b8409583b6 0x1e5435f82528367 0x67605a819d03ba)) (q (w 0x7460ce81190efd 0x362101c1a7133d 0x5ea06cc0d5101e 0x28dc44887b7079e) (w 0x1dfc038876f05a2 0x36438c836f033a 0x1dfc08581d10eba 0x66c04b40d9833a))) (q (q (w 0x138c0c686428217 0x1dfc1e283c701b2 0x66c3de41d1833a 0x1dfc3ae866309c6) (w 0x94e0e880d9033a 0x1e5412984e30125 0x66c277425381b2 0x94c3b7839309c6)) (q (w 0x6743bf80d903a2 0x364271833e81b3 0x9120e8c19d0efe 0x2340fe89a50bf6) (w 0x3a43db815f07ee 0x69c13b81210422 0xb7416783cb0462 0x1dfc38c82cb0eba)))))) (q (q (q (q (q (w 0x236c3314121833a 0x1e8c090836f0766 0x219416587170c6a 0xcfc13e879509c2) (w 0x6743bf83570ede 0x1dfa090c7190eba 0x69e2b2819d0296 0xb3c53c82cb0e2d)) (q (w 0x1dfc38c8121034e 0x1d740e880d9033a 0x15bc05b88108243 0x139c4aa85ca816f) (w 0x12fc240850f077a 0x10bc08941a788b6 0x10da0fec16b0766 0xb1402887a10716))) (q (q (w 0xafc3db87ad0382 0x15c13181f103fa 0x16a405b81a70f46 0x1e5435f812109c2) (w 0xd5c3b7833f04fa 0x7440ce877f01b2 0x232422e40b78eba 0x6743bf836f0cc6)) (q (w 0x83432182308243 0x48418c82e90cf6 0x7c16e819d0efe 0x11b408380e50be2) (w 0x1edc24e81d10eba 0xada05bc0b70952 0x1dbc17d812182f6 0x3641ab830f034f)))) (q (q (q (w 0x6743bf80b703a2 0x486090876e8383 0xada0e0c1c10e31 0x190c44641fd85f6) (w 0x12e41e781b90012 0x7f40d381b988b6 0xd5c0e880b70382 0x2de0ce877f01b2)) (q (w 0x2dc0ce86030efd 0x1f340978096816f 0x2de14b80b681b3 0x4be04d8913021d) (w 0x3642fb85f51155 0xf2428a82bb08b2 0x4ba0a7c085029e 0x288c3db84a901e6))) (q (q (w 0xb7c0a784e703d2 0x6743bf808506ae 0xf2428685ca825f 0x12a407988d0829f) (w 0x199c31681e90f6e 0x1afc0a7829d0782 0x17f42d7832f0e32 0x1dfc191875d09ce)) (q (w 0x16a41ab8297033a 0x53e05b819d0efe 0x145422d845f0f45 0xf2414e8667025e) (w 0x1c641ab87951126 0x1dfc191875d065e 0xa5c0a780b7033a 0x53e31684e8825f))))) (q (q (q (q (w 0x1e9c0fd80ef0615 0xa9c0d187a101df 0x2142708659029e 0x9dc15d83c902d6) (w 0xd5c3ca86bf025e 0x1d7419787190b52 0x2dc0ce877f0646 0x6e43db412f852e)) (q (w 0x4bc0a7c01f0952 0x1d741978719052e 0x6743bf80b70646 0x69e25788d2825f) (w 0xa7c0fb886d1285 0x137c0d3c655034e 0x16a4097860301fa 0xcbc38c87950d7e))) (q (q (w 0x1dfc05b83230eba 0xe140d3412f833a 0x1e5435f84df0b52 0x250c07589bc834f) (w 0x1e8432a8051054e 0x1461c1838505a2 0x4ac23480eb0189 0x2dc191875d05a2)) (q (w 0x175a062c19d0efe 0x7ec0628029099a 0x1afc333862d05e2 0xe14197871905a2) (w 0x1dfc05b83230eba 0x13441a14029833a 0x149c08885d70606 0xb440f981fb043e)))) (q (q (q (w 0xa9c1c183850c2a 0x1e5435f80510052 0xc8c3ae832f0e32 0xd2405b819d0efe) (w 0xc8c3ae812f0ede 0x16a40ce877f016e 0x1dbc0d38603029e 0x1c64191875d025e)) (q (w 0x6743bf80b7065e 0xc8c0a7875c8053 0x180c05b832f0e32 0x1d72028c19d0efe) (w 0xcbc38c83230372 0x3160ce877f0c06 0x1c6406283ad0f45 0x1dfc0b580b7065e))) (q (q (w 0x22243db40c5833a 0xf240b58051018a 0x2dc191875d0c06 0x1dfc014840504fa) (w 0x6ac0e64051833a 0x89406a89270cf6 0x240fd803710da 0x1e5435f81a901ca)) (q (w 0x943db84af033a 0x1e443b74037880e 0x4ae18f823c818b 0x312097c87503b9) (w 0x1e5406f89f311e2 0x4ac11540c5895e 0x4bc3d140df8c1e 0x1441978719025f))))))) (q (q (q (q (q (q (w 0x53e05b819d0efe 0x1c640148183006d 0xc8c3ae8051065e 0x53c0ce877f016e) (w 0x249c0fd80c8806f 0xdc095814f021a 0x144197871901fa 0x1dfc191875d0052)) (q (w 0xde35f819d016e 0x14401b84e30189 0x1c64191875d0052 0x6743bf80b7065e) (w 0x12d4135872c8053 0x1edc1978719025e 0xdbc30084e7004a 0x2dc191875d0052))) (q (q (w 0x48201bc19d0efe 0x145422d84610726 0x139c01b83b70772 0x1d74014836f0c02) (w 0x6743bf80b70646 0x12fc0cb82cc8053 0x1edc25480f30616 0x180c22d83cf02fa)) (q (w 0x1d7438c805d1022 0xcbc01482210646 0xde0ce877f016e 0x1c64408810d0191) (w 0xdc19780290442 0x6743bf80b70646 0xbac1a94029816a 0xaf419483c2806f)))) (q (q (q (w 0x176195893280a3 0x1c12014c0290e91 0x15c16140b583ba 0x1d8c34f87a0816f) (w 0x32606e8704818b 0x172090c0d50d4d 0xce2097c737080a 0x53e1e583c904fa)) (q (w 0x34e069808f04c9 0x1e820bec0dd01fd 0x34037419780a6 0x69e14a8218833b) (w 0x1d12085c18d0215 0x6a607480f30a5e 0xa209fc13f0695 0x115405341b98b56))) (q (q (w 0x42a053c18300a6 0x2c426c417182e2 0x159c28e8a7703f6 0x73607486a88383) (w 0x180c19782cb06e9 0xe341c7809a83a3 0x214240409b874a 0x190c17741e98c06)) (q (w 0x7b422c81951126 0x7b62598603131a 0x1dea0f9c7a70c01 0x252a0fec60b02f6) (w 0x57210cc2e9144e 0x6da0aec60308b2 0x6de465855b0296 0x87e15c850d0795))))) (q (q (q (q (w 0x156c259815d0979 0x64009820882bb 0x1b5c39c836f07ce 0x5743a284010c16) (w 0x180c0dc82a10ab6 0x177c2ec811c82bb 0x5641c98013140a 0x12cc0bd873907ce)) (q (w 0x26e2009c6030372 0x8a408ec48b0bf6 0x4c3a280f307ee 0x7c3a0815d0082) (w 0x10d403d80308027 0x39406a8429015e 0x7441ae82030806 0x9f40ed832f00e2))) (q (q (w 0x4c39b40318c06 0x87a009c1b90062 0x17f430085af06de 0x17c4248810709ce) (w 0x10430184b308da 0x17ec04088c0815f 0x8a404685af050a 0x2bc3a283f7111e)) (q (w 0x13842d286590cd6 0x232c19481b711c6 0x1cf434b82a10026 0x7c0dc80310e82) (w 0x6e401886cd0052 0x180c0dc82a10e2e 0xc630180f68027 0x180409381290c3d)))) (q (q (q (w 0x2062eb8acb0686 0xdbc26088c90a25 0x6e415081a50796 0x4e0098603066a) (w 0x1cea057c2270d4d 0x29455341278896 0xeac27083af103a 0xa42b3851d14ee)) (q (w 0x4a6126829a814b 0x5662d7846108f9 0x27e448585a51181 0x49c39d873d0302) (w 0x57601487450e72 0x35407283630d4d 0x14c3b341818372 0x21e41c080c5022a))) (q (q (w 0x6044fc8179120a 0x5740ee84e10b4a 0x14740bf801f14ee 0x292029c0290ace) (w 0x23f42d8834702f2 0x1cec39e874107ee 0xa428e801f0e8a 0x2941928260814b)) (q (w 0x954464405380a6 0x4a20aec10514be 0xddc39d41298736 0x8dc3b241818e72) (w 0x65a0dbc1b903b6 0x29dc0bc811309c2 0x34a0cbc5670a3a 0xc541b98079065a)))))) (q (q (q (q (q (w 0x1d041c0819706c2 0x6e4014873b0e7a 0x6041b7817f003e 0x180451185b1036e) (w 0x3a427384f90bfa 0x11b42f887f71462 0x6e402980410966 0x574346405382fe)) (q (w 0x1b6c39c8299004e 0x82c0dc873b0e7a 0x11042ad82a10966 0x11c088415d8372) (w 0xd54134823b0223 0x1e9407480cb069e 0x16bc2ff836f0302 0x1d2c3ff85e10bd2))) (q (q (w 0x1104105815d0802 0x6e415080530ab6 0x14e009817f003e 0x1ce439b80bd0e75) (w 0x1d3c0fe8760817b 0x5763a688788197 0x3cc08e41818196 0x1dec3a783f711fa)) (q (w 0x1b5a08ec01f0eee 0x1d1439d873706fa 0x65e2ad840102fe 0xa64090c0e50241) (w 0x520dbc1b90196 0xd8401687f5131e 0x139c43c80bf0cd2 0x1cec39b897706fa)))) (q (q (q (w 0x11b425981b9017a 0x60205fc17f0082 0x6e405f81dd0506 0xd9a05fc4b302fe) (w 0x16bc07489e91532 0xdf427385ff0cd2 0xa6439d873712ee 0x156c23684b3017a)) (q (w 0x6e415080bf0aba 0x7741528180817b 0x2fc05e81b7836e 0x2f60bf81b90542) (w 0x39406a82570879 0x47405281dd0302 0x5fc01481b90a3a 0x2940db8196814b))) (q (q (w 0x6e41508053017a 0x1e3a029c01302fe 0x12fc4e2841909f2 0x5cc1038128814b) (w 0x18042d784e70a22 0x50205ec1b90bfe 0x9c08283db039e 0xfd42a981f10642)) (q (w 0x2f41b78315014a 0xeec485402786c2 0xe8a052c739024e 0x19542e4864d0b5e) (w 0x9c01484e10b4a 0x1cec172873d014a 0x101c0bf81b90542 0x11ec2c584bf08b6))))) (q (q (q (q (w 0xf3c2b3851d0be2 0x76c0d940278052 0x12fc0dc846d004e 0x13cc02f818e804f) (w 0x17fc2a885fd035a 0x20142d285c90b5e 0x159c022841907c2 0x1cea02fc0290a3a)) (q (w 0x1dcc3bd805f0882 0x12fc22d81b90542 0x14c01382fb0b16 0x27408940a58026) (w 0x9541c087cf01d2 0x5e443c87f302de 0x1b6c39c86970372 0xa64069873d024a))) (q (q (w 0x1cf402f86db0e72 0x9c05280950e8a 0x5fc0dc82a105f6 0x162c25f845b0026) (w 0xb44040402780a6 0x95c353405f870e 0x77402f876101aa 0xa843a7873b01ca)) (q (w 0xf3c28e847b0372 0x16bc2e4405f8052 0x20639b837d0bfe 0x77443c82830e99) (w 0xa8402f80818102 0x12fc22d817f0372 0x44420f405f8b16 0x12a407984bf008a)))) (q (q (q (w 0x1cea022c77b0e9e 0x1d8402282990242 0x6e43bd874f0c16 0x1140dc8080808b) (w 0x12fc2c5802700be 0xa840bf805308b6 0x201a013c0130372 0x37417d801301fe)) (q (w 0x201c0134045804e 0x3ec33440138026 0x1802029c46d0982 0x14e02984e70762) (w 0x7202fc34101fd 0x17c07f874506fa 0x9c00980dd00a6 0x21ac11d4013808a))) (q (q (w 0x14742b38805037e 0xf5406783d8808b 0xfd41f083ed008a 0x162c03180f90842) (w 0xa8401384c10026 0x1c12009c1b90052 0x9e0dc80130812 0x53a022c01303d9)) (q (w 0x180c202801f07f6 0x23641c940538372 0x11ac029836f076e 0x14e0dc84050c06) (w 0x1c54079860b0e12 0x1b240138707008a 0xad413a40278026 0x1d94083802d03aa)))))))) (q (q (q (q (q (q (w 0x6e4259846d1356 0xa7412b8708808b 0x7743f98905044e 0x17e00987050372) (w 0x242c482825d0755 0x1fcc1a3406386ee 0x9c02f870a8103 0x4c06480130d92)) (q (w 0x754125826c804f 0x101424082fd1126 0x9f425f80e50c06 0x4c0dc870500bf) (w 0xa0c3844095804e 0xebc1d5829d06ee 0x1c140ee81790372 0x4c36480950e16))) (q (q (w 0x1c12013c027097e 0x4e01380dd0026 0x1ea013c0e505f9 0x17dc3d940958116) (w 0xb4139409d8bc6 0xbf2016c1b908f2 0x1d12052c0e50806 0x11ac39c860b02f6)) (q (w 0xce439b84050c06 0x2f6009821b0372 0x754156824f0059 0xb60dc80e505fa) (w 0x15c43380eb01bd 0x15d40dc812b127e 0x1e443b340bf8052 0x24fc0168a71017e)))) (q (q (q (w 0x24d4481831d0256 0x7c01485750372 0x2f413e8013074a 0x1e3405f40bd8372) (w 0x14c3b340df8f3e 0x37c30580f310ce 0x86c49a8903063a 0x12cc00f8013074a)) (q (w 0x120c0c94053817a 0xafc27387590a2a 0x5ac0a7836f0c02 0x15d410d83ad10ce) (w 0x6e420280130052 0x14c3aa848d0c06 0x14e009821b003e 0x14c435d82570da1))) (q (q (w 0x6e420281d505c2 0x1b44120802c817b 0x4c0148a371492 0x2f421c40df8db2) (w 0x1b3c0dc827d01be 0x1042029c0530d9a 0x1e8422982c50a72 0x4ec2d284e10b96)) (q (w 0xa42ba80cd0e72 0x101434b873d0026 0x51c01886030372 0xeb4433893502d6) (w 0x7c3a0801300ae 0x6e402983790d9a 0x180c07b83c88063 0x238c04281dd080a))))) (q (q (q (q (w 0x169455640538372 0x13843058a37070a 0xce439b846b0e72 0x180c0dc84050e7a) (w 0x2f601486cd0436 0xc5400c809d0621 0x6625f83e70722 0x1e8424082771125)) (q (w 0x1ce427089170b4a 0x180c0dc89350032 0x49405e80130052 0xc4366873d0d2e) (w 0x17a00cc01300a6 0x14c01880190372 0x10b404e81608033 0x139c03440318856))) (q (q (w 0x69407b8513019a 0x6e400c84c101ba 0x6406e87370c06 0xbec117812e80a7) (w 0x6426080dd034a 0x33200cc0530372 0x45c06540538726 0x227a02fc17f0676)) (q (w 0xa439d873d0d2e 0xe0c329895c80d3 0x1dcc3a7849b146e 0x57401485a50372) (w 0x1a40dc82c109c2 0x6e4052409d82fe 0x86c19d817f00d2 0x2760098019013a)))) (q (q (q (w 0x1eb405187b50821 0x15c1d6865f0ef6 0x1dcc3bb8659008a 0x7c48185750032) (w 0x1d9a022c0290026 0x6ac022890506be 0x39417e85a509c2 0x5fc0148069005a)) (q (w 0xb604e80130032 0xbcc43381cd05f9 0x28c4c440bd81ca 0x1e844e6844c8197) (w 0x2f449a89170a3a 0x1a8c3bb876100ae 0xb0400f809d0ee6 0x16940dc817f00d2))) (q (q (w 0x6401684e10aea 0x31205ec0290026 0xa8c48288790702 0x169427080bd12a6) (w 0x1a40dc802d0582 0x4c00c817f0052 0x9cc163807a805b 0x394018824f04ae)) (q (w 0x6e405282f5004e 0x17fc49a82808063 0x1dec2d784a909ea 0x1dcc1e7858d130a) (w 0xe244fb40bd8d46 0x24d448b87a081bf 0x114420a827e81f3 0x9b447485c90376)))))) (q (q (q (w 0xad41f485af04a2 0x41c4d585f10a9e 0x12a43bd83f908da 0x2f428e80df01f2) (w 0x169427086590c96 0x1a8c22d80310ec2 0x27416e85750ee6 0x29417a8027080e)) (q (w 0x5fc0148069005a 0xc60dc80130032 0xe0414e82570189 0x13844a982a3075e) (w 0x24140bc88790b4a 0x1a40dc80270062 0x4c00c817f0052 0xc641b2807a8063))) (q (q (w 0xfa40da81f104de 0x26ac2f88553056a 0x1dec1fc846d020e 0xb7417980f90952) (w 0xb040168407013a 0x1dcc32c864b0d46 0x147427085750b4a 0x3c018849b01be)) (q (w 0xa403481b903aa 0x2f4009801902fe 0x169404e81b90936 0xb4013803109c2) (w 0x640bf802900d2 0xf8026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,103915996905512),(4,60480052191273),(5,69218382739866198042026080),(6,824257699197952065),(7,8412688158700394250269),(8,1053962173263577153),(9,15301607464),(10,846764701211787292),(11,8671001141774575272038),(12,15302402144),(13,128657491853475),(14,810732052479139902),(15,13422501913),(17,11953886516118047424537),(18,6510272567),(20,1867876),(23,470472832268456844783858786454),(24,8412688178495361908765),(25,8449613206685458677856),(26,15638241382),(27,1126002722118926364),(28,106115288473640),(30,1026877343580626951),(31,1031430430090616876),(32,13423403111),(33,131407344418919),(34,310370753145336647824117205737619065159705),(38,17614319707709186437789785569672429574),(39,2150158269259479796238880205774854),(40,58337681405931213911490604),(41,9445602263282448728108),(44,70126147015730145602445445),(45,1071974371340607590),(46,7121298996998213673056),(47,4056957346531648622789314741010496),(48,128105185615972),(49,477417848747548697),(50,1253404),(51,900803498022609028),(52,8412580087698808872985),(53,900812294652502148),(55,105565331554349),(56,869297544769216608),(57,79724055724060),(58,7121235925710293500000),(59,77524495597596),(60,112709404557340),(61,918813498284212253),(62,918813498284212269),(63,918811848412078109),(64,2150173129074197938230118735806489),(65,60453153926184396336201753),(66,106113677393948),(67,15369789542),(68,7121289991448628961376),(70,6789226034488081571913),(71,1089564),(72,9076870068534930620518),(73,436885451698528284),(74,918830540714442781),(75,11678236816),(77,477873872630738251199109341206),(79,10201079832),(80,1253473),(81,184724396580897),(83,3578997139462407987212),(85,9076816018191502762167),(87,864790645130281092),(88,57181517406246),(89,38551851406509712621966464366888673377),(90,11274616860),(91,391853303446970393),(92,74357387415906546045231206),(95,37884478659198598977809991907938533382),(96,14647120164125271072791),(100,11275542568),(101,101553311018852303090425861),(102,9445602264933528240172),(104,135805055344684),(105,89064804155417),(107,12147957788),(108,619028357250304586020564369436),(111,6912696367),(112,8818588628253749854304),(113,1044961021121700003),(115,1058473469204021350),(118,1076477971639205984),(119,970576122668919724959043026950),(120,17614360265098638401774391523706871824),(122,688312495490894232518423412759),(123,9445602265482814292064),(124,17614096578911860333487157387479687174),(126,53330005188633),(131,7969961829223414095968),(132,633883637721706630220229042322),(133,106114550341660),(140,869298094457921632),(141,8449514115399230496870),(143,54429986807834),(145,12080922652),(146,12080840793),(147,105565599989792),(150,436885452101099526),(152,120407194820636),(153,120409073868828),(154,2089328376747009536170510218559494),(155,9224480048271284723875),(156,9076843043636752203878),(158,125905424121958),(159,57430913249733200202276892),(162,1126024166086426726),(164,125906229436460),(165,8560158549945359982688),(166,118477423830625435487641606),(168,262474421747451923532362153990),(169,32040076422541273758973975),(170,869298093518168160),(171,9224403479381037998243),(172,9445444614202457849900),(173,6789226034488282898505),(175,31435871735624143573663766),(177,117659959459937),(178,35738288906269),(179,981902929756471393),(184,32071479521657768093780933359457992732),(186,14462684238689358585862),(189,968383877490368567),(190,92919000735798),(191,12886147096),(192,60453375368225355894857753),(195,8449433042359063699500),(196,72241877803954047448023176),(197,118758128517148),(198,106113677910044),(200,12080922777),(202,106113677910112),(204,55012766304930989200826438),(205,106113677795356),(206,7084360465156395245613),(207,106115691405329),(208,277702482907292327321763980006032876609565),(209,2150187984958357441786294709854214),(210,106113677860960),(211,574461911225524617121948041319),(212,7416401821642950647831),(216,10200776728),(220,1867821),(224,31133566484728744641896473),(226,35893212846015744832302131301326200928),(227,463904850170945558),(232,869294245227003932),(235,125905155678252),(238,1482780),(239,125905424130092),(240,12885426204),(242,1108003719121911904),(243,70126146975197199670255779),(244,110513871388700),(247,7382769755),(249,1765462734666858502),(255,10847144907794660253730),(256,8338770590665645785251),(258,92919941062758),(263,100616522457190),(264,7932969247040450404496),(265,589329584846879257896546533478),(266,9076766467048917327968),(267,819750800968704103),(268,968382783885336723),(270,11207663671),(273,15369576544),(275,12148031553),(276,4056959819991218871853634365874201),(280,7121298997547969658976),(281,999917328065290336),(282,328785315336847385),(284,14429733017),(286,19344621101943064459608070),(287,815243897504079912),(291,33551602663470080704659502),(294,102816082649132),(295,102815814148140),(298,56523923579480062934130751),(299,842272647933091884),(300,1031430430090764457),(301,1053944579064422445),(303,70730204146705235390537773),(305,3837251554846148182041),(309,549710667369536414716009046057),(310,846773498378747948),(311,792727003912568876),(312,846773498378551340),(314,846773497975898156),(316,127558718603469),(317,53332219781145),(318,106115557138476),(319,1108007568553853024),(325,819752450236145767),(326,3959873578),(327,100067035111527),(328,1153049060909113446),(329,27203266204315499775762438),(331,1482849),(336,11879653420),(337,4362461225),(341,31435871668058053327265809),(345,106114751643692),(351,633890285780345517797259419656),(352,103916399665196),(353,391853303446839304),(354,468406799994003492),(356,436889297707253777),(363,257522056869024564400476962820),(365,14499402080404331839506),(370,12013019161),(374,102816418259076),(383,477436542123024388),(384,3837386676579804274711),(386,1153047412648255532),(388,1031425481080111148),(390,8449478081104519176294),(393,477431043356925956),(394,8670825501939333521452),(395,855785096552431766),(397,8560289163680670335072),(398,396347005858979865),(403,55617339674522515006808102),(408,9076843020546001363046),(409,1108007568553877654),(422,106115557187612),(424,463918594536169513),(428,8449478081654275063852),(429,31435871731112847029248008),(432,103916398542876),(436,869295345543938076),(437,125907840032812),(438,9224403476630446973030),(440,8671001142324062609452),(441,1053962173263904920),(445,1153052357832785964),(447,125905423613996),(449,32439284391977),(457,106115691405456),(459,1031427131354554412),(462,125907571646508),(463,98968060067905),(464,125907236102188),(470,40134926139417),(479,125906228920364),(486,1182081068773129654318939215605454412758458374),(492,108312768168068),(494,14161297540),(495,125909316288644),(498,178125716103172),(508,179226167279687),(510,179227241136199),(512,14362935495),(513,846777897163448364),(514,12953460780),(516,869295345543512104),(517,98531291680770756681695240),(523,15369781449),(525,70126146975193350909665413),(526,1031434827733975136),(530,222658218901570),(537,120407396073604),(540,12148031512),(542,729666712316706881),(546,3246811620502199779345),(547,262473817284542107418527580164),(548,105565196312621),(552,1108009768114151602),(556,14027432032),(560,14026940512),(561,941364485729419361),(579,127558718095462),(582,7379517376978602893321),(585,999917878962077846),(588,1153040262600851551),(589,851279839670779948),(593,8560275652881788223584),(597,129207985578148),(601,14564384864),(607,14564270176),(608,14563876960),(611,6936818041613878329388),(615,1153049061714428000),(617,396364598112100371),(619,16577388646),(626,125907236053036),(629,1967626490880327118079514537869318),(636,122610245099616),(638,122609976205408),(641,17248551009),(649,1153043564894355552),(650,1153043564357484640),(655,64681442464497535822315536),(684,128108473950310),(685,15637749862),(686,16577650790),(689,16040452198),(693,495452590638030889),(703,125907571605606),(704,109962437927015),(705,1071984266945257574),(721,499954540259852332),(731,15369273446),(750,14497235077),(761,15369576550),(769,17248559200),(772,213862125879362),(774,14647012050793696116740),(776,220459195646018),(778,1841997538375368710),(781,1765436344710070278),(787,3350807),(790,3837170491702391414819),(791,3350821),(794,3350823),(801,12953460894),(804,3252549),(806,3252551),(810,217710416576578),(811,477434343099744284),(812,216061149134914),(813,224307486343234),(816,463922444504809545),(817,106115691372688),(822,127558718357606),(826,8449410519962276364451),(827,9076843043630308876343),(828,756693807639068712),(838,98966919331972),(851,864780198695960640),(852,828762947690086502),(858,729666712316706840),(862,1031433178601111654),(875,70125002907716676024197145),(877,56079522734139),(878,64986884076261718724296848),(880,360328107062009881),(915,55530840612899),(918,122060220735590),(929,396351403905458184),(933,1017922379719188582),(941,810731505609375773),(946,118761350144162),(962,108312969625746),(963,680091924392255496),(964,7969961829224554127415),(965,9224480051571094864050),(967,128657491828933),(971,117661167190105),(973,900819991233503286),(976,32039854930983807036293126),(979,1765445692236627974),(981,3911101602426020478980),(982,396364597642289160),(986,262473817026188621641226010630),(989,30528955910882552501633030),(997,9076843043634604195911),(1001,32039854930977209161138180),(1002,9445764391221176115345),(1022,6308716599),(1025,1071984267616395360),(1026,56631627382820),(1038,32039854930994254611349510),(1045,56079522734135),(1051,1044961022799724708),(1052,57430765657765662059315344),(1053,127558718234787),(1058,10846928735012479344649),(1062,129208187396292),(1065,1044961022799323269),(1066,125906229469286),(1067,125908578615501),(1071,3542139679012831756294),(1073,432395046680371228),(1074,224306412404781),(1076,32038969482774015937585158),(1078,30239120105491),(1080,31435871789668988168454188),(1084,35738288889881),(1090,35737148137504),(1094,140751448440943),(1095,463926292795432998),(1097,106114550341728),(1098,83019033739289),(1106,138004078829755),(1110,1958111),(1119,83018027180057),(1120,32040039493011132496609286),(1121,1053962173263577112),(1125,869298094457823328),(1135,35738289020969),(1137,106115556016156),(1141,128657491853492),(1142,3837377653436489867269),(1144,436897545118228497),(1148,6510092319),(1149,1053962173263822902),(1150,495452590436966473),(1151,117658348617879),(1153,5905784839),(1154,35738087563289),(1155,3959676951),(1159,6510043167),(1160,548914),(1167,48380659310599),(1172,396352504088174609),(1174,869298094457921700),(1176,53330676416537),(1177,7121298997547969486944),(1178,396339309143334929),(1180,292758717542408217),(1182,468400752277348360),(1183,3837377657284981891077),(1184,125907236061347),(1185,65965048824849939653355528919397318662),(1186,396356901530705937),(1190,31435318265738591692202009),(1193,35736879570961),(1197,12214255644),(1198,7382458423),(1199,5638727773255976118991888419274760),(1203,968374536071487634),(1204,4095654622005155086385),(1207,477434893191151687),(1210,7382769751),(1211,6308765751),(1218,477437641903259714),(1220,396339309344661509),(1224,3837359656632313913361),(1228,31435318297265438351237145),(1235,8560081976655387877385),(1238,74356907868128918665347224),(1242,53330676359185),(1244,3247018808627530489881),(1257,118210789040281),(1264,396356901530705925),(1275,6912720943),(1276,6912745519),(1284,574464631308560197744541761668),(1297,770095),(1298,436900846807425041),(1300,396343707391172625),(1301,1031430429688012966),(1304,999917878962077879),(1307,56628808704041),(1313,1031423831544315944),(1317,499933647189983279),(1323,6510305342),(1328,35736879603729),(1334,3800358068347996520473),(1337,968374536876777616),(1339,57181517660167),(1343,138004078985403),(1346,129208187396260),(1347,50033685356614),(1359,9076856556085707235506),(1366,32040297787973757900963870),(1372,9076667383459068944550),(1373,463924643527991334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x21e43b1869f10d1 0xb042d2800f120a 0xa403481b90062 0x3e009801902fe) (w 0x1a5c3d0886902c9 0xa8c53084e10e7a 0xa406e873b0b4a 0x3e0098019001e)) (q (w 0x1ed43d584f30cc1 0xd6c2d881f507c6 0x15d428e88fd111e 0x1a9a013c0570052) (w 0x39406a80450356 0x12fc0bf806900be 0x169410d80190982 0xa4009800f09c2))) (q (q (w 0x72416280f8805b 0x1112018c0290aea 0x1c9c16282af08fe 0xc43e981c3127a) (w 0x138432c89850c7a 0x9c016849b0b4a 0x1dec3bb80570f5a 0x12cc0dc87730d46)) (q (w 0x15d424e8069097e 0x3c260817f0052 0x2442013c0130032 0x186c269800705b6) (w 0xdf41c0851f103a 0xa8c2d284e1123e 0x24140bc887912a6 0x13040bf80270052)))) (q (q (q (w 0x64007849d0966 0x1cec0ee80078026 0x26643a0400f8032 0x116421f83e10f1e) (w 0xc5442f801100f2 0x180439b836f0702 0x1324265873912ee 0x16944a9865700c6)) (q (w 0x5fc2ba81b90546 0x1a5c39e81250032 0xa40098007001e 0x1ce2008c00703ba) (w 0x441b085a500c6 0x5fc0dc81dd0e7a 0xa4003800f0032 0x2ae2003c00700ca))) (q (q (w 0xb7433186dd041a 0x1940d8400f8be2 0x93409f82708023 0x66c1598393012e) (w 0x91a009c8e3031a 0x25743fe83830b4a 0x1d0200cc029000e 0xdc05f85f702ce)) (q (w 0x23c448187450e72 0x6e400c81dd0246 0x1c07e8025095e 0x1f4a00cc3a50022) (w 0x8d42d881c309be 0x70401e88ed10da 0x9400c81fb0ad6 0x4401480070aea))))) (q (q (q (q (w 0xe34183401992b6 0x1484075886d03fe 0xa429d82d70ba6 0x140d78446804f) (w 0xa40dc80270396 0x12408a4005800e 0xa407e84af0f76 0x292c2ff4027800e)) (q (w 0x452013c027071a 0x9c2e9853b0042 0xa44c284af000a 0x196c31a862f000e) (w 0x8c4c8804c800b 0x192432683fd000a 0x16944c286550a0e 0x137c0148025095e))) (q (q (w 0x141c0f94005800e 0x43a013c0070306 0x6a43a0402d8182 0x261428381dd021e) (w 0x137c00285730b4a 0x640038029095e 0x8408940058022 0xfe40118301100a)) (q (w 0x159c0038025095e 0xb5430689e10052 0x9c01685d705a6 0x195432c86490c9a) (w 0x137c014851d095e 0x16940144019800e 0x4400280190043 0x8e0ee8696800b)))) (q (q (q (w 0x16011800512b5 0x135c2ad83310245 0x5c402840278652 0xb619488e30722) (w 0x1440c688951071 0x1e8404c81830cc6 0x12bc19481b911c6 0x243c26f8011000e)) (q (w 0xb439c802101be 0x1c38281b9021a 0x8c38280270022 0x8e00281b90812) (w 0x6000804b12bd 0x9e3a2872d0e81 0x13b428283fd0dc2 0x19344c2800709ce))) (q (q (w 0x169400384df0caa 0x21143c3402d8052 0x154c199880503f2 0x12bc4b7874107ca) (w 0x139c014851d0aea 0xeb400384ed0e8a 0x189432286330002 0x12bc3088609084a)) (q (w 0x17c400384f109da 0x1c27685070e8a 0x1d0c275400185f6 0x12bc0dc804b127e) (w 0xc601480070aea 0xb641a280c30bad 0x1dc346824f0e72 0x92405d827504da)))))) (q (q (q (q (q (w 0x20140df81c30fa6 0xa428e86970372 0x1c26f84250c72 0x1e8451280a6806f) (w 0xdc18980570e86 0x1804511803100da 0x8430486170002 0xb420288e309be)) (q (w 0x1c2578697074a 0x8c0dc81dd0022 0x7740914001800a 0x460ee873c800b) (w 0x77401340018002 0x16bc4ba85fd09ce 0x8600381b906f6 0xea42ff8a5712d1))) (q (q (w 0x7840ee873706fa 0x401485a5000e 0x9e00081e08047 0x29dc0ee80190e6d) (w 0x169401185670a3a 0x5d41d540198052 0xdf452b89f90cb2 0x9c06b87370d2e)) (q (w 0xa42d28023000e 0x66000801902fe 0x207412a80e90591 0x842d785ff03de) (w 0x6e4382873906f6 0x436d85a50a06 0x6142578029123e 0x7740038027013e)))) (q (q (q (w 0x8e0be80c88043 0x9c00c82fb0042 0x26d447c87ba8043 0x61448f802d8546) (w 0xc60148007095e 0xb6003802d0051 0xc40bf80dd0d2e 0x601380010042)) (q (w 0x24c447c8a290f75 0xa400384af030a 0x9c04f8a7713f2 0xa400085670a3a) (w 0x9c00c82fb0046 0x6453b802c8033 0x9c000851d0ace 0x1a000c0110052))) (q (q (w 0xc2a000c00109c6 0x1aa44b3400783ee 0x461958101019e 0x200cc5370001) (w 0xefc38240218be6 0x23aa011c00106fe 0xbb454f85eb0bee 0x9e000885304b2)) (q (w 0x1d1439c846d0aba 0x9404980b503ba 0x4043803504f2 0x144c0ee80328053) (w 0x200a016c0010966 0x1b5a018c70501da 0x74438a80f30136 0x21401684010062))))) (q (q (q (q (w 0x8400f80290c06 0xa64ad8001006a 0x1c44161814d0dad 0xc40f187070d1e) (w 0x25c2008143155a 0xc6c28984610966 0x16dc14884e71126 0x13842d48659130a)) (q (w 0xd427186030446 0xa601480010046 0x21c2598a7f0289 0x4dc00240318002) (w 0x1ce400b88eb0bee 0x1d14236855d0cee 0x21c01a8279004a 0xaec10940338002))) (q (q (w 0xb41e5840101da 0x180c0f4808501ee 0x439b80350066 0x1ce41768030805b) (w 0x12cc236817b0bba 0x86c19c802c8067 0x3842e3402d821a 0x43018035080a)) (q (w 0xb0c0198744806f 0x138c111874100ae 0xb601680010e6e 0x1a019c3bf0001) (w 0x1e9c55687a101e6 0x19644818935063a 0x7c01985a909c2 0x1e00084e3083a)))) (q (q (q (w 0x128c1f084530815 0x196447d866d0c96 0x7c42d484e101ce 0xefc13c857704c6) (w 0x1c3aa848d006a 0x138c20e821b010e 0xa401681dd0002 0x1cec4158736800f)) (q (w 0x1c2c41587068053 0x1dea016c00110aa 0xf64158777016e 0xc401e89390e9d) (w 0x138c20e818105be 0xa4019802d03ba 0x2a12003c001000e 0x642014c001006a))) (q (q (w 0xbb40a288a509ca 0x36c01087890e72 0x943a2846d096e 0x1cdc01b8001010e) (w 0x180c24c89848043 0x69403285a909c2 0x8601080a10982 0x1cdc010882b0e75)) (q (w 0x10e2010c0070d9a 0x78c1978a09040a 0x4043855910a6 0x8b405d804e804b) (w 0x68c0df87850c5a 0xd4243853d1076 0x16a42708001010e 0x94364857703ba))))))) (q (q (q (q (q (q (w 0x1a1c14b841d0db2 0xcc06e80010d9e 0x5fa012c021000e 0x84003802501ba) (w 0x46c19480b8800f 0x1f2a010c00109ae 0xf8411a840d03e2 0x19b40df80570aee)) (q (w 0x21c2f985b70e82 0x401a81250d9a 0xb638284d7004b 0x11bc05540218042) (w 0x100406786bc806f 0x24201ec0010be6 0x10042fe85af006a 0x43a284ed010e))) (q (q (w 0x400884d70be6 0x1a34076805a808b 0x4402280cf01b6 0x8a008c0070042) (w 0x1d2a010c4d7004a 0xc401682230802 0x21c36d812d0e72 0x1cec36682e50d2e)) (q (w 0x8e2010c0010042 0x42db803d03ae 0x8e00380110042 0x97a012c6970259) (w 0x1ce42db8037002e 0x21c01a82790db6 0x439d800d09ae 0x1c00880210046)))) (q (q (q (w 0x406a8a42801b 0x5e001892d0023 0x1e1401781030c85 0xa44336814b0462) (w 0xd426b83310b6e 0x138c08c80010c06 0xb7419181dd061a 0xfac00040218002)) (q (w 0xb60f180008047 0x2017c5870001 0x151400040318a5a 0x11629f8000807b) (w 0x2024c53d0001 0xfbc000404b87e2 0x13e2c28000809b 0x2028c1d90001))) (q (q (w 0x74c000405b83d6 0x1a62a0800080c7 0x2036c3090001 0x1e2c000407790a6) (w 0x26e1b5800080f3 0x204ec3710001 0x20ec000409f9456 0x29e54f8000814b)) (q (w 0x2055c39d0001 0x1f5400040b58742 0x2ee4a08000816f 0x202cc0590001) (w 0x6443840bd860a 0x3064528000817f 0x2061c5b70001 0xd400040c58cea))))) (q (q (q (q (w 0x3260f38000806b 0x206bc57f0001 0x4f40004087810e 0x39e20b800081c3) (w 0x2074c41d0001 0x106c00040eb909a 0x18600c806081db 0x168a079c8370001)) (q (w 0x6417f40fb8032 0x3fe09b80008033 0x205cc0b90001 0x75c000410186b2) (w 0x4361cb80008207 0x2068c0d10001 0x77c000410f8292 0x44e0c380008223))) (q (q (w 0x2005c00b0001 0x12ac000411784b2 0xfe01f80008233 0x2071c0e30001) (w 0x88c000411b82ae 0x48642b8000823b 0x2091c2790001 0xf7c000412986da)) (q (w 0x1c010800c8003 0x12c02d80688043 0xdcc06a843280b7 0x48c01180e301d6) (w 0x8e043803500b6 0x2e4008800305f1 0xc94113870a8007 0xe16e84d70006)))) (q (q (q (w 0x17fc3bb83770ecd 0x2440f885af046a 0x6fc06084010272 0x1d9406180490966) (w 0x135c1ee81290006 0x5fc043803500b6 0x96a001c023052e 0xa40798563006e)) (q (w 0x1441078583037a 0xd416e84d7010e 0x37400140118066 0x35405740038022) (w 0x84001401181ca 0x3fa001c007001a 0x4cc00a40078bee 0xa5c39e400d869a))) (q (q (w 0x15dc4a640218006 0x384014c70d0047 0xf4c06b8783003e 0x7c014403387a2) (w 0xf4c074802d0f06 0x1b54019873d07a2 0x8a010c0210006 0xf441e98783003e)) (q (w 0x8406e873c8047 0x4c400a40038006 0x68200ac07d012e 0x133c0aa893301da) (w 0x8619a86030596 0x1cdc3828a370e71 0xc407340298006 0xce08e84e3000a)))))) (q (q (q (q (q (w 0xd644983c1098d 0x1cc14780670475 0x44413a804b04da 0xb2c01988e3016a) (w 0xee40d340378006 0x4cc06c834f0152 0x3cc08585d9001a 0xbac1008123004e)) (q (w 0x11b4002803100c6 0x1ce41a682cb02c6 0x1cdc39e80610126 0x2b42e640278006) (w 0x42c0218015001a 0x804091811901e6 0x23c002803100c6 0x24c39c834d004e))) (q (q (w 0x18439b873d006e 0x28427180030596 0x8f40cf83c2801b 0x98c53684050026) (w 0x7ec07e834d0b66 0x1d0436680290012 0xe9434b87050e6e 0xce400180330b02)) (q (w 0x138c032800d09c6 0x1dc2f48210801b 0x1d1410c868d00b2 0xcc020874102b6) (w 0xbc19482cb0192 0x12009c00d0006 0x40c0224015807e 0x29cc0b440278062)))) (q (q (q (w 0x136c2288663012e 0x9d42fc810b00e6 0x40c08d809d0226 0x17c4002803105ce) (w 0xde00a88e308da 0x13b44c885b101e1 0xdc3a283f712ea 0x1cf400a873901be)) (q (w 0xcc3a081250d9a 0x5627184050006 0x23c41d6827b0269 0x98c0fc800309be) (w 0x4943828581002a 0x1cf434b87410d9a 0x4c00680030066 0x1d040ad8744801b))) (q (q (w 0x28400640138006 0x17f4273827e801b 0x10406888030b5e 0xc382802f0066) (w 0xde03180f2802b 0x144c0c584f90062 0x214259846d0bba 0x22b424940318c06)) (q (w 0x17743ad80c71006 0xc401084b308da 0x1c14020802f002a 0x343a280030066) (w 0x2c0a588ca802b 0x5dc4a2400b8066 0x19c0c480428043 0xc6001804b0232))))) (q (q (q (q (w 0x26e40cc85fb0451 0x1d04366873707ee 0xc019847b0f2e 0x1c14006802f0016) (w 0xdbc00e400b802a 0x1c1401c82cb1266 0x3400a800b0006 0xc2b782be8017)) (q (w 0x540b583ac802b 0x49436680570c06 0x3401987410e8a 0x8c36a40158016) (w 0x198c0ac85fe803b 0x8e301836f0732 0x8a201cc8bf03c9 0xcc20285cb0b5e))) (q (q (w 0x28a01fc0030c06 0x1f4c32c89890cbe 0x7d454387ad0b52 0x1b84229803f04c6) (w 0x1d0436683f700ae 0x742b7800d0d2e 0x5423d87970016 0x2200ac0030066)) (q (w 0x334029839502b2 0x180c10d80290e6e 0x8c02e403f8006 0x8e0d28405007e) (w 0xdbc230888d0bfd 0x101430180cd00a6 0xa9c02a822a807f 0x12600181fb0f4e)))) (q (q (q (w 0x12439b832b0389 0x3dc28984e70c02 0x13842d486590982 0x1a5c3a0860300ca) (w 0x15bc10d80330e7a 0x340018023034a 0x774005c0150016 0x19e200ac4e3001b)) (q (w 0xb8c147802b013e 0x100c080826d04ea 0x2c087827d080a 0x37400540238006) (w 0x43c01a803e80a3 0x1c2201ac00b04fa 0x9b41218035051a 0x9f40118405065e))) (q (q (w 0x8e00a800b021e 0x45c04f821d0ecd 0xfe00580330e22 0xc7430a87a713ed) (w 0x196432d80030042 0x1b2411f85a909c2 0x2c08b868f0e1a 0xc401e4021801a)) (q (w 0xcc018c0b70b8e 0xb2c005832f005a 0x54301803d805e 0x14c04186c880a7) (w 0xcc011803f0042 0xb2c0184021802a 0x1c1c016832f005e 0x180c00580330042)))))))) (q (q (q (q (q (q (w 0x54a010c051002a 0x1240e3860106a2 0x432011c2630d0e 0x1ea016c00b006a) (w 0x172c13a84590056 0xb43018089080a 0x54005810f04fa 0xc01080090b5e)) (q (w 0xa9c07786148057 0x1ab436c886d1286 0x1964011800303f6 0xac27088650caa) (w 0x7ec00485b30b62 0xcc00e856f002a 0x8e001800d0042 0x42427384b30925))) (q (q (w 0xfdc06a85fd0eb2 0x101427080bf01f6 0x15bc005804104fa 0x1d540068021003a) (w 0x5401186030066 0x5b430a402b8006 0x7e443283ad126a 0x1b3c015826309c2)) (q (w 0x8c3cd87550d36 0xcc2b7801d001a 0x8602880030042 0x182400c865d0195) (w 0x3e200cc5a909c2 0x1c4427085a901be 0x180c038803d0ece 0x1ab436c801f06d2)))) (q (q (q (w 0xc8c08080330f06 0x54005802105ba 0x5430140238006 0x190c03f80748057) (w 0x1d940838121001e 0xc8c080846d0966 0x54005802105ba 0x241c07a811e805b)) (q (w 0x57c1938abb0c4e 0x2c436886df10ca 0x5403882fb04c6 0x1ac01684e1002e) (w 0x404072803d0066 0x15b401082dd0646 0x34015800b0046 0x1e3407c40318006))) (q (q (w 0x6201ac76b0dbe 0x15c370835b003a 0xb7419181010066 0x15b400a800b0042) (w 0xc5a00ec00307ee 0x1454331819511fe 0xf3446084530132 0x234273801d0daa)) (q (w 0x7c40fc803507ee 0x1ac01680310076 0xcc27085a901ca 0xf400b801500e2) (w 0x3416e83230202 0xac00580230ada 0x3a006c0030042 0x166c35a85cb08c2))))) (q (q (q (q (w 0x230c082807901ca 0x13e40f281210c86 0x28c42f8846d09fa 0x3424e801f0f2e) (w 0xc8c00a80330082 0xac005802105ba 0x2ca005c0510006 0x2f405a82a10876)) (q (w 0x36001802f0156 0x34a007c00b00dd 0x138c02781e1004e 0x56005817f001e) (w 0x2415585b102a1 0x25dc39e86970e0a 0xc3a085810e6e 0x5e005873a8013))) (q (q (w 0x3400b80150011 0x2c19b8503001e 0x10406889ac8013 0xc23684b3023a) (w 0x36005800900de 0x1b41f0804706b5 0x1d140378003016a 0x1d042b68337001a)) (q (w 0x2c0bf8009023a 0x139c135400d8006 0x1cdc4bb870506fa 0x3e00184b3002e) (w 0x5c39b837d1371 0x34007874507ee 0x47400f87410ada 0x2c001817f0012)))) (q (q (q (w 0x118c04580428013 0x2ac02681190b8e 0x2f405a81110542 0x92006c003005e) (w 0x12007c0170e7a 0x6a00ac04f004e 0x29c002809b000e 0x5400985f108da)) (q (w 0x61427182e5024e 0x3c006833d002e 0x2c004817f0a06 0xd6c4d38aba800b) (w 0xf6428d82150e8a 0x9c1f0804b008a 0x2d406881110542 0x4743a0856d0082))) (q (q (w 0xda003c003005e 0x177427c843d0002 0x11b411984b3042a 0xbc08e80410be2) (w 0x230407840018006 0x1d141fb80810552 0x1cf434b85a90002 0x24003801713f2)) (q (w 0x1408e801f0e82 0x6005800302fe 0x2fa003c5f10071 0x36001800b0ee6) (w 0x34007c01910c5 0x2341ad86e109e6 0x15c003874507ee 0x15b402087730e16)))))) (q (q (q (q (w 0xc08e801f0e82 0x24a442f400d8016 0xfdc04686e109ea 0x1a5c38280070e8a) (w 0x419e800d13f2 0x474020801f0e82 0xc004817f000a 0x1614b80018016)) (q (w 0xbc00580a50021 0xb0402f40098002 0x2c0ee817f0302 0xd6c003877a801b) (w 0x15b400880bb07c2 0x34001800b00ae 0x1ddc0208001021e 0x1c2c002817f023a))) (q (q (w 0x36001800b0012 0xd6c3708a87001d 0x1d3c003877b07ee 0x15c006826303f6) (w 0x1ddc2b680090e16 0x47400f80410ee6 0x2c001817f000a 0x1c2402b8766800f)) (q (w 0xa74008811504ae 0x7740bc8905075e 0x47400f80090002 0x2c003817f000a) (w 0x247c3868292801b 0x221443c84e1075e 0x400681dd02f2 0x1408e801f0012)))) (q (q (q (w 0x6005800702fe 0x2c000819d0e09 0x1e0508000800b 0x1a32004c09504dd) (w 0x1c140028061004e 0x400b80cf01b6 0x85c1458008800b 0x40c127809b018a)) (q (w 0x19417d84490052 0xe7c067868d0436 0xc06d8017000a 0x2fa004c0010016) (w 0x4001806509c2 0x237c2d4881c8017 0x274c3a283f70016 0x298427080090e6e))) (q (w 0x15bc39e86970e82 0x1c08e8041000a 0x40018065002e 0x101ba) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h26 h28 h30 h56 h58 h60 h62 h63 h64 h74 h106 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u127 := (R u63 Z3211 63)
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
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z944,Z1813,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R u7 Z304 7),(R u7 Z1145 7),Z2185,Z3854⟩,⟨Z529,Z1355,(R Z2434 u127 127),Z3975⟩,⟨Z775,(R u63 Z1563 63),(R u120 Z2680 120),Z4074⟩⟩,⟨⟨(R u1 Z38 1),Z977,Z1870,Z3390⟩,⟨(R u7 Z342 7),Z1184,(R u60 Z2229 60),Z3908⟩,⟨(R u74 Z583 74),Z1393,(R u57 Z2497 57),Z4001⟩,⟨Z801,(R Z1604 u127 127),(R u101 Z2746 101),Z4107⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1022,Z1958,Z3555⟩,⟨(R u1 Z402 1),(R u120 Z1221 120),(R u106 Z2262 106),Z3928⟩,⟨(R Z702 u110 110),(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z2591 u122 122),(R Z4022 u26 26)⟩,⟨Z865,Z1649,(R u120 Z2895 120),Z865⟩⟩,⟨⟨Z186,(R u54 Z1080 54),(R u120 Z2057 120),Z3699⟩,⟨(R u106 (R u74 Z484 74) 106),(R u121 Z1270 121),(R u62 (R u46 Z2339 46) 62),Z3953⟩,⟨(R u71 Z745 71),Z1534,Z2645,Z4050⟩,⟨Z904,Z1712,(R u121 Z2939 121),Z904⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z950,(R Z1839 u164 164),Z3318⟩,⟨(R u71 Z320 71),(R u71 Z1158 71),(R (R Z2194 u59 59) u171 171),Z3896⟩,⟨Z540,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u46 Z2450 46),Z3983⟩,⟨Z780,(R u63 Z1568 63),Z2689,Z4083⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z994 u28 28) u148 148),(R u101 Z1890 101),Z3449⟩,⟨(R u71 Z361 71),Z1196,(R u60 Z2233 60),Z3913⟩,⟨Z609,Z1425,(R u121 Z2516 121),Z4005⟩,⟨Z805,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u62 (R u54 Z2762 54) 62),Z4117⟩⟩,⟨⟨Z152,(R Z1046 u5 5),(R u37 (R u7 Z1974 7) 37),Z3635⟩,⟨(R u74 (R u65 Z421 65) 74),Z1225,Z2276,Z3940⟩,⟨(R u7 Z713 7),Z1489,Z2601,(R Z4028 u26 26)⟩,⟨Z880,Z1656,(R u120 (R Z2908 u118 118) 120),Z880⟩⟩,⟨⟨Z190,Z1107,(R u57 Z2083 57),Z3749⟩,⟨Z493,(R u121 Z1277 121),Z2383,Z3961⟩,⟨Z754,Z1543,Z2650,Z4055⟩,⟨Z908,(R u106 Z1749 106),(R u121 Z2943 121),Z908⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z961,(R Z1844 u164 164),Z3324⟩,⟨(R u71 Z328 71),(R u71 Z1169 71),Z2217,Z3900⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1374,(R Z2483 u110 110),Z3987⟩,⟨Z790,Z1580,(R u54 (R u37 Z2703 37) 54),Z4089⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1002,(R u101 Z1896 101),Z3500⟩,⟨(R u71 Z366 71),Z1209,(R u60 Z2243 60),Z3918⟩,⟨Z629,Z1432,(R u121 Z2529 121),Z4010⟩,⟨(R u1 Z823 1),Z1634,(R u63 Z2817 63),Z4122⟩⟩,⟨⟨Z158,Z1056,(R u101 (R u71 Z2000 71) 101),Z3661⟩,⟨(R u74 Z472 74),(R u57 Z1248 57),(R u37 Z2294 37),Z3944⟩,⟨(R u7 Z722 7),Z1497,(R (R Z2616 u59 59) u179 179),Z4036⟩,⟨Z892,(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z892⟩⟩,⟨⟨Z285,(R Z1126 u118 118),(R u121 (R u106 Z2100 106) 121),Z3757⟩,⟨Z500,Z1325,(R u63 Z2392 63),Z3965⟩,⟨Z764,Z1554,Z2657,Z4060⟩,⟨Z917,(R u106 Z1758 106),(R u121 Z3041 121),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z969,Z1865,Z3382⟩,⟨Z334,(R u71 Z1175 71),Z2221,(R Z3904 u26 26)⟩,⟨(R u74 Z574 74),Z1389,(R Z2487 u110 110),Z3993⟩,⟨Z797,Z1585,(R u37 Z2716 37),Z4093⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1018,(R u101 (R Z1904 u69 69) 101),Z3524⟩,⟨Z386,(R u120 Z1215 120),Z2254,Z3924⟩,⟨(R Z647 u69 69),(R Z1444 u124 124),(R u54 Z2560 54),(R Z4018 u26 26)⟩,⟨(R u65 Z853 65),Z1639,(R u120 Z2836 120),Z4142⟩⟩,⟨⟨Z179,(R Z1072 u69 69),(R u120 Z2051 120),Z3668⟩,⟨(R u106 (R u74 Z479 74) 106),(R u57 Z1254 57),(R u101 Z2320 101),Z3948⟩,⟨(R u71 Z736 71),Z1528,Z2641,Z4042⟩,⟨Z899,(R u101 (R u65 Z1692 65) 101),(R u121 Z2935 121),Z899⟩⟩,⟨⟨Z293,(R u7 Z1132 7),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3822⟩,⟨Z522,(R Z1336 u122 122),Z2409,Z3970⟩,⟨Z770,Z1558,(R u120 Z2674 120),Z4069⟩,⟨Z924,Z1787,(R (R Z3155 u126 126) u127 127),Z924⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z945,Z1814,(R u120 Z3310 120)⟩,⟨(R u7 Z305 7),(R u7 Z1146 7),Z2188,Z3866⟩,⟨Z531,Z1358,Z2435,Z3980⟩,⟨Z776,Z1564,Z2683,Z4079⟩⟩,⟨⟨(R u1 Z39 1),Z980,(R u37 Z1885 37),Z3424⟩,⟨(R u7 Z343 7),Z1187,Z2230,Z3909⟩,⟨(R u74 Z587 74),Z1421,(R u57 Z2499 57),Z4002⟩,⟨Z802,(R Z1605 u127 127),(R Z2748 u118 118),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1023,(R u37 (R u7 Z1962 7) 37),Z3613⟩,⟨(R u1 Z405 1),Z1222,(R u106 Z2264 106),Z3929⟩,⟨Z705,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z2592 u118 118) u122 122),(R Z4024 u26 26)⟩,⟨Z868,Z1653,(R u120 Z2902 120),Z868⟩⟩,⟨⟨Z187,(R u54 Z1089 54),Z2059,Z3701⟩,⟨(R u106 (R u74 Z485 74) 106),(R u121 Z1271 121),(R u62 (R u46 Z2345 46) 62),Z3954⟩,⟨(R u71 Z746 71),Z1537,Z2646,Z4051⟩,⟨Z905,Z1728,(R u121 Z2940 121),Z905⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z952,(R Z1841 u164 164),Z3319⟩,⟨(R u71 Z321 71),(R u71 Z1161 71),(R (R Z2195 u59 59) u171 171),Z3897⟩,⟨Z541,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2460 u64 64) u176 176),Z3984⟩,⟨Z782,(R u63 Z1569 63),(R u120 Z2692 120),Z4084⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z995 u28 28) u148 148),(R u101 Z1891 101),Z3469⟩,⟨(R u71 Z362 71),Z1199,(R u60 Z2240 60),Z3914⟩,⟨Z618,Z1426,(R u121 Z2519 121),Z4006⟩,⟨Z811,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u62 (R u54 Z2771 54) 62),Z4118⟩⟩,⟨⟨Z155,Z1050,(R u101 (R u71 Z1988 71) 101),Z3644⟩,⟨(R u65 Z424 65),(R u120 Z1226 120),(R u46 (R u37 Z2278 37) 46),Z3941⟩,⟨(R u7 Z714 7),Z1494,Z2606,(R Z4029 u26 26)⟩,⟨(R Z885 u26 26),Z1657,(R u120 (R Z2909 u118 118) 120),(R Z885 u26 26)⟩⟩,⟨⟨Z191,Z1123,(R Z2086 u42 42),Z3752⟩,⟨Z496,(R u121 Z1279 121),(R u63 Z2385 63),(R Z3962 u26 26)⟩,⟨Z758,(R Z1550 u126 126),Z2651,Z4057⟩,⟨Z910,(R u106 Z1752 106),(R (R u121 Z2945 121) u122 122),Z910⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z964,Z1845,Z3327⟩,⟨(R u71 Z330 71),(R u71 Z1171 71),Z2218,Z3901⟩,⟨(R (R Z571 u28 28) u140 140),Z1378,(R Z2484 u110 110),Z3989⟩,⟨Z791,Z1581,(R u54 (R u37 Z2706 37) 54),Z4090⟩⟩,⟨⟨(R u65 Z71 65),Z1005,(R u101 Z1898 101),Z3505⟩,⟨(R u71 Z367 71),Z1210,(R u106 Z2250 106),Z3919⟩,⟨Z635,Z1434,(R u121 Z2532 121),Z4011⟩,⟨(R u65 Z840 65),Z1635,(R u63 Z2824 63),Z4123⟩⟩,⟨⟨Z159,Z1058,Z2011,Z3663⟩,⟨(R u106 (R u74 Z473 74) 106),(R u57 Z1250 57),(R u101 Z2313 101),Z3945⟩,⟨(R u7 Z723 7),Z1498,(R (R Z2618 u59 59) u179 179),Z4037⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z894⟩⟩,⟨⟨Z287,(R Z1127 u118 118),(R u121 Z2106 121),Z3774⟩,⟨Z503,(R u74 Z1326 74),(R u63 Z2394 63),Z3966⟩,⟨Z765,Z1555,(R u60 Z2661 60),Z4065⟩,⟨Z919,Z1761,(R (R Z3050 u124 124) u127 127),Z919⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z970,Z1867,Z3384⟩,⟨(R u7 Z339 7),Z1177,Z2222,Z3905⟩,⟨Z577,Z1390,Z2488,Z3994⟩,⟨Z798,Z1590,(R u101 Z2740 101),Z4094⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1019,(R u101 Z1932 101),Z3545⟩,⟨Z387,(R u120 Z1217 120),Z2256,Z3925⟩,⟨Z652,(R Z1445 u124 124),(R (R Z2565 u58 58) u178 178),(R Z4019 u26 26)⟩,⟨(R u65 Z856 65),Z1641,(R u120 Z2839 120),Z4147⟩⟩,⟨⟨Z181,(R Z1073 u69 69),(R u120 Z2054 120),Z3670⟩,⟨(R u106 (R u74 Z481 74) 106),(R Z1256 u26 26),(R u101 Z2322 101),Z3949⟩,⟨(R u71 Z739 71),Z1529,Z2642,Z4043⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R u121 Z2936 121),Z901⟩⟩,⟨⟨(R Z295 u69 69),(R u7 Z1135 7),Z2170,Z3823⟩,⟨Z523,Z1341,Z2412,Z3972⟩,⟨Z771,Z1559,Z2676,Z4071⟩,⟨Z926,Z1788,(R u63 Z3231 63),Z926⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z947,Z1817,(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1148 7),(R (R Z2191 u59 59) u171 171),Z3868⟩,⟨Z535,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u46 Z2437 46),(R Z3981 u26 26)⟩,⟨Z777,Z1565,(R u120 Z2685 120),Z4080⟩⟩,⟨⟨(R u1 Z45 1),Z982,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3427⟩,⟨(R u7 Z344 7),Z1193,(R u60 Z2231 60),Z3910⟩,⟨Z597,Z1422,(R u57 Z2503 57),Z4003⟩,⟨Z803,Z1606,(R u62 (R u54 Z2758 54) 62),Z4109⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1028,(R u37 (R u7 Z1971 7) 37),Z3632⟩,⟨(R (R Z410 u10 10) u137 137),(R u120 Z1223 120),Z2267,Z3930⟩,⟨(R u7 Z707 7),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z2593 u118 118) u122 122),(R Z4026 u26 26)⟩,⟨Z876,Z1654,(R u120 (R Z2906 u118 118) 120),Z876⟩⟩,⟨⟨Z188,Z1103,(R u57 Z2076 57),Z3703⟩,⟨(R u106 (R u74 Z486 74) 106),(R u121 Z1274 121),(R u46 (R (R Z2351 u38 38) u42 42) 46),Z3955⟩,⟨(R u71 Z748 71),Z1538,Z2647,Z4052⟩,⟨Z906,(R (R Z1734 u38 38) u42 42),(R u121 Z2941 121),Z906⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z954,(R Z1842 u164 164),Z3321⟩,⟨(R u71 Z322 71),(R u71 Z1163 71),Z2201,Z3898⟩,⟨Z546,Z1372,Z2470,Z3985⟩,⟨Z787,(R u63 Z1571 63),(R Z2697 u124 124),Z4087⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z996 u28 28) u148 148),(R u101 Z1892 101),Z3488⟩,⟨(R u71 Z364 71),(R Z1205 u56 56),Z2241,Z3915⟩,⟨(R Z621 u5 5),Z1428,(R u121 Z2523 121),Z4007⟩,⟨(R u1 Z814 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4119⟩⟩,⟨⟨Z156,Z1051,(R u101 (R u71 Z1997 71) 101),Z3645⟩,⟨(R u74 Z469 74),(R u120 Z1227 120),(R u46 (R u37 Z2281 37) 46),(R Z3942 u26 26)⟩,⟨(R u7 Z716 7),Z1495,Z2613,Z4034⟩,⟨(R Z889 u26 26),Z1658,(R u120 Z2910 120),(R Z889 u26 26)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z1124 u118 118),(R u121 (R u106 Z2093 106) 121),Z3754⟩,⟨Z497,(R u121 Z1280 121),(R u63 Z2388 63),Z3963⟩,⟨Z759,(R Z1551 u126 126),(R u60 Z2655 60),Z4058⟩,⟨Z911,(R u106 Z1753 106),(R u121 Z3039 121),Z911⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z966,Z1847,Z3328⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),Z2219,Z3902⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1384,(R Z2485 u110 110),Z3991⟩,⟨Z794,Z1582,(R u54 (R u37 Z2710 37) 54),Z4091⟩⟩,⟨⟨Z88,Z1009,(R u101 Z1899 101),Z3506⟩,⟨(R u71 Z368 71),(R u120 Z1212 120),(R u106 Z2251 106),Z3920⟩,⟨Z641,Z1437,Z2537,Z4012⟩,⟨(R u65 Z843 65),Z1636,(R Z2829 u56 56),Z4140⟩⟩,⟨⟨Z160,Z1060,Z2029,Z3665⟩,⟨(R u106 (R u74 Z476 74) 106),(R u57 Z1251 57),(R u101 Z2316 101),Z3946⟩,⟨(R Z728 u143 143),Z1499,(R (R Z2619 u59 59) u179 179),Z4038⟩,⟨Z895,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),Z895⟩⟩,⟨⟨Z289,(R Z1128 u118 118),(R u106 (R u74 Z2152 74) 106),Z3810⟩,⟨Z514,(R u74 Z1328 74),(R u63 Z2401 63),Z3967⟩,⟨Z768,Z1556,(R u60 Z2662 60),Z4066⟩,⟨Z921,Z1765,(R u121 Z3149 121),Z921⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z973,Z1868,Z3385⟩,⟨(R u7 Z340 7),Z1182,Z2223,Z3906⟩,⟨Z579,Z1391,(R u57 Z2490 57),(R Z3999 u26 26)⟩,⟨Z799,Z1591,(R u101 Z2742 101),Z4104⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1020,(R u101 Z1938 101),Z3546⟩,⟨(R u1 Z398 1),Z1219,Z2258,Z3926⟩,⟨(R u46 Z656 46),(R Z1446 u124 124),(R (R Z2588 u118 118) u122 122),(R Z4020 u26 26)⟩,⟨Z859,Z1646,(R Z2858 u127 127),Z4148⟩⟩,⟨⟨Z182,(R Z1075 u69 69),Z2055,Z3689⟩,⟨(R u106 (R u74 Z482 74) 106),(R u121 Z1265 121),(R Z2325 u110 110),Z3950⟩,⟨(R u71 Z740 71),Z1531,Z2643,Z4044⟩,⟨Z902,(R u101 (R u65 Z1703 65) 101),(R u121 Z2937 121),Z902⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1137 7),Z2177,Z3824⟩,⟨Z525,Z1352,Z2415,Z3973⟩,⟨Z772,(R u63 Z1560 63),Z2677,Z4072⟩,⟨Z938,Z1791,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z938⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z948,Z1818,Z3317⟩,⟨(R u71 Z319 71),(R u7 Z1149 7),(R (R Z2193 u59 59) u171 171),Z3895⟩,⟨Z538,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u46 Z2439 46),Z3982⟩,⟨Z778,(R u63 Z1566 63),(R u120 Z2686 120),Z4082⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z992 u28 28) u148 148),(R u101 Z1889 101),Z3430⟩,⟨(R Z360 u136 136),Z1194,Z2232,Z3912⟩,⟨Z605,Z1423,Z2511,Z4004⟩,⟨Z804,Z1614,(R u54 Z2760 54),Z4116⟩⟩,⟨⟨Z141,Z1032,(R u37 (R u7 Z1973 7) 37),Z3633⟩,⟨(R u74 (R u65 Z415 65) 74),(R u120 Z1224 120),(R Z2274 u124 124),Z3939⟩,⟨(R u7 Z710 7),Z1477,Z2594,(R Z4027 u26 26)⟩,⟨Z877,Z1655,(R u120 (R Z2907 u118 118) 120),Z877⟩⟩,⟨⟨Z189,Z1104,(R u57 Z2080 57),Z3746⟩,⟨(R u74 Z487 74),(R u121 Z1276 121),Z2382,Z3960⟩,⟨(R u71 Z749 71),Z1540,(R u60 Z2649 60),Z4053⟩,⟨Z907,(R (R Z1737 u38 38) u42 42),(R u121 Z2942 121),Z907⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z958,(R Z1843 u164 164),Z3322⟩,⟨(R u71 Z327 71),(R u71 Z1167 71),Z2214,Z3899⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1373,(R Z2482 u110 110),Z3986⟩,⟨Z788,(R u63 Z1572 63),Z2700,Z4088⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z999,(R u101 Z1895 101),Z3496⟩,⟨(R u71 Z365 71),(R Z1206 u56 56),(R u60 Z2242 60),Z3916⟩,⟨Z628,Z1431,(R u121 Z2525 121),Z4009⟩,⟨(R u1 Z819 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2806,Z4121⟩⟩,⟨⟨Z157,Z1054,(R u101 (R u71 Z1999 71) 101),Z3651⟩,⟨(R u106 (R u74 Z470 74) 106),(R u120 Z1228 120),(R u46 (R u37 Z2285 37) 46),Z3943⟩,⟨(R u7 Z720 7),Z1496,(R (R Z2615 u59 59) u179 179),Z4035⟩,⟨Z891,Z1659,(R u120 (R Z2911 u118 118) 120),Z891⟩⟩,⟨⟨Z284,(R Z1125 u118 118),(R u121 (R u106 Z2096 106) 121),Z3756⟩,⟨Z499,(R u74 Z1320 74),Z2389,Z3964⟩,⟨Z761,Z1553,(R u60 Z2656 60),Z4059⟩,⟨Z913,(R u106 Z1755 106),(R u121 Z3040 121),Z913⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z968,Z1848,Z3372⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),Z2220,(R Z3903 u26 26)⟩,⟨(R u74 Z573 74),Z1388,Z2486,Z3992⟩,⟨Z796,Z1584,(R u37 Z2712 37),Z4092⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1017,(R u101 Z1901 101),Z3519⟩,⟨(R u71 Z370 71),Z1213,(R u106 Z2253 106),Z3923⟩,⟨Z644,(R Z1443 u124 124),Z2541,(R Z4017 u26 26)⟩,⟨(R u65 Z849 65),Z1638,(R u120 Z2833 120),Z4141⟩⟩,⟨⟨Z161,Z1067,(R (R Z2035 u38 38) u56 56),Z3666⟩,⟨(R u74 Z478 74),(R u57 Z1253 57),(R u101 Z2317 101),Z3947⟩,⟨(R u71 Z733 71),Z1527,Z2630,Z4040⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z897⟩⟩,⟨⟨Z290,Z1129,(R u106 (R u74 Z2158 74) 106),Z3820⟩,⟨Z519,(R u74 Z1331 74),Z2404,Z3968⟩,⟨Z769,(R u63 Z1557 63),(R u60 Z2667 60),Z4067⟩,⟨Z922,Z1773,(R u121 Z3150 121),Z922⟩⟩⟩,⟨⟨⟨Z35,Z976,Z1869,Z3388⟩,⟨(R u7 Z341 7),Z1183,Z2228,Z3907⟩,⟨Z581,Z1392,(R u57 Z2493 57),Z4000⟩,⟨Z800,(R Z1603 u127 127),(R u101 Z2745 101),Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1021,(R (R Z1957 u110 110) u118 118),Z3550⟩,⟨(R u1 Z401 1),Z1220,(R u106 Z2260 106),Z3927⟩,⟨Z680,Z1447,(R (R Z2589 u118 118) u122 122),(R Z4021 u26 26)⟩,⟨Z864,Z1647,(R u120 Z2891 120),Z4153⟩⟩,⟨⟨Z184,Z1076,(R u120 Z2056 120),Z3690⟩,⟨(R u74 Z483 74),(R u121 Z1268 121),(R u62 (R u46 Z2332 46) 62),Z3952⟩,⟨(R u71 Z742 71),Z1532,Z2644,Z4045⟩,⟨Z903,(R u101 (R u65 Z1704 65) 101),(R u121 Z2938 121),Z903⟩⟩,⟨⟨(R Z298 u69 69),(R u7 Z1139 7),Z2183,Z3825⟩,⟨Z526,Z1353,(R Z2432 u127 127),Z3974⟩,⟨Z774,(R u63 Z1562 63),(R u120 Z2679 120),Z4073⟩,⟨Z940,Z1799,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
