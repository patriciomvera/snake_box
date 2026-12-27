import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2264373 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 4899512325) (lf 2105561)) (node (node (lf 385041) (lf 139650862661696) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 123159329751244) (lf 3293455)) (node (lf 1237015) (lf 106114751733905) (lf 761933) (lf 3375433)) (node (lf 121508719730837) (lf 69823350956091) (lf 130857387475110) (lf 3539315))) (node (node (node (lf 1409392645) (lf 11274838056) (lf 1409392645) (lf 1409392645)) (lf 95119098552453) (lf 99135754527527676485877828) (lf 3113052)) (node (node (lf 3288473613) (lf 15033172040) (lf 3288473613) (lf 3288473613)) (lf 130304007577765) (lf 1531272257321074708) (lf 3244321)) (node (lf 118209782145171) (lf 169328549068820) (lf 140202833862875) (lf 3391829)) (node (lf 12819112095) (lf 106115691405487) (lf 7181459499) (lf 3441023))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 6241787981) (lf 140203706269886)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 7449468967) (lf 999917878962077846) (lf 3457325)) (node (lf 88520954929301) (lf 104465886920854) (lf 12986944727638820388896) (lf 3318163)) (node (lf 53330676293661) (lf 9371810785588751483038) (lf 110621361574202983892762670) (lf 12885426183))) (node (node (node (lf 84122371432581) (lf 13087752250) (lf 84122371432581) (lf 84122371432581)) (lf 89464347826477860678582280) (lf 778319) (lf 3416479)) (node (lf 1946329107) (lf 35737416605737) (lf 6376087579) (lf 3391803)) (node (lf 10404369013426501156891) (lf 104466222637210) (lf 195720049868836) (lf 3457383)) (node (lf 123705863938201) (lf 141300197630113) (lf 974899) (lf 17046757502)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 2751766563) (lf 112163408068740) (lf 1040507)) (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 679955) (lf 3227927)) (node (lf 47832447000599) (lf 483379) (lf 123709890863261) (lf 3490121)) (node (lf 8117414157133615939724) (lf 69823350956079) (lf 7047274537) (lf 3187075))) (node (node (node (lf 4630683653) (lf 13892911144) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 1695949) (lf 14093884496544902529118)) (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 8707655931444491223180) (lf 103367511432038939215151174) (lf 3309863)) (node (lf 1253401) (lf 65425170161703) (lf 140202699612375) (lf 3539285)) (node (lf 14966579355) (lf 106115691372703) (lf 130857723322538) (lf 10200743943))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (lf 127005338427555) (lf 14027432133) (lf 17248821441)) (node (lf 1812111379) (lf 16040468655) (lf 5973401673) (lf 3391797)) (node (lf 119307280507017) (lf 35737953558569) (lf 9445746397716005191840) (lf 3440993)) (node (lf 53330676293649) (lf 35738356228145) (lf 1144045712696983758) (lf 589831))) (node (node (node (lf 684626317392527492) (lf 117660227125306) (lf 684626317392527492) (lf 684626317392527492)) (lf 128104984289447) (lf 1827023) (lf 3547567)) (node (lf 1677893637) (lf 3288702993) (lf 14967070875) (lf 3309887)) (node (lf 102814874558611) (lf 106115557187757) (lf 1892455) (lf 3285391)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 811091) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 3020234789) (lf 98531217785703672605851654) (lf 8523833451)) (node (node (lf 1302663) (lf 15033983072) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 6241804309) (lf 3424537)) (node (lf 84023517438318590189256710) (lf 3959840803) (lf 1826911) (lf 3260747)) (node (lf 2214846487) (lf 69823216705591) (lf 860233) (lf 3416479))) (node (node (node (lf 10000375941) (lf 139649252048936) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 1794255) (lf 14093884494345342271550)) (node (node (lf 9731940489) (lf 15436734566) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 103367511432038939215052822) (lf 3457321)) (node (lf 18143619751945) (lf 93696104730989123407757334) (lf 9371950412022486253726) (lf 3473751)) (node (lf 1318945) (lf 105015911309487) (lf 1957999) (lf 11274616839))) (node (node (node (lf 1122313) (lf 12214460470) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 14832738501) (lf 3195139)) (node (lf 10134659219) (lf 12819226791) (lf 6510288969) (lf 3522869)) (node (lf 972861642219094152) (lf 3825541145) (lf 843875) (lf 3391845)) (node (lf 88521357631641) (lf 1441187619047669808) (lf 202317522337872) (lf 1695879))) (node (node (node (lf 86321394720901) (lf 12885450816) (lf 86321394720901) (lf 86321394720901)) (lf 1044931881915957412) (lf 5436448841) (lf 3195149)) (node (lf 237589) (lf 4362477585) (lf 6510321755) (lf 3408193)) (node (lf 981886983952621714) (lf 105565801365676) (lf 108203214755541699262988326) (lf 3441009)) (node (lf 8264866511433774596240) (lf 581699) (lf 8523800679) (lf 13087473688)))) (node (node (node (node (lf 872488965) (lf 94569274638376) (lf 872488965) (lf 872488965)) (lf 3020201989) (lf 44535120453701) (lf 3113082)) (node (node (lf 927837191354318982) (lf 17047249022) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318390292645) (lf 5973254165) (lf 3244315)) (node (lf 100615985504407) (lf 169328549183524) (lf 53332690001951) (lf 3211601)) (node (lf 4228112407) (lf 69823216672799) (lf 15638257833) (lf 3539325))) (node (node (node (lf 13221666949) (lf 11543273516) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 1925339) (lf 140754603065566)) (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 122609976533143) (lf 3309867)) (node (lf 84628054144109948558278664) (lf 12752183462) (lf 53332690018337) (lf 3490139)) (node (lf 53330676293663) (lf 140200551866527) (lf 7449927727) (lf 12214255623))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 8707854109071898083468) (lf 3285391)) (node (lf 1220629) (lf 1450033) (lf 15101272279) (lf 3473719)) (node (lf 32437673631771) (lf 11585104751532957909018) (lf 7047241797) (lf 3539301)) (node (lf 123705863954585) (lf 106115691421873) (lf 202317119488048) (lf 15033491552))) (node (node (node (lf 95118293049477) (lf 13893107776) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 5436416017) (lf 3162383)) (node (lf 85772108734610) (lf 106114751783081) (lf 794717) (lf 3522881)) (node (lf 10478164982626875768844) (lf 1564735) (lf 130857454854342) (lf 3359091)) (node (lf 2886000675) (lf 1630403) (lf 7986798647) (lf 117657945423896))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 93469629776035) (lf 630853) (lf 1908953)) (node (node (lf 385055) (lf 589891) (lf 385055) (lf 385055)) (lf 10994736881380318601250) (lf 114912791199888) (lf 3326223)) (node (lf 30238247673875) (lf 797232803100295312) (lf 761885) (lf 3408201)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 1908841) (lf 3228023))) (node (node (node (lf 2483134469) (lf 13087604776) (lf 2483134469) (lf 2483134469)) (lf 94569275629730) (lf 99135754527523827993837576) (lf 2089087)) (node (node (lf 5435957261) (lf 15435874376) (lf 5435957261) (lf 5435957261)) (lf 130303739076749) (lf 1531274456344330260) (lf 3277089)) (node (lf 118209782210711) (lf 1499191) (lf 140202833862871) (lf 3424597)) (node (lf 14966595743) (lf 106115691405471) (lf 13355992209000575549482) (lf 3473791))) (node (node (node (lf 188423) (lf 126455380754476) (lf 188423) (lf 188423)) (lf 100617059377319) (lf 5436448781) (lf 17249067233)) (node (lf 7674638256168252833928) (lf 7449600047) (lf 122060220711062) (lf 3522861)) (node (lf 119307280507029) (lf 4362543159) (lf 123710025179297) (lf 3342687)) (node (lf 35736342700049) (lf 9371810785588483047582) (lf 140203773485287) (lf 12886007872))) (node (node (node (lf 92918464454789) (lf 12482838586) (lf 92918464454789) (lf 92918464454789)) (lf 89464347826477860678565896) (lf 909391) (lf 3449251)) (node (lf 172051) (lf 26941055115281) (lf 104576584825608357357961242) (lf 3440955)) (node (lf 10404369013426501148690) (lf 855787295844155546) (lf 1603338648525766692) (lf 3506535)) (node (lf 106113677893777) (lf 869299194305052832) (lf 1007715) (lf 85772107743256)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 3020202019) (lf 1630279) (lf 1007723)) (node (node (lf 1302673) (lf 14362001475) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 6107619411) (lf 3277079)) (node (lf 47832446984211) (lf 417827) (lf 123160135155916) (lf 3162443)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 7047274569) (lf 3219847))) (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 1679555) (lf 14093884496544902529086)) (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 8707709976289488486540) (lf 103366625961301253300994070) (lf 3375401)) (node (lf 18143619768341) (lf 93696104730989123407855654) (lf 140202699579551) (lf 3359063)) (node (lf 12819095703) (lf 140200686117047) (lf 15906717900) (lf 10201653272))) (node (node (node (lf 1237127) (lf 12214362166) (lf 1237127) (lf 1237127)) (lf 127005875298467) (lf 14832771277) (lf 141304291655872)) (node (lf 3422724115) (lf 11745452199) (lf 5973401625) (lf 3424565)) (node (lf 720660063086346376) (lf 31339772715033) (lf 9445746397716005126304) (lf 3490145)) (node (lf 87045020344130017658339344) (lf 35738356228129) (lf 1076488969238724782) (lf 1105992))) (node (node (node (lf 756683911430455428) (lf 123157785346106) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104447385737) (lf 1958095) (lf 3178761)) (node (lf 1677893637) (lf 35737416572945) (lf 122060556427418) (lf 3326271)) (node (lf 120409073885339) (lf 106115557187741) (lf 61029808365607) (lf 3309935)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 811059) (lf 102264782405656)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 2751766533) (lf 98531217821735768159698950) (lf 8523833403)) (node (node (lf 1433735) (lf 15435874371) (lf 1433735) (lf 1433735)) (lf 1351106279510458404) (lf 5570600981) (lf 3490073)) (node (lf 87421443301523) (lf 3825623061) (lf 53332690034775) (lf 3293515)) (node (lf 4228128799) (lf 69823216705583) (lf 860201) (lf 3441021))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 1925327) (lf 141304358887615)) (node (node (lf 10805715085) (lf 17046683727) (lf 10805715085) (lf 10805715085)) (lf 3288719403) (lf 103367511432038389123694614) (lf 3522857)) (node (lf 31337759285257) (lf 93696104730988573316399126) (lf 1843297) (lf 3490135)) (node (lf 18144022470681) (lf 105015911309471) (lf 7449960551) (lf 11275395112))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 8486322024707362447494) (lf 15906480325) (lf 3227907)) (node (lf 10403094675) (lf 16040452263) (lf 6510288921) (lf 3359031)) (node (lf 972865490711134344) (lf 35737953443865) (lf 876643) (lf 3424613)) (node (lf 106113677910173) (lf 1441187619047669792) (lf 202317522337840) (lf 14362001415))) (node (node (node (lf 95117487743109) (lf 13087801408) (lf 95117487743109) (lf 95117487743109)) (lf 1044928033423917192) (lf 6510223437) (lf 3244301)) (node (lf 172037) (lf 91880723694654925561987088) (lf 761947) (lf 3440961)) (node (lf 1286173) (lf 105565801365660) (lf 131407277777095) (lf 3457393)) (node (lf 1335331) (lf 680003) (lf 8523800663) (lf 10201137176)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 368677) (lf 57729796874311) (lf 25502367836)) (node (node (lf 1187857) (lf 647240) (lf 1187857) (lf 1187857)) (lf 97318390292621) (lf 6241689621) (lf 3277083)) (node (lf 118208171548823) (lf 169328549183508) (lf 69825498701855) (lf 3244369)) (node (lf 6375596055) (lf 96111964126363120197550110) (lf 15638249640) (lf 3359103))) (node (node (node (lf 13221798021) (lf 11543314476) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 140754603065534)) (node (node (lf 11879456905) (lf 139652339056726) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 122060287959238) (lf 3375405)) (node (lf 84628054252200188107210772) (lf 12752183446) (lf 12986944728738600517712) (lf 3162463)) (node (lf 35736342732825) (lf 140200551833775) (lf 8523735087) (lf 12214919222))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 1695823) (lf 3293443)) (node (lf 15944596496403) (lf 35737416622121) (lf 123709622509721) (lf 3506487)) (node (lf 32437539397651) (lf 105015911211163) (lf 6644342821) (lf 3359079)) (node (lf 123708011454623) (lf 141300197744829) (lf 1007735) (lf 15435874311))) (node (node (node (lf 112711552966797) (lf 117660629778496) (lf 112711552966797) (lf 112711552966797)) (lf 32438747504683) (lf 6510223377) (lf 3211535)) (node (lf 83572884127876) (lf 106114751766697) (lf 6510321693) (lf 3547567)) (node (lf 88521223397517) (lf 35738356244535) (lf 130857454854310) (lf 3391859)) (node (lf 6644129827) (lf 1613893) (lf 7986667575) (lf 123155503644696))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 565253) (lf 17248887001)) (node (node (lf 647215) (lf 1597512) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 712787) (lf 3358995)) (node (lf 47830433718291) (lf 864788446912512144) (lf 6241755165) (lf 3424585)) (node (lf 8117288054694580748428) (lf 35738356211743) (lf 860263) (lf 3252619))) (node (node (node (lf 4630618117) (lf 11274879016) (lf 4630618117) (lf 4630618117)) (lf 94569074278532) (lf 99135754527527676485861384) (lf 69827243663455)) (node (node (lf 2214731785) (lf 17046683720) (lf 2214731785) (lf 2214731785)) (lf 6936768500368374268044) (lf 1531274456746983444) (lf 3211559)) (node (lf 7895918115861830975622) (lf 34638441930791) (lf 123710025162911) (lf 3473749)) (node (lf 10671579287) (lf 140200686117051) (lf 16040960235) (lf 3506559))) (node (node (node (lf 319495) (lf 139649520484396) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 6241755205) (lf 17249067201)) (node (lf 1204243) (lf 11879702695) (lf 1777753) (lf 3178801)) (node (lf 88520954929289) (lf 3825655849) (lf 9445746397716005191888) (lf 3375457)) (node (lf 53328528744465) (lf 9371806279240076607646) (lf 140203773485231) (lf 1105987))) (node (node (node (lf 92919001325701) (lf 12482895930) (lf 92919001325701) (lf 92919001325701)) (lf 92919941079177) (lf 1712335) (lf 3482023)) (node (lf 1946361877) (lf 3288703017) (lf 14967087323) (lf 3522875)) (node (lf 87421711769747) (lf 103366643761306) (lf 195719646969892) (lf 3539303)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 1007699) (lf 92369177608216)))) (node (node (node (node (lf 1335431) (lf 10469572636) (lf 1335431) (lf 1335431)) (lf 303139) (lf 56630687899719) (lf 1007707)) (node (node (lf 1433745) (lf 14362894422) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 5839151123) (lf 3375385)) (node (lf 47832447049751) (lf 417811) (lf 1008927827197264028) (lf 3195211)) (node (lf 1302559) (lf 34638576148527) (lf 7047274537) (lf 3375485))) (node (node (node (lf 10000343173) (lf 123156577386536) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 1794253) (lf 14093884496544902398014)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 8707709974640019669132) (lf 103367511432038939215151126) (lf 3408169)) (node (lf 13745439023113) (lf 93696104730989123407855638) (lf 8265145767599913156766) (lf 3408215)) (node (lf 14966579351) (lf 140200686117039) (lf 15906717868) (lf 10469212167))) (node (node (node (lf 1368199) (lf 13087719478) (lf 1368199) (lf 1368199)) (lf 127005875364007) (lf 15906513101) (lf 3162371)) (node (lf 1812127763) (lf 12819226795) (lf 53332287348809) (lf 3473717)) (node (lf 7969714099905612644488) (lf 4362543145) (lf 9445746397715736690848) (lf 3514795)) (node (lf 87046200935750735069642768) (lf 35738356162593) (lf 1144045712696787118) (lf 1695751))) (node (node (node (lf 9887797112474236461060) (lf 126456320278586) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 128104984289417) (lf 1712209) (lf 3227913)) (node (lf 204821) (lf 4362477609) (lf 1810525) (lf 3350935)) (node (lf 102815008776339) (lf 103916399599773) (lf 108203214782563847118798918) (lf 3375473)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 679987) (lf 105563317338136)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 335909) (lf 963883583311200390) (lf 8255266875)) (node (node (lf 1433759) (lf 15436636262) (lf 1433759) (lf 1433759)) (lf 1351106279510458380) (lf 6241853509) (lf 3522841)) (node (lf 100615582834835) (lf 3422855189) (lf 69825498701915) (lf 3342667)) (node (lf 6375612447) (lf 69823216705567) (lf 7047028777) (lf 3473789))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1794243) (lf 141304358756543)) (node (node (lf 11879456909) (lf 17047347326) (lf 11879456909) (lf 11879456909)) (lf 3288719399) (lf 122610110881943) (lf 3195179)) (node (lf 48930482233353) (lf 105015642742935) (lf 53332690051153) (lf 3539287)) (node (lf 35736342749213) (lf 140200551866551) (lf 8523735147) (lf 11543085063))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 15906611405) (lf 3252619)) (node (lf 10403111059) (lf 16040583343) (lf 5973286937) (lf 3408183)) (node (lf 972865490711117960) (lf 1531963) (lf 811043) (lf 3457381)) (node (lf 123705863954589) (lf 11806208975238511067168) (lf 202317522141232) (lf 14362402902))) (node (node (node (lf 95118293082253) (lf 12885491776) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881915957384) (lf 6510223433) (lf 3293453)) (node (lf 86321931657363) (lf 97318524526761) (lf 6241869853) (lf 3473729)) (node (lf 51129505521685) (lf 103916332482716) (lf 131407277777063) (lf 3482023)) (node (lf 2617548835) (lf 811075) (lf 8523800631) (lf 10201194520)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 303109) (lf 57729796874309) (lf 25502367836)) (node (node (lf 1140957193) (lf 1695816) (lf 1140957193) (lf 1140957193)) (lf 103915460059301) (lf 1531274456747098180) (lf 3522845)) (node (lf 118209782161559) (lf 1387139474911428628) (lf 69825364418591) (lf 3342673)) (node (lf 6375858207) (lf 96114251522628260181950494) (lf 1925227) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 13892943916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 1679437) (lf 140754602934462)) (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 122060287959190) (lf 3391789)) (node (lf 84628054252196339615170568) (lf 12282282134) (lf 12986944728738600517664) (lf 3211615)) (node (lf 53328528777241) (lf 140200551833759) (lf 69826438324327) (lf 12482723847))) (node (node (node (lf 79790579942186610048679940) (lf 105565599039546) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 89464347826477860678582308) (lf 663631) (lf 3326211)) (node (lf 1677893651) (lf 3288719401) (lf 14564384921) (lf 3522871)) (node (lf 50031738724379) (lf 855787295844155546) (lf 7046996005) (lf 3408231)) (node (lf 88521223381137) (lf 141300197744817) (lf 974947) (lf 15436144742))) (node (node (node (lf 139271) (lf 123158187999296) (lf 139271) (lf 139271)) (lf 32438613270563) (lf 101553310987325458780586000) (lf 3244303)) (node (lf 85771907383428) (lf 97318390276241) (lf 6510321741) (lf 3227975)) (node (lf 121506840682651) (lf 35738356244527) (lf 127558852591782) (lf 3424627)) (node (lf 11208532131) (lf 5167980613) (lf 13798732086115580952630) (lf 126454038577176))))) (node (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 13691822274) (lf 17181769944)) (node (node (lf 9961593105864873607174) (lf 1695811) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 745555) (lf 3211543)) (node (lf 30238650343447) (lf 450611) (lf 123709890977949) (lf 3457353)) (node (lf 8117414157133615939732) (lf 69823350956087) (lf 7047274569) (lf 3449251))) (node (node (node (lf 2483200005) (lf 11274936360) (lf 2483200005) (lf 2483200005)) (lf 94569275629700) (lf 12175328519692063703106) (lf 69826438225983)) (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488486564) (lf 1761367) (lf 3227943)) (node (lf 7896026205551422750854) (lf 31339772698647) (lf 140202833862815) (lf 3490133)) (node (lf 12819095707) (lf 106115691372719) (lf 16040943787) (lf 3539327))) (node (node (node (lf 581639) (lf 102266795671606) (lf 581639) (lf 581639)) (lf 127005875314855) (lf 5167947789) (lf 141304358772929)) (node (lf 1543675923) (lf 12819243183) (lf 6510288983) (lf 3375413)) (node (lf 119307817394327) (lf 3825655833) (lf 8302034753247350751392) (lf 3408225)) (node (lf 53330676293657) (lf 1581121) (lf 140203773452463) (lf 1597575))) (node (node (node (lf 92919001391241) (lf 13893058618) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 1695943) (lf 3514795)) (node (lf 1946361877) (lf 4362477613) (lf 14832853147) (lf 3277119)) (node (lf 102815008792731) (lf 104466155389082) (lf 195720049623076) (lf 3359083)) (node (lf 123708011454621) (lf 1153027620231151776) (lf 1007667) (lf 94568200896536)))) (node (node (node (node (lf 1335443) (lf 13892812828) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 98530627489893313900199942) (lf 1007675)) (node (node (lf 1695889) (lf 15033172035) (lf 1695889) (lf 1695889)) (lf 1053944579064422562) (lf 6241804357) (lf 3408153)) (node (lf 84022336846697872777953286) (lf 3959873587) (lf 121510666272924) (lf 3244363)) (node (lf 2214846491) (lf 34638576148511) (lf 57731273269289) (lf 3391869))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 56628540153895) (lf 1925325) (lf 14093884496544365527102)) (node (node (lf 5436219409) (lf 15435874383) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 103367511405016791359471638) (lf 3424553)) (node (lf 18143619768329) (lf 93696104703966975552176150) (lf 9371954918371161129118) (lf 3424599)) (node (lf 14966841503) (lf 140200686117023) (lf 15906472108) (lf 10470088732))) (node (node (node (lf 1630343) (lf 12214403126) (lf 1630343) (lf 1630343)) (lf 6715398561535624495238) (lf 14027432077) (lf 3187075)) (node (lf 82814444134824463330082835) (lf 16040452267) (lf 48934106505241) (lf 3506485)) (node (lf 972865490711134356) (lf 4362543129) (lf 9445746396616225063072) (lf 3375461)) (node (lf 87046201075363972919820304) (lf 35737953509409) (lf 7449944113) (lf 1105999))) (node (node (node (lf 9887797121270329483268) (lf 139650460008506) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 792726454291169416) (lf 53331750395977) (lf 3178765)) (node (lf 1946329093) (lf 3288670225) (lf 6510321755) (lf 3375425)) (node (lf 981871590655615122) (lf 106115557073053) (lf 108203214782563847118798886) (lf 3408241)) (node (lf 123708011454609) (lf 565315) (lf 13651140118577370775602) (lf 10201096216)))) (node (node (node (node (lf 1089541) (lf 139648446742556) (lf 1089541) (lf 1089541)) (lf 2751766533) (lf 1035941177349128326) (lf 25502367836)) (node (node (lf 1695903) (lf 17046683715) (lf 1695903) (lf 1695903)) (lf 1351106279510409228) (lf 6241853461) (lf 3195163)) (node (lf 118207768879251) (lf 3825508373) (lf 69825498701911) (lf 3178833)) (node (lf 6375596059) (lf 69823216672815) (lf 7047028777) (lf 3506557))) (node (node (node (lf 11074183301) (lf 105564659515436) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 1925315) (lf 140203773386943)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 119311441649815) (lf 3244331)) (node (lf 84626873552489231146975240) (lf 104465886920854) (lf 53332690051105) (lf 3359067)) (node (lf 35736342749209) (lf 140200551866543) (lf 8523735143) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 14832738445) (lf 3260675)) (node (lf 84672462880915) (lf 8781505959783715651750) (lf 53332287234073) (lf 3424567)) (node (lf 1269787) (lf 11585104751532957909034) (lf 7181492323) (lf 3506533)) (node (lf 106113677910169) (lf 1441187618644951072) (lf 1657385142991847472) (lf 15033171975))) (node (node (node (lf 112711552868493) (lf 12885549120) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915941000) (lf 53331750363153) (lf 3326221)) (node (lf 86321931657349) (lf 106114751783085) (lf 6510321741) (lf 3506497)) (node (lf 10478164982626875818004) (lf 105565801250972) (lf 128108608413863) (lf 3539313)) (node (lf 2885984291) (lf 1614019) (lf 7986798679) (lf 13892780056)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 95119098552483) (lf 44535120437257) (lf 25502367836)) (node (node (lf 2214731789) (lf 14362001480) (lf 2214731789) (lf 2214731789)) (lf 130303739125925) (lf 1531274456747098132) (lf 3178785)) (node (lf 100615985488019) (lf 169328146415636) (lf 105785658228184424664121374) (lf 3375445)) (node (lf 10805829783) (lf 106115691405495) (lf 7449960491) (lf 3408255))) (node (node (node (lf 1105927) (lf 117659287601196) (lf 1105927) (lf 1105927)) (lf 100616656707747) (lf 5436448837) (lf 1153061708313116862)) (node (node (lf 11879587985) (lf 139653010145376) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 118761685827734) (lf 3440941)) (node (lf 84628054252200188107194376) (lf 104465886920854) (lf 12986944728738332016672) (lf 3277151)) (node (lf 35736342732817) (lf 7084410014100092207262) (lf 69826438291503) (lf 12483354682))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 89464347826474012186542088) (lf 647239) (lf 3350935)) (node (lf 1677893651) (lf 4362477615) (lf 15101272217) (lf 3359035)) (node (lf 10404368998033204142098) (lf 104466222637226) (lf 195720049868868) (lf 3424615)) (node (lf 106113677893785) (lf 141300197744801) (lf 974931) (lf 17046683655))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 58827831877675) (lf 123709085556881) (lf 3260687)) (node (lf 85772108734596) (lf 106114751766673) (lf 6510321693) (lf 3342663)) (node (lf 103914386186389) (lf 35738356244511) (lf 1071984270166769830) (lf 3473779)) (node (lf 11476967587) (lf 598085) (lf 2105577) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2264373 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298e10f8241050e080a530c309063d297e245851309512976304862c94b701d452d49ad933226b452dc1dd031519363c4864d00012966123857b0c660ce252ac87d14aa0ffc43a4a578e4e28ba336c7850cd9295624284c709f21274393c7270e9a1e5c3104a53884212a4113870094a323042fc885a949f22ec2fd885a949b136425e4a4b91c61e32524c31b148f244424f4a458c96181a521c60f148313fc30d47158e2a109a09bc31b122e04da51fc2150b26098a3a8c7910ea128f609f8917063528ee183832e92b70cf419d82d112b528e65178a3792e2186a51ac5e70bd6187c34ac6950ac128ce24284c907fe1284518c9630abd28be27c849e945b179424f4a2b860e0c62514c10702062372513c215144b0c1c18e4a2384520cf2500c3ff1401288618e89578bda127a355c2270d551ac64ab86b0943f187c50ec971093d286e30c8a19924a176250bc1090bf60cb21aec16706b9285620685708d8b0bfc17b809885e70bcc3628086942718644b6c6950abd1d5630b869592da1d52334c6690d2919ee33d808694231034507c5510ad9283646d831e94170de41f546658cca1ac2504c0870e2e1e2433c4a07848e0ce2357c7870d5d281623a8540922b048419e470f8e1e109a390c9150e41280e2b3894d0d5928062a8855e93ff047425f45378a6e04ea4fec3ff0b22159a4fdc0f113f313ec4fa49f78ac617a425049f589a227c24f9c3ff128d27c61ff84a493df071c1e949ed86f20ce24f5c11d067527a607684a093cf05141374711847e0ce232cc4270cb21c424f2c07b055d2386116838d06551a4e3a686928d23238434846638d961b3433186650f261d5430f85e30ac124360ec890c93c7047419e49e18bf208bc19549df8c1e0e442fa89810c3127762c1855f0ace154410d82151086166440c49db811a0bfc1e283ea91d3183c1bd861911d20f424bfc043008a0cba3c7c62d12fe186a3a8c7510f1e27662b089d78bc618623cdc5e70bc21e6a395c0ed0641089e3ce872a84470e7c1b040078446001c11349d583d20c041f549d3810e0e744e8c67f0ed21b9a4e7c1a3017e02624e6c11b0979272e08c8098939306c41e949c7870e0f42489c9130dbd271647889749387091c2be470b817e0b2404c464f8c9e1c2c21349c18b6e145c31749bf86120c624dec5510ac126ee3c5865093730bc423d85d8936f0c2418f89b591e218624d9c7870f2526c624284ac8c6303b426a831b0bda1282317c6310bb618ba4d7c61306ad26b603a89989357178c2f389a98ac6269e46d8318934b077c0f0887c92e31e4c391c7870e45199e36586cf0cc6199c3c9872712e1264617d8990934717d41c8832c9343179c30d4999933202640b383b306c126661428998933f121c27984a2933b16dc2e8499b929e1762386c70d084d26661d8835e8cc3198439084a0932f0edc1dc8098932b148c31e4993872222024c8c21f04dd263e143836487470e841d1498d8a2e18b24c5c2f5013126262a888a2930f0ed419d498584860ec419b498387520f8a4c0c62d12ff248c3c6497d875a0ebc04c493f89f215023adc93f0eb525ee1cf833a92f3090c04c497792221282493c3d7128a0c82364c6c90cc2249a4bac6090c312396472857092e7183c30d4971894625be2f2861a92ab0a5c4aa861892db1dd43ca496b847e0cf24b4c1ed09be054a4b3c3ab0c75259646d856287470e8c04c49638eaa1dd4392496184860e9c19f495f847e0cda4aec2c712b7068404c495985f2090c13a49578cca1b3234ec6690d3925563ca86c18eea1b024a9c2f9013125462ec8567129f1dbc4a6c7910ea1252e13b827503fa08924a4c3a506c105e627f8178928f121425046978f161a5a35ec7910d791afe36587870d7d24a64948720928b232c37846b58f161ad23a9c7870ea5218643087bf002915ae2b5862a8f371e6c1e8494392461d124a0c1a902dd24fe3ce876c927b0e44316493b8b7216cc49cc087084e19ec3c5870c926f10e42864935835a18f2499c339067a06ac092493191d20f5a497c6f70e971d343a5492d8a7a24ae3c789298f221d1a493c6f107ad2496473876e9237248c3b6479b8c56246c3cd475f8f0e1d7a36ec6690db9248e3ce879a92431d7c3c387a0923f1e8436bc7870dad2476256872f8f421e1c397491b8f3a1bba368c6690da1246609e89178d9224563c8868e8ef317bc30d877912271e743c6491191de1b3a487c5030c3524360f580988cd71de42f7405f810e017c33c87890cd5242e0b38360921301d415746838dfe197e043865f0d05241e1078318920b086c18c490384020952480c1db03de026247fc0ed063523f6183832a91f7085418c48f989ba227a47bc34f07a523d630f88f3863623c6467879291df199c39348ed86120c6a1b9c37303ff0abc15581ff051d23ae1e988e98de2239e3c8878e91cb1d3c471c79d0eb51b4e3ce86d291c31e1c37948df823a227a46ec001010e19443c5867a8cab19cc329c0010caa194a46dc6cd11b31dd43aa48d7860e0c6a37cc6690df123563c88720877f022c04683be91a7000421386530f0a1c3a468c4390a1d233e33186ca919b183c30c48cb8f221b22362c6790f121b120f2c36d06b60aaa0eac1e503aa0262464c863118f0ffc24e4437886e0052462c2350b7215ba461c2e707a1) (q (ReplayFast.packedGroup 6 0x18a2591c5530ac10c1604a808b06092c8648d85d2963f251418c4b1d8ac61d643ab86d111de0c742f689e884ff0a5c149806d04fe193c3374b1b87da0f9c1d486c4868308a4080834095b3002456c4b198086010409e46c98d9223b258bc40b162b16c42bc4b138e6e1b32588c20f124d2c3e1c4838b0cb52c362a885890ac11c7632e871c961725343814b098e4a23642b14b078c260e044c64b0584221582581c5a50b952c0606881248d1b089c3464aff929e174a57ec2d104a12bee309898c95f3184c5754af781c62bd607988d295e718a439784a892a30b9423a895095e30b242e54aef87fe158a576c4ef09ee1c52237c47708de2b824c6c5f313192bae2f885b70c5514de084848509a61b1c36782270d2623bc29b4ae98e0a1dc2573c5510ae114de3c08537093d2b962d8857a93ef16541ff89f695c71c143d04885910a0c72570c5150a3624e256fc05b0b2e098a48fc489093d167e48f862a8503167c00086b905012b7617083d095b7248c3154ad9802600443b04ad7942e1e041bc85110c792b5613d88dc95a70b942ec46838d5e1dc2209c45f0d06104a568c2e70bb11a46348813e958317d41954aa9904e208446e4a79834a035409349b786da01d4152499984520cbc080814e8e87197c3a149038b8616a244cc2fd05ea2aa244ac39f06d20f8c53c86c491230bec1f1488d954a0042444c3070f120c6c442c8cb0da921ce1da8366909b0c2c18686529047059c1d9836290170ed41af47f180c6030a3e3c36905ee0bfc1ae47af8aa619aa3cec5550cd50d761d1835d01311e4627383648f1708544004789860e0cb23c3c285050e1bb404c478586da26623c1c60f136d1e062fd8ac0802b1f6400a477b8f561dea3bac7bb0ee91dce3e187728ed31f543b447678fba1d9a3b0c7af0ec11d363f0874c8e831ecc3a0473b8f961cea21dc7d108750fe602783f88eff0b54568477d809a240a20ac4670829105e23384168ddb1f44376441388be104a208c45f0821103e22f840e88270fc4209441187e21042207c3f1081d10ee3e3843a8027004c21d4009801210ea008c0110875005644880148ef71fc400a4775909a00523b9c87300291da644680148ecf225400a4761901600523a6c89900291d0641180148e77221400a46ed9112005221ac43500290fe61fc8014885710ac00a43f787ee005232ec6ed0cb91bae37686ea8cef1bb433b44278e82109a043c741010d00063a080008ceb1d0433a46578ed2195a2fec7850bf91a9e3c286a68d131e1434446fd8f0a1bf2386c78b0e1919463c586508ce31e2c33846798f1219e237dc7890e751ace37d86b28d871bec36146858f0e1a12382c7870e091a063c886808dc31e44370467d8e9a19f2399c74d0e651c263a687088e731dd43b947378eea1d82383c7750e0d168e3ce85a289c71e7427140cf8f3a033a2fec7830bf917be3bf85ee8e271e042f746858efa17ba340c77b0bdd168e3b385a289c71cdc271467d8e72138a213c713084d033e34280ce810f1a0404346798cf2021a32dc67d010d000632d80008caf195c000465d8cba0002568c633159f16942e64a9f899a2a7a4d6c36d135928a60218a2893b7022c4ed405f8082017a560c4cb158123162fc88c49527074454949a3861e268a11dc045047508de0228236821f010c0874239808a08e22e0c4630b81147e230851e80bb010402e4413808e104a208c0470821103e023840e88fb117423e411180860442566c3b50c811c2e235870a939f11a44e7406b809201aa034c04900d1120e232848289031194240412580960492093c04b024d240e165890284a701341294251809a09422e5c46b0b95093e026824e84ab013412a452f88d214ba203c3f7080d172623585c88b9b11ac2e6453188d214c2296c4690a5910561fc8414882f0fe420b4a67859e299a565c5b7159315442b74ac7945a186a562c3ab0c8e0faa561c5230a912b062428109095919fe345867f010d26ee00089bb0d0d23d628188f493a30c3418582130ca50e6e31585d305ba18a42e9819d05de27441cd46518ca2000255fc06304dd26460338990957b1e641ac86e58df61b9236fc79d0dbd257605f895c957717ac2b0466b8f3a19aa55cc28706bd0a261448202956f0b5404c4ab586b60a92559c5110975048e091833a95630ce4121890092af255c18d4aaf88aa115c1554aad844209ba555c11d09812aa604c83378096013419b4aa786da2a96145835e954708543f24aa182de0d82547ca8f09391a7e34f8086953f14ec20c84a88397021c0e5869f8cf21e2434f43c5811a022c1e248f581e223d254ec46908ca153254dc6090c3527464e880868cff1da433f4a9988aa142a54bc30713c110261fb8408952b0da41d283e8952703d4089c113029d2a4618e86b104b92a3e2f484930ac52a3608b84bc9517121424f4a8988d6119c2bf497986760ce408c8978950f04740a74a8584860ce2541c6090d952a0608084ac94ff0ea41d3809894fb28d43318318920f0c1c4834a7b8a4612ea4a9c30112a529e608c833a94ef0eec1de809894eb019c06148d1885e2342539c5dd0ac129c630d85e5093929be24284ae94db10e42854a6b848a171c2bd49b38bb6186a365c6cb1366186a534c1010a2212f2189c5ed06261282533c5a70519299610f82870549) (ReplayFast.packedGroup 6 0x8545e08c2b8ea630a63c98974984f2c544348a870c0e30962c1886d17ce1d3c611ca0110c52f9e49188e310da17c430485b70c522f9c5594b15962a13244314c1d8756259c19c8b458b622d1258ac85d162a21ac60e84ed150e140c40281e70a9e11b424286070b06302c40e821517821d5c38488ef10c60ffc21289e9094201443f58c2181b2055260fc97510dd30762428a870c0e302c40e821517821d5c47788c8981716644318bc3978621b258ac4f90e4e13e424288c8950f1804605885d0c9221ac27c86210f261c8c58a8a87090a21a2543c86b150e27d44314a8781b203c407688050fd6077c5434b1598162174324886b09f218843c98723162a2322605c3c70bfe2c54431859107fe306c40e8c0b0f262fdc4ba886b0c8621ba605c3ff0e461d4c500855f10da17a41238a5913d2302c3f54c1b869a08542b389ab1721306610a8320982f164c10a825c982b25dc1904a4b8b061664525886c8b7316342dc85d698270b7c49c8c118c161862607c5bb0b6a24e24e8c32113a20c6a51cc485125b13e451c4633925a186a2bfc5990afd0f0631982d5078104ce1ff859116f604cc3824bd797ae1d1a606c591143524ae4958620980b11d4500893f0e961d5a525ca11149625d25ffc0c7021d2fee3a58a9f09392c565ff83c717f61fac2628c0510d6190c43785ff12ea1e343cc88e30d662c542058a0f10da302c1148247103a164c1768215069a0972605c57b067a0ce416a81190781283e2c285f10b6e283a58ac9750f1a248c471860913fe21a42f98b1506f20ce41148c0b10da2b2e2c28aca9817270c2bc881d0b62164c604c2ed17352c56575862b162a21b2603c2150acd28462f985b7142130165ff83c70a66192c5fd87eb098a131c4348c03823a300619d863509792ffe42e864910d613444314bfd8bba157a5fdc4d510c52fe64ba838711d52fde27c862097eb1e7c5f9c8e712e92dde5bb83ab0c8a074c5edc6c507c927be5ed89ee97c31b6c36b87330f422f8248ec339067a0de4080891d0c5d19e633c8bf18cde01b2494c92909392fbe24284a897db10842b688e30e012fae16c826e97d317a42b64be790da160c2058a0e97cb17a42b24be38576274a586c21516192f8625685e513192f7e27784f715ed2f76288863897b7251418d4bd9860e23ea5ebc8d5093d1d6e3ad856c97ab15b43b1875f0e661e8425480ff8bca2e3a07cc0f9000a03fa5e9c1e317a30c041f64bcf89f62f36242849f179712a45e4c8d50e592f0e2c38bc2978f03b44444bc38aa212142648bc307fe13b42af8bc592c612725e1c4c9081a17dc242855107fe28cc2af874f0eae089c38484af09521084211851108da04b42a284df0fd52f064fe8862963b086c190472181da2c720ddc1bb093e1c8409d4bbf8cd61b1a5dec48510c613244644bbb895a1a3409d4b95972a18e230ec61d124a17525dcc6850f252ede1c28bb583720f4a5d9c91106352cae1a68b2a8d230ffc2ca89f512c6159a074c0e9124e0f5c00e8690975b0b2c5d64bb1843a0c725d7c16906c12dfe50b8b7f0f012eb6100828c95632ac41f54bab860e0e1c1964ba989b229ea5d3c55114652e9657f855e8c63232c46a8630963b0d4410a8b1d0bd617a44bb831c974708a44f64b1d842a2c725d0c7370db1272e53f8339067609344e5448b891612344694931926218825cfc629123617422e2c5c50c752e7610a8560973725d45ccc9250ba52d861a982150e561b3446588cf0e721bc43c98b60972f144411389230f0221a4291886f0c120e1c2fa862c972b16c42b64b93960a2e4646c87950c312e3e2f985170c512e3630c89250ba12e2e10a861911e20c6258bc5f3044e248c2548b170c512e1e26884f90c361e4c3a98723170d2e264788972970f0ffc2ca8b858abe17a424e4b83890e13cc5b8cb710c352b0e32184d915852e061728a1a96ff1ccc36d4b7d90820dbc40949478996251a5bdc4d309f22dcc30b4b7989962a2a0d9c159036605da49dc5d90ba611ec239893a8e0b13e423a8617084a1c143c94b77875619141f34b7589a628ba5b9c7930e461292147c2cd051d2dc63c9872309392d6e4558b5a92130bfc4844b6185da2d842e94b6f891212825b6c55316092dae0c8819b0a792d9e1bf8b6707a52da6307890e96cf063c1ac45bd8b7a15b2470c30f11c10e3e1878107071d2d962f4857096c71c3c2aa865285b70b6c1c483d096c32d6430c862107ae0f44305860d0a0206dc161893896bf0e443154b5d890e12725adc7d7111e24e25acc2eb16af070c1eb4b5587560cea5a9c5010c2d2d4622e84610a752d3e1f983ef09392d364bf87b89697117423185d0841315541044b3996322ce449c46c983861b225a4c5b30ad92d1e0e1865a871f0e3c1964a09941211f2171c2e304c5288e0808a22968b08a42b74b4386f218ea5a0c399072e19ea3cec84d0e1d082610485608883117423185d6887f110421f84a486231c5432e83110f3914fe22e84610a7d2cf659e870c967f11cc27b853a967b127c22284a0967719443524b3987e60fbc2504b3781da23b259ac193032a18b20e7c69f039d2cce23184610c512cc61f983f50cd52cbe30983930b7618aa596cb230ace100c3864b2b9052002400980110e812be61c08af8965308a419c4b278d4e08ea592c5b70be2))) (q (ReplayFast.packedGroup 6 0x1efe5438847060e04b43dec609136a24121dfca87108e0c1c0968609077e23d440246f7987e207413a826f0b06166410289bd10d90efe0f38c5c825b21bc5438847060e04b442e8645047a03b447f86cf0d9a23bc46c8c230c0e30cc618412d94962a1c423830710ca217c3de8a87108e04b409b80a7077e1bdc479841e8def27bc11e441f870a188427884fd18250efe076823c825b04dc61f823d150e211c43287bf0dde1bc437b86d311aa239c3a583bf10d6071c26984f912de186c4d0854101d604b42ed85e5065a02a424e8383070a107c02f47bf847a1efc525c3bf10d51efe0e383d6877f0f1c321823d150e211c43387bf060e23fc36386d3044e2b5c43484d9077d04de11e8a87108e219c3df8137149621745f38c5910d2136418388ff119e1bcc4e3886f0c860efe291863d0c7212f41df81ab156d2f9e525885d10d608f409b81c709f224c2525cc3f103a1efc525886f0c8a31745f38599082e2ea4605886898bb31744354c1f98b621aa5f3c23d150e211c60f8c549497182461f881d0c321e3462e886b149621a426c8c550b322f9a525cc5d10d6192430486190f3219a411e8a87108e04245258607098a03b409e4c1f89b224644344bbd89f2255a5cbc30105f219144be83e7139e18f24d9c585177904de62c886918ba21ac26c823d150e211c18388ff119e1e4c36688d90d8e1b4c6118c5510ba307c5cb84bd020204dc0d883cd0a920cb427689b2983f190c60f4c23987e20742c18599184621b262ec23d18b713e4269895692df239c46a84f912de2dd262cc23d150e211c48cc4cb02120c1c076891911fd292e61f881d1496218a62bc20d063104de11e8a87108e0c1c076813698ab19243034c538e7a147a116c3ad120108ae116822b11b9314612d813c974317e408484cf081a314425785ed0bd20cbc5d0857098a317e439a87310dba1cdc19785eb0ae130fe61f8862989f17b425749438c5a250c29e4c29881a29ba590cb210c5530963cf894d0abd2fce06f80eb0ca12f06279893895d32ba421244c18a4613642604bbd95d616dc59048c984b21e6430d4259860e0d2437c86d10dba09641e8459f8bea15f42bc82290b62167c47e47eb836224c237ac0f1063d08f643187eb187e207411e88c910d6137c37a8bbd10d21efc2cc841714f630944374bbd919221ac26f86f5150e211c1a1885d0c92302a37aca87108e181c324834310b908f63f58c3f103a1bd411e4b0b8abe2c2c210423d847a2ef432188c910d52ef63df88c910d6137c30385991816105c5e048c98b220ffc27c84d111921c1631085e912d908f6437870510ba08f43918c288e0b2a1c42385f50c120e1c1e88705189a2fd4315470585b217d44ba83070f1a1e6436986d111fa0c64114820504e108f65438847060e21bc5de85f50c1223d440281df047a13b427c886b0c92153c303854908da160c6268511173d08f64378bbd0c1208f426884c910d61c14434423d977a231c242886910de182411e886b0e0b1924303861b0b322f9c3c6423d90de18245438847060e23d440281df177a231c242886907fe219c3df89f501b2053c0aa811b022e014403380650132218417c823d17e6160c3824bf3950e211c13882050b22198c5154bbd977a137c43584f910de182451b46f58fd630fc40e86f111ce2fcc37a4c4d8b3216dc4364bf3950e211c2fd85f50bf221a4437886d09ba166462786068deb2a1c42386f111ce1bbc3698c3f103a1fac37a88fd17e6313442e838710de313e3218bf710d53136322864910de21ac30486f111ce312627c861a97e7253446a8bf28deb1bc44a688d5103a1bd45f9cbbd0c0e160c2cc8a0110d92ef626e84df10d22ef443546f58de21bd442e864517e621ba37aca87108e0c1c37888e711961ef442f886506320c6c01381f518920e0c1c3838510de190c43586f509e2312e306861a8deb1bc44738c1103ea1bd439c862109fa1c3c49c86a71372162c11c4c498de2239c37786d3150e211c3de885f10ca0cb4063865d188a21bc321886b182218643068715188f13f43104c4597e61bc212cc32b04b20c624d5c595042a0ffc4d58b8698870de40d883e298830f441eb8bb70706072449c4c3d868a30f261fca87108e0d1410a89fd0eb230f63688bd898770bac0e483d698731cdc3924b958a222e5261bc3ab12ce15d419c4c3585ca28625dec4f91779037633d865b0ca2213406e831a97b7085451f86ad1196253455d83189787067c19d4b1583c6074c53f8bda943328643104a8790c62c5426283ff150e137426c87eb10d603b446485e516f52a1e2c88b15098a2a1c3df8869082a1214464886b09be1fac390881d1786291e2cc89c291930ffc2c884f911921c9439188d90f26157c2f1861692af03b452387990f261b443918956948f03b44d0861b11fe17945234c3387fe218a618c4c5128e129443484f909b221aa390c3ff0e41309e1d5863d096a0cea5b0c59316c12c5654386070b062c546138599103a218c617c3ff1835309e5438607184e166a616c7530f262fda613ca8710da181c2c187bf10c6105c50087530f262fdc4ba886b10de302c5e0ca7b10d12c5654386070b06217458a8869178221bc1d58967132a0cec19c886b023a15d43f5886d09a6166c134886307d606c46024bc1950e181c6138599103a) (q (ReplayFast.packedGroup 6 0xd0c63589330b32181c262876316e716441ff87230ea633146054a7b88ea13e42e8812f0edd24ce3fe87f30b0e28043a987638f26188430c85030c1e1f8c1b5812c896b1fcc2c884b5067a0cec12383b50ffa04b4500860f172112d61e787f30b221eac08084b50b321ff420b855114021d3c3a9822711c61e4c1168c1d0fda32943fd8933175230a43fc44b58b22181c2628a7b0c7a0ce425a8229048e1fe43fe840d0ec529ee3d587f7198624d430383b5066a04b425b8a870c1e291c1028cbd0ff908b62ed861881ab1fdc3d583cf196e1fec49980d50fda2e5c1f2822d07d924ce3f987ab098a132430387f90b3229ea06ac3430fd2330c65b87fb0fe616441ff87f70f562dcc3f181d5199213b456187f9082a291c3fe8551081a24cc519876301b208a40c380d5067933261ff86210f261c8c3a984a5198b0c5c4fe4b738a0603c45b98620996f0f3c3f9859107fe11d42688cb7194a1fb265bc4f90fee1eac5cb83ed036233123adc75b0ba1322e64587e8994b11d42688ca4879f190c65b87fb09f21fcc26886450fda11d4310879719921d2c1e7893e9993164450c4ca589f2286431083cf0f2e1d2c49f4933926608a43b1c5f70aa21d8c2b881010eba0cec47383b5194a186265bc5ff196d31f60058003001a31f2663c04b009a0cf2662c93f025e1d1a495c1bd09fe24ac2a04cc384860eec19c4cb78c86191463b8cb714b232b465f8cc18b0a30b45004cbf869e21d23b1c5f70aa215c43ae876311ce1ccc30c85e5095d32f65c88c8c997709c4017827480c70bf40318cb9844209da5b2cb65095d32de1a7887c996b14b421c85ca99672164658c585195f16dc5cd412581aa0492656c34f10fd32ae123857b06720cf40d583c0995317c42db85851366174c1bc876d194f0ce4471822918dd249627c85d3124a185a2dfc5f1071216fc3154a5789f20c5c52b493594ee026449a833a97af070427d8bd6936718244d94ca58c1e04b2651c5b10ba91c9e07385030e4e127a1e5c3cb0c65247643d82e7107d03fe24285f70a2e03fc2db82291239328643f82e71085312e64687570ea6312a4e0cc2b19191d7e1b586f707c503fe2db85f318de03fc3af81010f420cec1bc89c0993f313418f4c9d868e216a16bc3e305ae1bda64dc34710ad32662f3831e992f0e7c1f24c9587560ce41f582430ded2a0631e833b0a222a02649c5f5168219ec648c51b0c59323e30b87930ea615942498778991b15442c2856099170d0c3f64bd797ae14f2641c609190532262f88aca95b7161456d4c87869e21ea642c34710a9320e30b8c758be231d208fca7f023d32061a7888098ff0d3c43c4c77869e31da63ec34f0ee5047e08f809898f711ac234863898f3068c31e4c7798d6212263ac5b718e71e344718c6e81ff145c2db8c6f0ec61d7c39987a101fe12b2638c30f07220cca637c5510b0a15ba636c4d3099622da635c3470fd9047e08f833a98d31e344ba4a7b898a1fcc20b8a7b09a21fea159c1c9079a0d5c0fb82b311b904960d281248c6b18d4412864909a220b2633c06b02a518d66308c63023a18d462c4c65829e00b40a94bfd8aee105a31ac4c5067612f41ff83790a2218d441886090b2225d43c6879312461d4c5fe862c95b718242f885b712ea2e6c3c683c915b52aee3a98abb063d318e631881f069e1f92631c34d06a21fb2630cc5f103e0d0c40d4c5f869a0d144244c5d905a131c4154c59904a0d3443a4c5181e2140c626831f143b17b450e89a0989b1b3c4678c4b91de1e4c5634b798a062de261fc82d0e4313542ca872094ab295443d4a438b32091c54489c30af60cf419c804f05aa06ac04c8a87040a290c08e8414950f09c405d82729487166412389c3067215ec16a8a89009e0cf40d58099096e181c52c8a43150e0e7c61f82fd14c609c413a802f07f2048420a4c3f86ee173421c85a706ca03540b744b7809e0cf425b841494870d5412383390b3215ec19e81ab078219246258c3f0612290a625c7e301da1e0a521c0f1063e233c3c98a42987f1fec07287829863070428b8c3098670704618c60909fe18ca520c60914812b6612385990af5203e4078ad8925324a429d4bd585da0d341e84af3881a17cc266851717aa178c2f48af298470b341688202983f31441974c0b89422f9e2f4855e978711d429d4b638aa62d8a56bc30105f229fc04c8ab782320cfa34ac69512e929c627a8c4a94970c644f7c5e70c3126f62e383ad0c7525be0aa819f02a123ce15b85410a7a02bc0ce865a90cb0ae415a856e90bf083410e884d0ca220d6070831a8f7f083432946f783c6074c04c43bf814e02a42ec433183be0fb211ec3ab07ce0f945e1870a826f278411785eb0add04be47388d514e104b65438847047a0d1c09785ff187e207409b805106620b6413b8205025a182430c87990da21cac11e4331825e04b430486190f321be411e8a87108e271c42e8649183d04be5438847025a17d4304813700a230fc40e823d077e21741c386f70da6248c3158c4d17f21864097879906621be411489c705b209d237bc12d150e211c1df885d070e17d409b823d0dde0f4c0978bc6877f30fc40e83bf05f61efc41a43bf950e211c183812d0bea04dc028823d0f7e20d41df83ed07d60dbc1bc880501ca0c6c36386cd0da6236447e82290ded) (ReplayFast.packedGroup 6 0xf0c15587c7060a0a1c405820505560b6410f843d0592160420a89e306ba280e694875092071e4c2f587530ac10d7643a83ff06b910f64058593154a16a41bc85b11a42174c304876f164225345394305843e0a1c1e1836d055600343e38305087a0a1c1e1836d0556003435280131572240c501443d83e60db41438205001a0f0c15587c7087a2bdc1af837912ba1d444248d1d1a5f27f443a4d1d8eb21d4c36887931a392bde2c985e30c1a182c1af856106f21d643a886d10f8221dc438884915ee289a696c455031134ae2f585dd065534a61bc8ab8941f238c4918a0f164a102c5594d279222289a692c6d312462eac534ca690c590b2616485cc9a471fb45ffc72110e92d3e5a780e30ca12c9e5938b0e937726ec5ff4d218ea2220268fc8cb11ce3476513861701b213b40c547518b262f543a886f087870db41e18ab89317003453282fd1315346e15282050ac1344e59d8d1311012cee3048aeb16761e7a68cc831138220ba68bc87f15bf212456f8b0c9a2b289c42c49b3906226cc4174d1397aa1bc4688c94d1619343e3048aea9a1b0bb44164d0b8c122632684c82d10ae33fc43e4d07860e285a682c84f10ea0bb467f43c3850e0034352836d00f601d400983a3132e0d940d387850786308c16a82a30b51340e43e887511022bcc43f4a03858e280a667c5930b0a20ba56fc307199e2782501c7c707850d763f68875103e318c2ca8a0315bd09260fe8201049226dc1ae4d0189ba105267fc34907a225145c74cfd8c86211267dc8810c8621f267cc85b0c86215a67bc7fb0c861ffa67ac3911581263e46588e713420c6a49bc42f126d03be077884c8d4b0db40b5898e84771a9411d4cf3874a0d7a678c3a106c525461ff895099df08644264cdf89f2337a676c30918d533ae108895499d301e41574ce78c5a0b0c3144ce58b5e2152671c81b0e42213a670c4df0c0d29b62178a6c958f23544738ac699bf086c66ec60f0d96298266dc285054933660b5836099af001c203803c99ab2ac43034cd38a0612142648a1e99a3084c10386528d3f1a7c0e64b138b122c4a667c6dd0eb12eae2fa8baa962715442fc822f144e2c4c2b84c1f84522b92609c16b09d52f6e033814a81ff131c07f41bb81ce06ea5ecc59317b525461088950978f0d1c5e34b8f868a2f6254fc34f166d16be27c86090c361e344918b8f098e089c24285f30a2e12a43c98723093a1e5c3a58a9f131a0b0c4d8819908c6010c29e853b015a196c37e85b7082116b62d6842f0b5d0c461f7831087372ccc1cd4a7b85e2304a49dc44112750d2e1a58c1e91e7134453d453f8a7e23ca602c58b180925462cb8950895f17dc257446f88c211ba58ac36f1629303e2318c0e8457011411541378bf204da074c34f01d12b862308ae0910b0d1c4424be98bee2fa208fc00b023d28e62638a3896ef0dbc5bb448b87e6122a5c1c58b174d0d761b5835c95531ec4554495b998e256a2dcc2dd0b7128462c28a1092330d1c48c4a27868a289a5acc60d17050d4e1a98b5897430d2c5d0495985fa2562500c587140131c62fa8c7092130dbc4844413808e104a5fec04d17f9105e0278416999b0db40c5818700f205a43a64ccb87a20f5c1be81c90cb5116645a800908b12d2624384890cba2d22128c20104a12d2637f8715081e2d22442c30701da22141974713942e1b7438941bb8a0606ea664c28506bd1ac63588318998b03440a94c398aa2121420684c907fe15c461c84a0895f132420684850aa2161c1ff85630e9e1d5c113870911de12bc21184a10202014406c815095cf08a45734cb785160d92652c4750b1610825d0c22f1741326e4788620992b022c033812702a52e862c78ba088b322d400980110e990a760398005007600bc14e8299053e0d84061845902fa05ba625c0ad015617525f4c22711c62fa42574abf873e0ce24acc221157d01a64ac824305f201a40178270967725346464415809e1052034c08d00d22562091ca7f02460262319c24307620ce2099c1330c660d444124633967618ca614c21b19192cee44187c904ae0c8c30484d301da13e459d861711461e343c98599048e248c3918c290672127c2d883790bbe18aa59dc5b709f218242c28c831896249415a81f5043a295c11b84891675322e123857e8c6704cc3194c8787ca0f9c17c86f698ff0d1c1a8881a8267135c304813295e7162c2db8af298fb09042bd4ae78b0e2b9a63bc5870aa22bba614c2470af511de23b81c90a8128562c38551142930762f2894297bb0cf40d58338970b31fc3fb4ab1948e091c25b4a0d98ee322a4fcc8d513f11c9e1da863a8c670d1c42743cf8e661d5a189c5b117b90c0610d8a0d191903561e78c7b01aa0c4c3e58cbf068e213c66183ab0c7a0cec28881ad01320c041f58ab1192a06c4450880d09f2134c31985e50e4d240626b847512551ede30f87930e461d4c5c2431387fe035426a859116e61e4c18989d70abd0c4e06a80ed068e0d3c1e78c7b0eb21d5c36888ef128e0c4c25284ed09f2140c6148c1d18d61edc1f283ed07560eb464d87bb12011ede17d87b7172d307660e8c6b84360c7a614c3cf18f6035443e8c7718fa321c4038cc303aa2b0a60ecb7d096a13645d485231267181c02784170ec715cc31c44b590220dbc41f40d5879e1fcc06a84b50fd2)))) (q (q (ReplayFast.packedGroup 6 0x2b34429834315821e1c1e98a9d110e1f3422d817511ae222446781910f26188463d8643115a13f42788a7a82eb11ac2348acd10a60d0c560808f0f0e0f4c54e82e7107a0b7c17881750c421e343cc86d30da2262c150417581b206c42188433085213b40ba880f02d20db40c3408f88d611a4566885315822a74173883d05b20d0c047498b804e0d0c44387cd08b60f4c3c488fd018e0644376c1f511b9023e21486230866262c3c38643115a16ac214843108660f4c0e0880f06da006c41486ed0442023a560c85306861bbc37886d31196239c15088d718f608b41a18787004e304444387cd08b61e2447e80c703ea194c32188ad0c321834623870e953b0d0c3c383d08a0b14143104a7383be0f8a077c0ef06412996668884d01c60c6a48bc6091715006e00d882310f2192432288ad116a1f441a883450fee214c48b8a4b88ce11a4510c4dd155524a6668870e920713b454d4823869a1f462c9879b842a08ee1d88a4b12060c6200fc3ff16e1006e00d801f08ce11a4054c4dd0975006e4c588a9003622b444e851708ea133424283ff09f224a200dc01b10f21f4400fc8230fed006e4c5801b0b6e1634604401b94420d3417688870f9a116c2c9860918362f645c58a1b0036007c42680a9161d006e10a834d05da221c3e683d10de21bcc46586af06320c8451f8c1706160c343cd801b0ca216ec11d4a2185da262c1c38cfe931731ec45a48238e4222723e8c4df13151e1e234846b1045025e08a833c811f1f442188097011e10cc21483d107a60b640e082a7055e203c03c87869407315c32949b3844233a2376c7d1012e023c3768787043e0a9a4cdc30f19e9263628b898d188614f24c5c1ed1539097e10a834504bd23962a8840d11ca280248ec4f90eaa280248bc5af1151241e1a18307070e2b02411c3790c811dfe170820f05251d461a289068d23164423a899a8b9316dc2e4884105ce0b5a2e4c5b70d220b5c2e4883e8d230f1c173891d0b932bcc41d43c3860e0d0c1aecc290436269a16bcc290b0a2bfa156c36b17a60e8c64342a1860e0d0c18c425397ba18cc04c424989b21052101c2a1005107ce0cc813a80530db4694836d07860a1c0f988231316202c014842f0b92094c101836d040a0a9410a8248840734643a8820284a70e7c12942039a2621fa0f9c029085e0db40068287078607cc3e38cf314ca0a9455782050b92094c1bc83a303c6062c06c877f0406333c1a28a270d8e1b3436988d9152e1a42129c28706da0f0c00687c7054a07f416b4203999e20c4417881b0c1217c42a885b7191a0c1c3a787590ea6238c491866b0da21e4c2b7862b0c2e0c942488a2483e700a41b6800d050e0f0c0f9835d04062574129821f13160ab40b38d2c84a70d741e181f3103e0db412946a5928a235a101ca6504050d761b68ab884930b644d941f3842a0db45018d2918be345a014c36d07860a1c006836502ce262c55c837906ba00a440f87c719e609241528831105e081459d40298b2608541ae836d15720de41438029054221fc689880b18be2b7a014c00d0d4a004c1b683c3050e2ae41bc859d03e61f1c6798249073e0e8c01483450eff216459d885a8053078c04d8029191a1a462b383ff114500a63ac86d10e9e1a4442c88c11a2a1824014469192461b4c54b8d0f10b50d761b683c3050e0d940b3898b15720d741508253878e080e143882f040608146468d190eb2202c3688cbd18c2179c18c420386f20a1c152820318460b64129880b13650d761b68ab906f20c1610a8750842f164c10b84050acd0a86182821504920a845318c61060a0d74341c59314fa306c24dc3b109360c821d8c6cd119e23643c989d886bb0c141b6828707860ec416c835d05490ec61438249060a0a845318c6106ba080c1148c170d5a2534697435d83fa0d72182c24914c60a84630836d0786207c40d830714c61ec44108827050e07cc006830510620d7c1bc899701360ec410283190d8e233c36986f30f260f441e986190c42304411682df0c1a14043c4819112710ec6152820305b208a41e886ef0de21b4c473822d06550c161838609070e17d45fc89750f1a1e6436989230df21b445d5832b0c562cd41e888d70632031c16082f1004e2aa2150c36d050e0ec41258203054208144058a63060a1a0a1d8c3c314c60db4143880b0496080c10282ab07621a0e41888250cfb30ac4fe435d84920d72115c24b067100a618383450b2603640c18157031613b415282050c2e347c3c987970daa1dbc3a98b4b0ace346c1f780290bba17a46958b4d065a031c32e822b0806066c33e871484931a0c006828706da0f0c3e382ab04920fb41f1877f0bfe15ea341c36d001a1bdc1d08ab88b4b03b427c84d30c2e1e643c986d10e46288221ec91702750d761e18205043e0db400686a5050e0c1415083b1087a0d7c1b289970b4a0d741bc8c5f0b2608140ee818b01b21a0c5618d0514e61a4443e4a7385da3424348c4f90d211a0e1028a79082a16042be86030bfe16c431b81530a92014452a82ed04c61a0c2e945a5955e142c00986430b4a18e42c08523082910f61b6835d06da280c440884910ea18244fe87590ea61b443c98a270c2e036427684f9134a062a1d8c28706da202c55f835d13c60ce420a83b1159e16021aeca031a450c161b6800d050e) (q (ReplayFast.packedGroup 6 0x17c42f98c7b188615de4f1857713fd18d62ed8635103e164c5c882488c6b18d4613cc27106131ee613882e8c6b17cc6218c7b18b20d3431a822d190f2dcc3c94c7b8bba1a9c62bc825188f0ffc2c8896d0459310e4158c27869a1a9a604c0690fca318c3534bd38ffe17cc3fc48678c962f4c6218c2710ce3022621cac111f713745fc48678bb6178461388fb0be6219a613c4dd023a278c3038577097d302644085f310f52fe608e8417097d23ee41888bf09f20d3430d87990da223ea433c82b116e0d3427c821510cd2f4e03487fb0ffe318c5e94ac1958217c42f988b897c31ffc2f887fc97a713e45518866973b10542c04b978b861602152c27905492e1646d856496ef05ac5944b4b813214ac25e4b3b84860262594c0110012004c00a4b1f80121d9a124c5dd173901a603481290bbe092459d8b8501aa2c7c45249cb939620ba56bc04b009e12fa456c6a7149509260348129115a166456b8cd50492035464e4249965222b42cc8ad70492181a414c829117d2b5e5a580690c8a2b3c2698ad6969722b4034812916760354640424989b2316c12488a0915b2ca40348129115a0d4463f8c63169620c461b8c270c0d1d8e5d485230ec522b635388ac965301a40948b2916762e1406a8b76970b2cec1a888ac96ef166466a8a4e96eb22ac44787d716c12ca6034812916760d445a580d516512d2e631864510612cee2ed85e109721862594c8bb0bf6221c42d4b218d4e20b24cbc99712f12c7e4608b1b9402258c278423d847a259a58ac91109e109262ef85e104912bfe353887895ef280445e4adf959e33ea56bc0691053177c2ed882911492b0656088c0959f1924561c645117d2b062fb88ba956317e445145fd8bfa196a54ec8bd0bf2215a278c4d509e1272e2fc881a939327244e54a8990f617dc43f4a83914629fe2fb889e94ef213c2fd889e949720bc2fb882a946322f42fb88b6939317e44e449cb90b217ec45c49c98bee21524e3c8b70bf6215a156c21b042a206200dc01b0559080e00d82028053006c01449538036254a3afc01b0ebd26b600d8ad6823f006c08f41238036048a49ac01b1269265e00d8b149317006c5cb497d80362dda37bc01b0ded25e600d8b1a92bb006c4e5400980360022008c01b0021223600d888c8d8b006c3624899803622623e3c01b0f8d004e00d8012912b006c44a495b803629fa496c01b12b9247600d8a76922b006c4cb490d803625f246ec01b12f122d600d895a9163006c4d648a9803624323c2c01b0f090e8e00d83a28133006c04c41d580360752444c5df0bb620a627c801e901f21242fd887a82e3060c0c584e702e10b7616e841287bf01ec1528aaf04a700dc0c5424989aa094a034c5f5049201a42f9885501da136442b84c507bd151e46c855e849301a426285f30be2092445c84d9117a03b41efc5df0bb624b2124c069105217cc1ef84d90492291c41543df80d22ac445442d5848e12dc4e14069905217d42f881290bc201a442c881b0b320b5462a8a0d0a8d0b562fa806901da177c2ed889d10ad01a62f885df0bba01a416a880f18aa228c2c184d507bd203e2f885e1195a151e4ba84b991e223fa16ac5f100d222f407685df0bb62272129c80f09e101a600d85f3105222242ef85db00d222b45238ad90b32091c5218c5519aa331c19c833d19560b5425c825303aa2a1c10288b10a8e13b445a84d5003d22d665f8866916302f40608274915b177c2ee882509aa16441efc4f107fe28c2034c01b025217cc41488890c4622a456c8599048e290c3038cc7148a0ce448a8bdd12a601a41ed83df14fe09d465d85cd016203ec536818a915320a42ef85db105a03b444ec4f9146e2dd2444c82b110f105452348798b322092433c5e110a72a0c18c483d87be0cea414c3510d4d203e48888fe8fef244418e46b18bba1ac23e6c5930ac11ac62c98b0484c7178435882628f0f178458f83d68d4f176c2f08b8a89fb0e041e944f187fe27a2235c51717c111a6500894f0ba1119e3538b0e88cb0bc45ab445b839210c617883d68853184c1ac417583be2242064c485003d006e064846708d6006c0ba88b0811f04245e3401b811e21e400d88b508d611a43228638803716142a8808f00361f3422d860912ea17c42db89c1195e1e345c6821b11c6248c0578865164a2bac0ce82f282eb16642bc40c9803620a2047c1751162023c2148852811f023c433860f0c321e6436886f90f1a1b7c18488870f9a116c1a1837b11d2235c1508b6706b20bc416f8027041a032446e41c7881a12a20bac08f10ce183c30c87990df210c40e3846908d6119445686430c7e05d41bc89c888cb023c433860f123a2272218c08f10ce0c2430783c706862e144298a4b115217dc2a886190f1a121433541c7811e219c45a843115f1023e04788b5038e0de41c38853116a10a445885f10b6e25d4653878c88672ca4637443197ea22d20e3c08f038d10a600d8829048e166454441c7838e214c45a8609003620a4233846b12ea1e344918aeb191622c20e3c8b50c1218642fa83430c121e343cc86d312461be436888fd0c56271c15088d705820bc44c5417588ca11a42a6854b098a137c27689570fed023e233846908d62b3442983431582023c3c383d302ea17ec63d88a90c8622b426181c7022e1fda0bac46b08d2) (ReplayFast.packedGroup 6 0x2284228c593185d0f6e26283db10f6121430484f908a115de242879f0f4a23543998bfa88a3007c43a43db85a60ca62d7882a847b051c11e42d581ea03dc3b442d38b5e0d344d5889e855b12140ff426985c22c42131c0f10c1223d42f68a1e8197182427c861b0f321b443c6892306320c84065830b01e61944329867b161e146c52e424981c606e211ec1dd116908b60b480d683ff03c45eb40138012004c2f041858586274a0a6c0f700c207740a64145848e26b413a40b588a2142a058c1e903ae0262034c14500d202c405a81ff030a08b411e89c9082e2ea211ec1ed19c20eac562833904d2166a116c1450162061403480b503fe203c1d5833b12ce0ce431e811d02320b4c65a418580d202d40ff826317fa0eac4ca89ca816b0ab419480b509ba181c3b182ad065202d426e8607030a0ffc2cc858305aa17742af87590da2293c42b8b8f105906162c185db114221e427c8754816b0ab419485df07b6160c2cc822d098a137c05a8a7714620ffc124875711de127427c89c6816b137c1d589bd12ce18f42ba8abf067e012c0a18147023208f41f580990a5a1b1405a84e509d206141ba452988da1092116c2ad05aa0f6c2cc8a31042a29dc43387530f2608b21edc329055a181c6708d010af216c41ed8a770b220ffc47989c687b7181c680857d009a26f467083ab111224d4125863d0676022c0f481150286052429683eb085a10d436280b519ad0ca6156806906522a242cc87e515461fcc43387590da230dc5c787e8865301a415686a7075617742ed8339048e1f9455185931722158216acc370c0d0ab603483db05aa136415642d587b6181c2c18599169615dc303858305aa229442d883107fe0d1419442d58c0e160c2fa82d510350f6e03485dd0c6a2f4c1ed84df1a022a745238529114a20c41ff84f9042a16542b18963193914a62ed85f3113e2e1c41543db80d22f4c31a86070b061664663895d135201a45e981e90bbe17742ed85290be622942648a33003e036461340b1828a01a432280b103ff2f8456088fb14a102c603481450c8a192405881ff055b137452c41ff898a2a7441485f30bf902c60a28ab100d219143248a59016230240ff85f5149e22920ffca4f109d02c656b86450c92329c08e8b2113c6257419d883d097a04b4126808b07ba0f6c0a781530a5e0364058842d087216ac0ff82ad0f05302642b85f5117d2d2e03487ff05aa1f923aac75504912c8608e897a9563192432289a993522a7645f85f3116d26a62fe85f3098e20a22feca4f113d14a645d882b05ab30ac12442b38a52304a0a2c2b305aa05144e484170bfa2ea45278a9c901f2a7452785fc84c71fa42fc87fc828b098c15982d50c4601a42cc81450fda203c26e8607164233ea0a2c2630b320acc16a89a9028a2bfc64545e180221dea0a2c9a90b32190c4e584dd19560d0c53581450f3208b20a2cad70bc21be4368831b063203641028a8303620f5c16c827700ce05145a54a83829e055408d8067013129561c182df07a1272e0348a589353166403486a714ee26a430384df149e271a4d4ca770c46190c5278a828f0f077404c46a78fd217ec3fc42638566318413189cb0bfa333c35345fd9562213a131c2b318c2098c40f85fd10e91a9e10a8a548bfb0ffc2ca8329842a26a2131c5dd18ae15a410a82b318c2311c2c982ed05aa1a9c25386230bc20c6413186cd00820164332825d0bc20c6446786f30d9a1ce43c3844107a2064c19482bf0bf9300e013820d01c6194a57fc4dd0c0d1a9e63086a714612a0e67c85fb116d28c640d85fb10550ace16a82b314622a0c57f84dd18ba310c3034aff94622a0c0348aff18861fcc5d48a4f0ff52bfe0348a898c0e136452cca590ff52a0e5188a8309ba300a541c62300d233dc0348a59949e1fca518c0690bba176c4448bfd1462137c32186070b062a0c1ff8a129497331c48e88dc946322245188a4f150522262cc8cd50b322962159c2d511120acc60484d90a4622b608e84bc85670acc5258a89069a22b2159c2d51112190c03485df0bba2bfc3f6881f10f6137c43a859307fe132412482b30eae28cc0f588ef01b21274613c15509da02f42a74aff85aa22246048aff18b20d34415822d0992321a57fc64309be181c2c185dd15fe309c1164c5d89ba27fa31fc3790b62144431f4bfd8ff217dc3fe4b21949e21d2444c8891642302426e8bfc980313742bb4b2185aa222460484dd023a3004303492f925e0f5a52ac3ff135317742f089a8911329545908c59069a20b462e88889643176c2f08b2117163172657c4c709a2227a656c06102a90ace663891d06720cec1268119013106e60dc82b296432c844448c478d4e20925cccb990c310b5616a85dd195617d462388a499571774623884e92db16444b64a4f89f2293c4b88c9d8bbe0ffc268849c94a329442f885f510b1293e2ed8c488c6b293c2fa85f310a90b5631a82d51916137c64e8bf9194f091c4f14c9d910e2b02645c0690bba311c3f94c2787fe25b216ac069184e0b5426e811d097e31ee5228c438b32105a16ac06917c2166416a806915de2f82613cac10b322f4c5778d0113852bbe2cc8a4490cf17742ca8aee8c6b219c60484df0c6a181c61388810be217cc43f857710f52ff64f18bfd13fd309e4338c0909be18d43038c2709be))) (q (ReplayFast.packedGroup 6 0xc5c37c84fd01e2204a156c029055a2fe465742ad80520f6c5fc82ad1022227c170c1c107650ab628b82e1055a20521edc12f005213dc1ed805100ca019c6578029025e13dc66384190202046404c8633025a0e0452285830e5e22e444f83ff08ea2be45718424883325ac20c88b5029d106607a841887b700a409784f7195e00a40978cc709ee146408c810107b616f404c81dd02aa16bc2c445bd848618cc09683810e5e22e42e4816505ea2ab43b44589823222e416a823f02ca172228cc3db02a225ac07b841985aa10643b344fd8fb225bc0aa81b103ba13f404c863310d513de0a180f509ed144e024815089ef04740a189ff12d603dc1fc43db822a03d40a8412f8b2a04bc40f88750c122e1a194c5af10f50bae20b8d0313fe21ea131c81515e62032097c12f06520b4c097c029023a050c19d84bd06f21444131882509f229741ff84d1025e1e7a131c0d9069a13e452e898f0f3d05360a6809883ff0d3452087990df21b440ff40cd869a0e04066424982ce26aa0ffc1ff047b219c186883483ff0b6c47983d311f60f5a0b1c5510b122c120a1c11d02a2053c05c88b4821f0bac32d40d78c1213e430d87990df2083c49a81c90195033618486f90da21b9412483d280bb14e41e9402987b600a402e88bf1182137445d8881114a103426283230252033440b80d7028603dc07a896b0e99035e452840d098a035c0808a6f0e621c1c1ff8ca4819b12140e080f109f607fc24f85130a321c7c3948723044e1a743c98a6f02ee033408786870d2e25cc0b140d792d61f84357823d00ca035c3a64165843e09bc17a82fd01310176014805d07b622f4131896b09ba22dc450816501b21e1c353881282cb01741ed88bd04c6137445b88a102ca204c07886a688df1214508875d07fe1982131c4dd116e228420684c5020229bc39887371421059602e87d900521abc0b280d7867a090c06b4165805225ac02e801500ca08f202ec4dd00520f6c262805d028625ac0b2887f10f621d428b8419081a098c403416589ba13140b288b9090a145c0ff881501ee03d43b341658b5e059220cc51701b203dc07a873b081a13e45e6416581b2137426287d31116227c16a881109f607043048c331536287c3c687930f2e17a447189230e461d2c2df84a50a8211bc20e84190b79017626e83db00ba340c43d405d80ba16bc0b242e195e617f20b2c4dd1022070427b405d89ba0f6c02e80718b5e22e202ec165005216bc0a48119022a012c26e84c50c060b843888769002e227c3e988a704ae04a419c88dd0452026c038876304ee00f416c868107f62c3c2c584750b6e19b42eb805d15d11d8e44f82050aa2161c1ff8c2b0ac51a0616c858b08ea16dc2eb876d11c6248c2b785e315d50b86025833504ea0b1c04c82fd0b91059626e83db098a059443f887b10ea103441487310e6e2b9c19e426381e22f3a0b2c4dd00520f6c262826306760de40b2868111720b8440a46818b5e13740b28811038203fc27bc4dd098a227c40883b389f61d8c4fd4165867a090c00586af01af02640b280d684c700a44b584dd07b6131413184f700ca0ecc45c8c31102913de3b48c310ec10ece014814b04c6331c19d892d07650b8628b82e087670ecc3018276876708142d784dd113e20442c383ff13f615445844263805225ac26e83db098a0ecc096861307021e943ed8893115e22e43b38309090a1cbc28b8b07002e098c3d3879f09ee13bc372868106b20d5c2d081fb019a234a3d2c029076604b44b584dd098a08f403287690e762c1c20687a50e6620a211ec23d0295240e121826e87671abc4c2833b0766331c04c478781ee03d400a46ef80ca03dc357814b03a20262357c06703ba052a355c1d10f0d189610282728bbb0cdc59d833e8b1f178c312856e85c313ec0e089430bca07fa131c86d0ece01943098381029606c44a1425d8aa20ffc5e2856280530f6c262802910ee21c43e08881103e21f443f84dd10f621d428b8485081a163c25487550e5900a61ed85dd117e22f441684dd069a22dc4508485081a163c3048029025a0c243554029898a20b41a6826310260974014884084c7140c1314029898a00a41b6823d05c2040408a814314de0054396807911ce240c0c546ab842a15445df89be8bbb0f6c37785dc85c30cf457e833a84bb0d34170820f0d5e2b741bc833b067204041148a6f0d560972377c6ef069a137419446ef89ba0ca426284dd0b5e1f4c453888b113e22e430484f915361e343cc87930f2e248c37c87230e9616fc41e8477019619ec32d8207042633445a78489145d1abe37786f3044e1abc5378a2304b9271e1af833904a30b2c12849ad99ce14f429d8b35039702b40e549ab83a2060a4d4c0a50d3d05c60b881a7030524d617083d682c313ec0788a8a819f058406748fb85d62c3a479c1b5037e196a433ccd101dd20f61c58bb49053145c5f7480f8086011c53787d281df03bc18c4249937e23b41e8821304911d561ff894d11aa08542b1875513ee154c2aa8bde8eab0ffc4a688d5151e27d2397c51715f61cbc4d843db8eaa0f6a3b1c7230e9228123aacd01148d0f6e26e83da8c6b03c431a46a78c12334a31ac21507fe30522fec89f186220322f9c82b186220021edc3db0bc322fc44085dd906222941a689aa87b70f6c2cac82d10fa) (q (ReplayFast.packedGroup 6 0x104e3fa87ef0f521fec30484f915361e343cc86d312461be4368862b0c5a2bac5ea85b10a361ff43f28ad9141a1fa446b80ab05410fce47f8cef0e550f2e2cc824704e10ca6575862b0ffa16c456c4111861a044215ac84d063104de1f983ef13d21fba02cc4450acd00a602c88bf00521344452402980b222fc27c88810052216c09b82318de207264738620826f0d0c18384f90462044445988970fbe2edc5fb878d0f321e5c36986d10e960a8446b820d0156194c1c1865b039214fc1eb410f99362412055c0270f12031c05540cd81c62ecc04140ab86860f441e988fd01560ad4376405d8df21b441eb823d021d016602c805d0052215c43e8609070e0d0c1e58137065222f42cc859f082a0d0c30480cd18d104de1a18609070e121445b813718d10f2e1a18609070e137468088b7090a0ca445e85990b3d0ca63048c69060e0e1c36989230cd615ac48342dd86860f441e98a5501560b6e0da807e85a71544335426384c62042077c85515e6213a03fc67b0cb6217c077405d80fe01742d7887b09ba01640148849025216bc43d84f915361e5c3a587930e461e3449186d30c121f0443b887509a20ffc4fd82d3100e26b41b68511097a12ec42e81011886105c1c88c71183e18aa03fc05d00fe134443a407f80ba0ca402e807f14821e4c39189fb10e901fe02e887500ba201c02c8029109201fc27c83ff05a60b6c1e5885d072225cc3c687930e461d4c24e89f50bd20b7418b8564879708b4101877285b7019407b8221016a06c45778c0510fd0b4e41b821b12ea0b6c3c9407f89ba0ca202ec02905a60f2c03f8387068613e454d878d0f32248c37c805d14b901fe01482d3079604a41a1860909f201fc54d80cd0f190f2e01483cb09a2213a1e5c02919ca00a402c84f915361e343c987970e961c8c0ff87990da2248c428884b0f72213c1ff89f508ee127407985ed0826144452e83cb14062c3a209cc7b09750b6e3a9872317ca1272169c4dd098a04a4672807f89f20e1c18383430b5e0b4c08888a711162a6c3c687990f2e1b4c49186f90da21d2c5d5890705b62edc46b80f300fd0f5646782a08733164423a8ad0872f0d0c27e42ef83ea08e2160c0f3080a25dc16042dd8bca04da118c0f3080a0b0448884a48223038c28c407f80fe0444118867e85b707241ea80af0a810b060798bb08107038c5b7407f8cba195c328868b0222020c03f8b6b1926184457641cb84360b9c34889fc82df0bd466d405980b200a443e882d10ae0e1c12c879912e904de369892314d21e2206bc35f02de0d92066c3871a490166066802900b204a4424881f18c2182418388f509f20e5c1cc87c110e221dc06b85150c4e08542c989250c2e0bbc3c98b410ea62cb206bc4f90c121f0443b82150b26185c3cc87930f2e1b443a9874b144e159c24c81ca80b3033427c8029103e21243e0887110ee317c06b88750582016420c40d7826e035a02cc4750b2e134427783ff0daa1c0c3a3879f084a1e245e18b3f0c5e01640c882da858311d42cb84d10a2e146c27783ff08261c0c21082ef05b9033601480cd025213e4304881b070e318430d878d0f321e4c36989230df21b443918bab120e297431583d3107a0a8416081c90a7207d43d888270cb61a240ff8aa9022203cc54541ff81c6247a066c0cd094207fa211c4d1140910661ff84d109ee307424e41ff83fe03320b7c1a702dd07fe014885110961ee40ff4137884604dc2f389e0819b106406641378b6e16345758423124204da20cc387083113be268875488471b5c3d086d90e6e08bc2c6858f15d5104e268841285b713bc60742d388461f4a008c169196e004206bca970b6e1b5c3d0862e819b00a44018c5f05a6151c28880290a2e2154546851b09f21824428884b0f72186c3cc86f9019a0b6c09680d71066080c3ba8017187615de30484f90c361e6437c82db0da2196c53280ca8827164c3aa83ff08ea1c0c3b784250bae108402c85bb0b6e104a2a3c02918be151a1e5c609079618243c74547805213e4304885110961ee430d878d0f32248c37c8ce7042a30ec06545198912292227ec0f10d4a0f4a116c0f504590ece1178a1485a70b4c2628029076621f440984dd116e1214450882d10ae0d2431a43b385a6131401483b3100e137443d881f109205840788d2689ef1c8c3a48bc287670b4c26283b309ba17ca1d9c2d3098a00a426e83b309ee12861c38349094113de61888548943070427d846a876713144018811101a0e1c1d9446f81e2235a235c8eb15350b4e2ca84dd098a00a4169881f10360e1c41283b310550b4e26e8173098a04a416988770f8221ec43a84850a2e182427c8577135a1d1c46a88c685a713741694423808611ac4bf41cb8a7a072c29d422d822e08b220cc60909f223221edc0ad0d3d0ece28b84f90aee342a175c7250bc6151a05ac0790316060c01e84e701690ab61ff883a825f0e1c1c08846805304bc452812f00520ab45778bf9117622fc26388c10aa2161c20683ff08ea2c2a156c5e1025f04bc01482ad15de0baa156c029025e2bbc19182ad111e1f5c45e8bf9116e0ecc02888a1033710342c38129090a13241ff84af0846083410e87010e06089c46a8a6f095212840cd80c713750ece014812f15de0ab44508aef17f222dc45e84c9095e2844237876501b2) (ReplayFast.packedGroup 6 0x2ccc3c987530e46016c03180cb0a660b6c1c08a43048e1ea40b9833906f2065216dc7fd0fb6224c1b388b9090a228c130c3ff0b2208ac2648b59093a157c041821d0a022d8a06ec1b708250186304806312ea1e343cc879312461be436887531666018431583d107a616ec2e782f1036e04c4076872b11ae087410687b901b901861c3838907161ee44258060849b0c1c47f424b8fb6224c030c72b11fe0874106884d01ba0184218413580b6095c09a42378df21b441e883d305e20b7c16d41f9899227ca09ac5850b6e18244ba89c119622e343c682f105be11744718923159618ac02281f5070e08da030c1b7168d016e031806100b604d40fc42398da22a7c09641f9904e20843d8860900c625d43c6879912461be4368862b11ee23fc39585bb036e070c185821d01b904d61c5838912ea1e6437c86d111fe1cac185830d043a1194554409b83f208e202dc60905da026c02d413187de0fd42af405b89fa018421b80cb0a66018c2b482ed0c1218643cc86f907ae0d4c3c987530e461acc1c58389070e164c1048a1b00b609840228b2680b7010409a8131087e016a030c60900c2209c176809b8b261102030c43700c6032c29984f70f621f94030809b12ea0656304878d0f32248c37c862b14ba0f441e985bb032a0bc434f409b8c1203c428188f5121e11ac4c785ed06160c343cc8793037e06d437886d10e460f4419084a305be00ac554406189be20843d8860906f20e1c40d8cc706760ce408c8115049a092c3a080991152005c04d8061161e055407b8801109a23d2233c16908ce061a27ec2ed00c613f228ac0d9028513f662283d089ef018c10a868289d711f42ea44b78056213202dc05500b62822220cb3312361102233c5070a12004221bc46700c6182421b881b0f622084413882f070e2bac3d386f90da21b74150878907a6235c0c880aa880313544ab850101da18c4200849b91ce304427b44678646188c21b87b1104e20bc68c8609196208344ba82f105be1e34471892315962bac11bc467046d10de6678063042a306c48b849b1469018e1a7806287931644115420187fe18643c987230ea6302a089c15709d5018e08982010a2a10dc1e484fd0686018a194cbe70945018e06584df0b32164430487bb065225d411584c90f1a086c25b89231066297431585110b622934546857b02360914120809900c61dd228ac20115b60d0c42c44fd8686213a25bc34310a912864ba87930ea6280221bc3c714190f2610083c718c10cde033815485970b9c2e942018596080419b8381994e221a19bc33715b6228a1b3c4df17f10cde20b820101960cdc26f89fe866f2b6c45c84c90653321c4ba42cb8402044c165834d10490b2e06584df069a25d43c6879312462dcc52e84c90a2222b4415422b87fe2e442b341c7890a13240e3420182260f1c631860917ea0ca20cdc4f30c3505062c38c3882270f241c380cb078e05045068c61022608044278cb10b222e6c572885881a7034c1b34113870e066c08942018b3232ca089c4df0f7608ac10080671962216412282411152026408987748403137c3dd82008457137c3dd80650403055445482451965066e1c3884b0f7218241c580d9109e30342c883ff12ea11e42388b9b0f26303c391899e82ff1eec1228241115233143ba414189420de419b83c90196188c26f814106760ce4102811503fa05fc01b802f088a0554454824d069a34620bfc437085610d425b8b2a82830de41c3838101960f1c09684df06760ce408a817f028211141a6819b0e82092c4e3419b8676047426f844510560cdc19c819b02aa0464100419b91520b2c1af4141870204b41bc833b0232045408e8339066e0f241a6814109fa0cec08a822b0e8105060a080d901ee00c41af82cb013214540cd8bad05fa0abc53a847f0b5514561e3882b0a2a2002115c22b138d066e21c8aa082ff0e0409683790676047406584df078e066c0bf8445069a2064415836d100203c428ac6a718b105fe1bc83390676046408a811d066e18241e483c701b205040bf837701fa00c41a6851511ba091c44c8a7508da32a460688a28a2b20044158cd318b1066e1bc833b0232045408e83390196137c19b8387078e0a441bb81e102fe11140aa8051069a1ec4410882b04021d04125882f03363162100c8210f62014426f806118b20264126819b105d05fe1c0812d06f20cec08a8339079203dc0bf820109fb1c4425bc24719521d9a100c34d0e8208041b344a187920de41e38c630672091c65487fc888b0cdc46e806703d60552065c623078e032a209c1c30cf509e613c8292840f0fd41f78564819700a406587ed10fa134c1038bbc84270afc2b7420782661fb2065c41306f20e1c1c583890942032c42b8207088a0ce445e82290b6e31cc4ba42078fae223c455834f105a343425b8207042625d43cc86f90da20d4c06e44f79196263c18d84f30f3912de30480ed069e1cac49388cf03861e4c54d8b5318222f02250c41306f20e1c1c5838908ee032e32580290fea1fbc3d487fb0fd213e454d87990df212dc3f28c6308b6128406544b788320ce43fe822919051286109857688271284014841301da0d3c5ba882d096e215c277c9c511ad12de3048445117a2fd457544a18052104c23bc34f18b511161238a47096e2bba20cc59919a9))))) (q (q (q (ReplayFast.packedGroup 6 0x234320852b05ae21043c2820306da2ebc00a801709361a3c0f989d3056e03a40d883f316c220b21f9c077113226cc22687f085af0d3c04284770fae223c45585bf09520c8c1bc805b05ce03a40db89d305860aec1f882d708cd03760428477069e255c28188130a0213cc3eb888f115616fc096837900b61674553870f0e2a1c342c783f30cee0b9c36680e90d82037415d8596811b021423b834f12ae140c40984a9025a1f5c44787d911560de4217840110821e1404685cb0ad22d842334401869e021423b87d7111e22ac2df84a906460de402d82e701d206dc4e982b10576172c1f8856908cd0fc61a7820f0efe1afc395430b88c213aa042c4a906460de40948589094e121426586430c7a18ec288813706160214158837d025a0fc42ef834f02521214265813700d203b4255840116c22092200c34f02521214265813700d203b425584010e5a13f21f8c1290b96169c4398125130d04de03483f1179604da185c069069e03b4255848509960664253805b025613ac39a872d0da2235409a872b11fe2a7c4a3830b073a00ac00086e88957132c253880f0d1a2c62095c34f12ae13cc2df84aa8047008c608812a833306740cc44ab80b6274c25588cf153d162629984a906f2016c2c485770bb617242efc6430831176e2eb88b88b93172441545d781da227c2e7c59109aa2c6c2f282008b93229c3e98b608b47066c255c34f0de61e4c25541f3832607ca11cc2390e69167e0cd88d289fb26c40808986895312a41be837f06f62a7c467879301da1ee44258851078e04a45068973033614046088a7b0d9224e2254c4a9096e0e141c183c70252283423b824d1156223c3eb88cf0de61e4c6088571033629ec5ab8b5a896f11dc42b44a9896e183430585e50bb6179c29983c7025228341bc805b0952214442587b919f203b447f85770c7a1b1c36786cd119e215428882270d2623bc39c87930996251c2b8819909fa193c53d8717083912a62ed85e70a660f1c0948a0d06f2016c1c18385049a1b1c36788cf0da6089c34988ef0de61e4c5a6857109fa132c2c484a90aee229a254c60d0c1612a227ec5db09fa11842bb84ea89fb04a409b80ed0c1a182c2df8b38896f14cc1e38129141a0de402d859f10a2212c3dc8cf900d203b42bb863d0c76215428885b1090a132c4ab84fd0a0216fc0cc89d30576168c387861901da1e643c986d10e4623fc25b89468b4730443c687990b461b442f588fe81d3255c28080ed01d106660c98199177516fe4ab850101da070c17880e981d20f5c24d86f08b7b3044076895709fa1404254459f8b3e186221ec0ed049a132c084843c8b3f1e64368824c89d7117c5f788a6895730442b884a9927229ec5ab441b89d22502095c2bb05861c5432786590cee1c5c39f85970a3e1aec35e82270ede12a42ea85d3083613aa011c2bb0586132c242878d0f321e4c3ca82270d861c8c39c8295052617542e98023088601b433786710df61c6420e84eb16b2251c20d851f025612aa2cbc2950526008c03644eb81020b0c275441d81020b0c2ea85d3083a11f22cac511136116264478589112d163e420883f19fa26522c6c19b182215c449c4589911615de32189948ae31404310419b8c1a066a25bc4b70e5515b63048b328ad70c245df88ec8aaf080c3b343218416086607982190641082e329884d04160c622a3c4f316b90cae00580030ef508ce195832d046a08cc51444418436110229fc5eb0ac914e6421820300221d9a031c58500c514662428b15153d13f62798487143d13de10d869488d72ad40c144698aae15b2232c1090da6089c2324467905a281c45e4465989e285a01dc03b07ed1106461894505410d6e4a2823c808f011c022857081f705a41ad80fb006e26da21fcbaf0ecd037e26a801f0a02037a02dc06900b50ca62018328886f121421b405d869a017214ec42d053909762c3825c84d30d3413443898bee0e220b0c4c702c102ae18b80aa886f177c5a4429d81160a72218c0690ef1104e2fd871284b301a412c43db8b1611a21d9c45d07b50e2e1fa8b628713161c4724387840633321c0c4d118090c361b68466819b0c34066436780061bba1a9c5fb076505960068164811f17ec04741418bee050216dc069110909860348bc6838f17dc0e3401186da0042125c1e917b508ae0348788837f01a447e41958c9233820bfc06704dd04d6071830d063504be17880eb837e0f5a065c2f50131018e57585511849010602089a880c3132446b891113e5016e09a80cb00b6018c304897500c21e343cc89230df21b44599872b040a03ac31583d107a616ec16c81b70796092a075c37907120e2c19c82470495037e26a83ff0b22302c2af80df01d62d8a065c13500b6018c06585330c1225d43c6892316660b6c1b3859906a6137c0ca817f025d065630489750f1a248c59987930ea61e6437c86d30c560f442d885cf0af604c411488fd0f7206520bfc9750f261d4c39187990da218241c3838907161ee44258381100605fc032884f0b2208ac130821b10aa20cc1168a630ee905fe0f0815501b203dc190817f0c490e06281807f05e206fc4984261890a09821a9c60912ea1e344918b330f321ea43f783530fd10d9e30489750f1a248c59987990fb6224c42c8353870e065611b819485b718244ba878d1246) (q (ReplayFast.packedGroup 6 0x30a31ac61312790fce1f989fc8c63183c304886d074a2302317c3ed07ce0ea44a946259182016c43f4611847e05fc52545fd822a1abc52545f386b2244c30c45e182d614e22efc6450c79167e02d88c08b1f0db421c818889d713e4087439384060db41da8aa7175e336458f434b91ce253410889d8857f253446a84c5093a17a4242889f04b716442af40e1910218243e08871041e0b9430c89550f321e4c36187530526164c1c984eb16460824177858f170200842dd835501460a0c35b86b90ca619d4070806c810f04d42cf405f982215c40cd870e803b0424076830700d21c7c39486d3044e1b443348d07065e29bc18e813d027607cc15f834b003a029402f8087081a1aa412d45db80d20c24309866a8baf083c172831f0d7e0a5a2e4c117097d16fe1d58115067516f61f683e503d20e8a0acc61306b226bc0ac815b15a9031e6328c66804f0af401383911346266c4d7862b018e07d414040eb982229c4282893914f603aa2d9c343060e183c47486190f1a1e6436f86f9046e2d9c24d83d28b4f236c60342ef852e111c2b3425b84b60bba2d1c61316bd168608e89868b1f217430782150b130f2443a456b890a01a41ff89fd09921d3c3ac87570f6e19ac36888ef0a0213cc2a98555063e020c57a452b8612183c5c545198c1e19aa258c0d518c506ee084822703762fa431f84b08a27259418f44fd86be023431d44eb8b262e6225bc3a1199112a666c888c832f0e541ac81970c59126e17882df0d3d11a62d9846888ef29c41e883d3036a29ea232c3091209113614587c7055510e61b686f7050a33c2209c05b00461ffa1c9c6090c320ec455d8792857b0e4c1ab82bd0c55102665e83b1193110062f587cc87e7258c0fc437d91c6248c6448ba315d50d3e18388f482cb08fc0b24341824e092a16bc04b0a250b062cd8ce080671904321852c800f001c01b803306de060a130c4ff140908e622985aa81972a1c0658270826f263c3a3412b92e623c44764125843631da082c21b197903a610e87be80af242c04c402380b60f1c0118c8100b6008c44b88b30fbe04ac06f88a480470d3c07682d708ee008c63688b705662282011c0ed00d20b5c0118261090a132c25581250ad20df4113830b026e08e41da812d0c1e0c2402b80e916620b042a984f30a020e2c38781050dfa10445374239899612143218069150104de26580ed0565049603480ed05ae098425584cb0c860494667837d044e0c2c09b83b5025a183c1848519166208e209bc4cb090a01a4094863d0c7614442d8813706822d8441743418aa20d021bec6c70f1a27bc47f4239904a226c5b04125890a190c0768069024a0ed409685191312015a092ccc3099601a4094863d0c760cec28885cb020204942d389b110e608e2130c7d3114e222c5b0882b0bae177c45c402381da0b5c01182610996023c42782b38b2228cc2f1820084c3008c42a87d3114e222c1268261119e041c1594341844e238c25683410add0b5e01182d706fa11dc44788ab0fae0c14095882d11120fc657b88a086fb008c25b8477049a0984083888f11561f5c46782b385661bcc52a42d78a462ea432184d912650b3e002840881bf13541ff859116b2157c2f185e90c3225c406f412b80461d643a986f90f2604aa146c0e716f109a661f88a0846721040fdc8a103ab086c4fe41c3860e0c2442341bb8bf6119202bc60f0ad5014e02b8053046506162fd8184836f0ed419c41858c1e132c24284a702120c3c1968b7f08261b5436d846107ea1b8446a873306ae0d644078184833323ac30c418589c2065c2d081fb0a3e1cf45f98b3c82570f4c1e881b7024315c40cd8a7a81d30c2452440dd90d60dec42b408d8b4e0b3c2e5408589f605da011c05b010a1f7c459889705ae016c0428379078e32044378477117e03b403488970fc222cc3ef8129011a129c24284cb0332037442d85bf12ae04ac27684f30a02140c15882b7102e03a40ea8023108a1e141c3808b16020cea011c2b70996121401140dd80b6021403483c7190203b424284cb033211dc45987df07060c1c126810914921b1c36784f3044e1a4c3c0813b0a3e070c3a1408d810a016c45d808d09aa2292046c05b010a0f1c640889711661f7c04685bf01ba2d8441840dd92ae140419180ed00d2225c45987df06f21c44503833b0672230409082290b0a15443a6801709361d74347856f03e60612046c05b010a0f1c44b8c8111661f7c42d8383070a0c1c12688cf0de61e4c04640a787fe2f94278408d81da16340e183d7014e28f2042c08501ba12142658069069e11dc07688ab111e1f5c0cc808d0c1e0df454f88cf0de61e4c2de408d810a12a4034834f01ba121426580ed033211dc3eb888f0fb222ac253832306f221ac09589570562140c40981bb105a09a44208aa70f0a0db40458cd9165214b40468640837704a40dd8711130e190409281ad10e60d84296836d08720a320ddc1290e22261c0808125037621cc1b0881306da299a06ec08508ee22ac44787d701ba0b5e1be837f153e233c159c7930b450376042847701ba1354450426981da016c13483f1036e070c5f140dd810a04b423b88b7069e255c27685031026037416b82b316510b5e0428477069e255c28188130a021f5c44788ab0b7e12a409688b70fb203b4191837900b6) (ReplayFast.packedGroup 6 0x31a093c0ab0022137c45e40d380b62304069886d0c1e0c2400888bd00d222bc3ed841711460ffc5d48619079222e43c68793043a121426487230cd6007c0418547023f14041c540d381a6210c02d810f1182047c31d85b1002222f405584df021e228c30385830596253c0ea411f80b62304069884306f20ed442c83430881034e00888bd00b6230432180d3002222f405581e106da155c101830d0ece01e40c5850900b623041c98507001209243ee84df023e32b448a411f89be15dc2e281270299034e069811f10b20ed42cf411f86862054451850301e211bc1ff866681a70f1c08f83770156004445e8151069a0d0c02d882f10b2043c26f8633118218ec2228a4b011a2c0c06980fd006e00c417e82a882a310a40a888590156004445e89eb1172137c22288a301b2063626482b282a3205400888bd00b623042bb88b91146132428181b8822309645ea87990de229c460885051196044208fc8150a06047c3cc8620823f016c460810f115e224c3ed86f90da213f41bc83b505ba2162088c23d0e1d02ae05587fd1146044440a8503023e1ca439186d10f26268447f4111822220bc3fe802310fe043c3ee801b10da1ff405588a3166e1b3c36688ef11b20ffc27881378bd2096a08fc4d501da27c2088c0ab04ae10a2087c011117a1924321862481571ff41a8882f01aa228c460807b8b221354076860904010046341801080e328d41d8831e8023004421440338c26009a008c07109da004443689730f261e643688309137e1d4c095860f11461644019855b09a21eda019c07109da01a43bc849304b50046451801100e213b442186210f261d4c0ea4011806601a462d87fd0a660044014887f00e213b445788930fba1f6c343806500ce216448a88a308ea16443108a190f3201ec17882df0df21b4440a8bb700fd01ee1b68203087d00ce008810f00d2316c3fe8533005221fc03884ed0c421e343cc87950f2e1b4c37c86d10e721d2c22d80ab043a228c23a85911432174416c82df0b6209bc13b822900660c6c06c807b098a13340a888b902020474197885880f7150429d81b10a2205543028638806722bc44987db060e213442c865b076a16843938acd031a1394019401198b61ff4008807b021f0814055c23b0b22228a03dc2fb06d201c429987dd055e01ec15384570a1a0a1427380b1044622443be817f074500461b48c5b0ffa01c42998455002201ec49b85aa80f70bec1b481df02ea155c03d846a802301c422a8533053e088410f85ab0f221d9c008893680e301c433640a98b2208ea03dc2030fba194a038c07b105e01c442c80ab09f217843ee84171146333c23a8c351086043c436860f0d1202a43cb80f10e96205429d897d0a2223042d78a211171043e55f839f06d209441af407b80e2216433880ab0fba047c45c85af118219141d589d511b901c605584f90bc21f74038881501e22b1c3a3807b1086228c05484750c1e182449f886d118206c41b486450ced01ee27c85e1060e01c440a80f1189a31aa038c0ab00f61784038836b10da1a0434440718156077c338807b068a20bc18384f90bc21f740c3815700e20de40d3863112a6186c198878d0f321e5c372864512461d2c1ac88c1131a21b445c83a109ba2a0a038c0ab03be19c43ee83e3034a262c0a788c109ba01c203dc30709f202ac2f086710372092c40a8111021e2a6c2d7878d11721b7c36a885303be13740a78101134621b41b5818700f6062a087c7dd1182191409b810f108504de0ef836f14b624341f3411189f20722055c5e10a6601a445788930fb621fc0148683026e216427c81110372205412580f30242233c36b82a1079a08c43388069115e224c3ed845b176e295405583d70cb60dec0d8820b0a7221b21e6c7db112622bc09088cf05421b5c07984f900d2228c20f87990f2e1be43a58bb701560f34211441f85e2048446782a10dae30442b8841f010e07d40df41218de61e4c5db81210c7d092e62688d6837303c4626846e826f228c43f84f90d0617840dc881501e204dc12541b98d16328423a887f0d06178427c81110ce222bc44987dd0fb62fdc458878d0f321e5c43686df0da21d2c184860f025626fc49f80f303711a2e43f84f90d161a0c2f086710d1a06c40aa84dd117212145fb87930e46231a346c92f14091a2e341887f00d214cc01480510d0e20bc1768bd88d1313e44b9468780ce292a341c5e109f21884340c79316e6228a2f0c4d1114514e6421853906da062a214c82f199e1e6a03dc1570436085418a8843105e01e403d81750bc20de4214886c8cff08840b742618cb619fc49c424b838209820a3c0b1028e25820d2c18707c606944a9411f8fba0474125896b12c202c408f814b00ca1d9a33fc0e9164519de1f683e705fe0e8a33ac8b909ba20bc31087990da2181c2c18215146a19d2338c6710cd919d610a831e8ce3228c26884f901b202a42f385e5193e295c52440a989f2228c2688475158e1d1c29d8511082e28e405488b88aaf03d407b85568cdb1ff462d87fd02660d4446080d5105d015e1b783a3096e015a330ca350cc61bd232ec0ed19bd195e1b5839f14e5194e03a8079074610fa155c6f708720a140bd82aa89d70d0c18384ea8a73210c1b687dd00f201d403d8539122a336231fcc110ae2066c620402f805e))) (q (ReplayFast.packedGroup 6 0x5f436283df055e0794142829d0131004628d8b350a79003607288d6801713e42c883ff0e0a02aa001c00b0006003401f8015009a1cec008877b00461dcc00b80c115ae1da200bc603005900460068003001600fc00a802d0e7611d402685510b0600442fc8049098a1374302876915e610341ff8485002e1d32024c00d0006002c39d804d007e0054024804b02a606c41c0402d805a0244016800d0006002c01f809300290136016804f009a06ec090402d801a002c001873b005a003400580030ee60034001800b08a21d02016c00d0006002c029877b0e820034001800b0e76049c26e87690022012400680030096002c0168d2703f1014e006800b000601aa01fc00d0016000c02984df0ef61cec26c8769090a131400887cf007e0d1c00e84f080a7034c006800b0006012c024805312d21dec035c7410e421cea029c003001a002c3a0873b001a002c001877305da014c044848300b61d3403587690c8600441a4804f009a026c154843b0a4215142a684ed0fd502362b4808c85bb15a427e42d78ad20fc2000cc7d00010b36503800085830f2c00042638ad2098a15cc56915810aa65cb8000854f30040004145828a0002147cb9d00010a0643c800084fb1064000427b937a0002136ca4300010966523800084ab2c5c000425192ba0002125ca6b000109264e18000848b0914000424184820002123c575000108c62e38000844b170c0004223848e00020fbc5690b3507262b980008377166400041b98ad209520d2c581000105462bd8000824315f4000410f8af2000207ec569082d034e56b80d30fa903062c8847509ae04a4008800d0006002c5d08af3081a1ecc3a680d50c8a0542055c3ff09a213e400f82eb0939014e0068003001602ac3d980fd002a014c0498599000233043e54093801a002c00187730022013402487c50f9e00fc139820506860f54090405380a61f2a048c04d009209d417d8273001a000c112405381fa10b404880530a5a1f5405587b3001a000c0058015085e024c08786450182172c31c41518182000400885fb009a01240dd874f0eda32341028beb0bb1043e049804f009a1f842e68af30afe1f72029c0ab0f6603043e580530f56137409340c1809e01342cc857c80a700045008011001a000c005810f0c8a024c21785cb0182218418780010bf202ac3d9859107fe03f400a84750252035426987c50f9e1d3c3ab86d30e1210945a18052821f03f42168091009e012c29784c281fb03f426c8ad681fb02ac3d987d500221f3c01f800d01a6131426f87cb06560d1c076801d03f1034e00680490096034c3e1896918aa0cac3e58599000203b45c140d38016000c024804b00461eac0a982d703c203f2055c0ab001a002c001877308a21f2a055c0ab01a61eac09384dd021e1f2a093c0490006012c005815305ae077c07e410f809601244b4842d012214b43ea800d0006002c00a85df074a218424284c709f2183c00f40d38e421f2a060c3a50c7502ae2178093009e01342e680ab0b021f72055c7e1002208bc6448d110eb9026e0088353187a1d92035c04f00961302018c44f090500b606c80f10296077c3b0401794a60c4c5f64011998e1eea000c0d310fe02ac00888bd032a160c016846d006221b430788cd00020b6450d400181a621fc00888bd015607b408783eb06f200c4436860f061211b403581950b06049c44987db0f1a1e6436986df0da20d641ab800110860dbc40a80f102b629840fb809b12d2055406880fd002e2e3450d82b90501026e03580d310fe049c018886d0f1a1b4c3cc86d10c1e0c241bc86df06ae0004421836f102a03c449180690fba02f420b895b121a228c42c88c119a618d455988b880030de418480ab01a621fc00888bd03da01a444987dd0fb609ec13e8ced01b203cc071814f02aa000408080bd0d52256c42c822b06660d1404d403180d602ac00888bd01a621fc0ca810f03da0dac1b488151086140c078803107d618c41cf861b10b21e6418386d118d500c6236858305b22862016c06b0156004445e80d310fe0654087812703da153c2a684ed0a2200c4016836b06d2205446880f102a20fac060826d01760254181415181a621fc03483790c620e9430d8981118100b6018810f002222f405580d310fe07b4093854f0a9a139428884ed00d601a43ee886d12e61e343cc86d312461b44016814f020206b40a883eb06f2297446083ab121a2164033822b068a20ba0a8c0ab01a621fc0878011117a1f744a982c0805b21b405580d310fe043c00888bd03da0364016818114c203f4468850f06ea0814007845508ae054417d8215105d05461f5828f055100c60878011117a02ac069887f03da049c2a7854d09ca01ac3ee896902aa06b4068818101fa23442878037006211540a883750d8a0fac06182a9059a02620a8c011117a02ac069887f03da049c0aa80d9021e15344b481ad0fba03041f580c307450306069887f00d6043c00888bd015607b4093854f0a9a139427687dd07b2254c5788675094e18ec298406b8156034c43f810f024e004445e81ed0fba0fb41f382c702a2210c0358953013220bc05d80c1041e05542a7854d01b213b466e867510da129c27283a50a6101ae0f683e707da065404581ab12d23194136806a82a307b41f383ed05f61b1417f814d8356) (q (ReplayFast.packedGroup 6 0x204c09b80270052215c1a189a5052221f45be83ed15be05ec1204029826e05c4409801b00d2074416080290e2200543c3822100ca01e401e826f04860bfc01687f108921202014c1711026006c03482d70052074416083bb00d6019c0b2801506ce0cd44ac42d782e2204c00d806903a20b0409b829116fa077c32b83e301ba022400a823f13210b0608a80f50d5e17f401685dd074e00a20e8c13702e2204c00d8069052202540e8811906ce0b0400a87870bfa00a45be89828583046410f895f0c220ea40144137803601a401382fd05f621f409b802885670bf417a802c846702c412189e712c108b639285e311b2096a0bdc609060e0c9418b89c081bf1fec01380d501be22820b8c0f10a0618843c987230ea6014c450413794960d0c42b405387fe04dc2514027804e204c029886b02df183c18488f480a705bc029887d00360da417d839f07ca0b3455f8adf045231d44ba416f82de009c409805310fa006c1b482fb10ae05c43fd80e502f60f941d288bf03f718241a7417b89de2b7a0b8c05310fa02c400d805310fa0da425b416f80a621f400d8369004e204c17d83ed07c62b7c1cf8609069e215a013c01b00a621f417d817306de009c435816f01f60f8a0b7c01b04060dbc0be830302d205ec33f8014804f0c2401387fb09722332013c01b00a621f41b7817305f626940ba80fb10d6009c06c88ed023f233c3c988cc804f0c24307837900360dbc148888f0fae047c03a804f011222fc42b802709da061c0ab85f2804f0c24307806912e604ac429878d0da61b7c4918026823f0c24307818b030613b40ab8abd12e5037600280f700f205c205ac3b505b9014e03483c700461fec01480dd00a6204c1ad87990f261b443a9846f10ae06dc16b822280a7008c3fd80dd0036080c1b687871142014c45b822d002a088405a40538992121403483c700461fec01480dd11561f5c159859107fe03cc071823b16b2081402987930e461d4c24e811f04b5014e00d862106b613b4409820306da1e1c52d8053175e005405ac06500f202d40b782fe833304544c340dd83f6037442b886b004622ac44787d70b65063e30788e90be606640c7849a83f7008c02d88bf0ff607ec435860f0036292c17e861905821e4c3a982d683f721ac3078205136a26fa0f2c30f0a3106fe0f4833682230f940f4804e8153019c13b401b9082044400d8857043602a445085910762079445f81bf10fa0d3411983c90ea6179c307879318d621ac31083b5130e168424b84670202067c45b41bf83ca2b3c0df41e59082228410d867c837f210400d88570222228410d806904660f243a78609044e22fc1d5833b13d618f408088b70a2213244d840a99142210410d80a882232104450821b0b2208ec3fd811101bf037c45f40a783be0faa00dc3071082006c3fd8347120a1b3446c81fa8037210400d882d0ea21b3446788d90f262104107859313b1006e42080a7060e22ac44787d700360d0c17383850706086c48286cd119e1b043798793052e0f5c04f858c8037006c42040a79082029c1a18347068a1fec416801b843621f41838069037e154464689c10eb21d4c46c8acf0da21e4c63580f11026006c435860f0bde124430f41bf90fa0c1c0dd81bf0c0e2b7c3048162837f22ac44787d7098a180426e8c51116e22844098591003615ac307886a82c70f2445040a7860e210448288cf0de6230c420830703ca241436688d910fa086c0b18c8d04360c1c0df89050d9a236436788ef045206ec1c987fb014e22821c9c87d0f7a2b3c189416390820c1c3de884103ca0c1c48286cd11b220b40b1839313ba0ffc4504393959e06fc11482690ff60c4e3038d010241079618388410daa232c48240fb902600fc0f1836b00ea03ec189818303ca139c54c431381f613b44098203074a22fc01f839f10ae1e1c3fd8a6d0626242422a85aa86270d1c18380d90c120814365831c81f7204c01f80750406078c1b5818b06261e1c07d43818132030414d816706250d6e2818620864b18643c6879911c6248c368831b06862b7c575832519110a362818a3705190d4e10889fc8693019c0a942eb8162054a16dc08907d50b161ee8ab70539097e1b3823d823200b2117c5db0e9e30a2088c7fb06a20354416405d82220e141c1805d0f323044538850501d60d6c387405d8da2017411e88f28107020c079838a81bf1f5c455888f1856037a0cfc40d0bee29bc1e78a008213089c4718b64817f0e7c64b83e7058a067c05f802c820f08bc2a88345060e01a407682db144a2c4c5488109020e1b1c366840f11c6199437f886504be015432f40d7865e0bac0eb80c0801f003c143820301ad0cc614885ac8007000c31741478006051a197c0030ced0cae001899680af000c02b42ab80060aaa189c0030b1d0c36001844c8607000c21c42ff80061aaa01dc00300750bae00185bc8197000c06540b1800602c2154c0031505051600181448037000c00d429d8006254a128c0030ebd048e001812282fb000c37b4127800625e2069c00304a1030600186c48157000c1fb409b800610d204cc0030f8d024e001842a8123000c44a40898006256a035c0031239014e0018914809f000c486404d80062372025c0030e15012600189ce807f000c1d1402d8006026200bc00306da112c22a807902ce) (ReplayFast.packedGroup 6 0x9d613a8277048a08140588c21063d0e8e56f83a18132181a1cfc14f0552046c12280ca85c31344170439380ba073a1c6c663171d0e2e26984f901da16942f387f714590e0e1a88c5a8703086c11d437f80d228ea091c089150a048a1b3c00b11490c8609a8320869f03dc07a874c85df035c160c0490975069e3938b45157d0566288846d034d02a6054802c804b248c36f860904220b942c98b81172633ac3588b6d04120bbc2b38b9b0bd617a40518b2f004a065c60782c102b2056c27a862709c50cde14e83ea82b7056c0ae8304864b0dfc5da417182e205f4016431186de0caa0f8c0d70c7907be15086cd119e23643c989d70ac9073e1b4832f07ca05f401f40db8092105205fc0bf12f501be0ad80db02ed006600c844300dd063e034830906361b1c369838f0a6e285c0f88919071a029605281ce81df0c2403480f1063e1b1c36788e3124623bc24f85e90b6e15bc0f78aeb045227b4077401b8036063a041c01b0105098600d8260810f006c043401d80360072186c01b0935017e00d805e82b3006c0ac40eb803603aa185c01b08ed0c1600d88d2846f006c11b407f803601fa181c01b07150bce00d843685bb006c17942d78036332a168c01b19250b0600d8678857f006c24541cf8036073a15ec01b062109fe00d827e856b006c21342ab8036193a151c01b0cb10a7e00d870c8533006c33d428b80361c3a13dc01b0cb509a60be808884a723fc3f14251804620da019c5f5006500761a3801c849b0adc20e42018b22080211cc6130579065e309819683e70d0c23741f1868e10f20f7c5f50b4507b62fa863483d70d1c12641e78a66192a0f0c5330a15076e299852c800f153400341d98a96001a0e8c549000d069e2a28006832b153c003418783d6001a0bec1ef000d05ee0ec800682e3076c003416d8a0e001a0b1c1ed000d04de2a18006820f136c00340fb88fe001a07cc525000d037e293800681af148c00340c98a12001a05cc1e1000d026626f800680bb192400340578c8e001a024c4d9000d01060f38006804f190c003401b8036209c01387f50e42226a013c01b104e009c034804110ee164c02b88b300ba0d144288049075619140ca807992ce091c19c405d80361f44413405788c2118c22e8609173d010600d8823104d006e01381bb00d2015c3fa801b0c0e13140768041000e136444d88a706162f240fc401b8036001c269801b000e008c27c887716a219143a288b3124615b202bc027037601a402b860715fe226c26284df07fe0c2c003872d09f20afa02bc01b0093001c020c00b1135009e231845f08ba01a42a885850eb5006e32186491166016c43b401783e6324200ac36901ad001e0648027105a22ac44787d7000e21f40118d0d002a017400b86f10d5a2f541eb8a55070a010451f40179196239c09a82a1033615c46088928802b001c43e806900461fec0138d0d01f622fc0b1886b019220b4455888f0fae215c2d08987116e040400a87350eee1e640cd857118221c3c38a86590c9e1bf4375873f0e2e006c00b83d70de2232c09a89d119a203cc15a401b800e21f401383051059005e2428193073a147c04084b3095a132423e85b90821005607d88bf02c621ac1da800710fa0ce411480271a1a032441686b3182d001e00d816310d603ec45f8369074a2ae40038015129205b406083e501f62b0a003c00702c621ac07d88bf074a006c1b48005002e0d8c20d85de802f03ec45f8645000e204c00b816310d6006c142850301f622fc1d280c9004e20b454a80b10ff603e463c81f1017202cc02482050e56164c3314049802e006c0b1886b05160da401e8239055d005e0b1886b00360a1407d88bf074a005c1f080490c79005e07d88bf0c8a058c435801b06d20cba003c16310d6006c00380171212015a00bc163030e21aa003c16310d603ec45f801b06d20e9455c8baf002a0f1c013882d11561f5c1028593000e0a7c0bd880b134a05f442b87fb0e42041c322827a800f006c01b809900f20da401382ab0316001c00b80de81f7058c435801b00b621f41b481a703a2204c0b880fb026e026415583e281330a6404c413782c621ac02d887d03a2006c40981710406069c1b48027026e030404c83e102ce0a6c0c1878704d21fea0e8c0c9004e20b428180f103a22a6a0d3c6090192009c41681a7102603c448781d18f321b4460c41a782c621ac02d887d030f05cc00d817101f60da466c8a99070212dc12840fb80360f7407d417b8036058c4358203053e0a8c1b1816902d6005454c8252826f006c1b482af13ca04da0b8c369065e074c0be80c107420f920b1c0c90612183c0138b8b105904de00d820300f201d400a803f0951037e00d8183061a2dda064c027105a0d443fd834d0192269440980dd8a0603c410a859300e10326013882d069a21f41a2885706a21fec00d809110d6183c10a8162805319141d583ea804f037c0b88813004e006c14881370052215c1a1887d134a2df41f683e301f62b7c32283c501ba18240e880150f0e05ec168802d034e2a4c0c384c509ba228427680c9116d05ee0b88813003604dc013802910ae0d0c4d2829110fa2df41f68adf0c1205ec0dd8271040a058a0e8c1711026006c09b80270052215c1a189a5052221f45be83ed15be087c0e8827102f606ea0e8c01b02e2)))) (q (q (ReplayFast.packedGroup 6 0x95c0cb8b2f015e16c42db85b504da06ec4018001072207b41a3835909c21f8c01b8761018a057c34c869b01d20a8c2018566809f23343ca87390f321b443c689230dbe1b4c307830900d220243d683c704ae0e044df831b00c608140278817032e2cbc01980af100616dc136404f85f6191409183e506f2013c1ab80b30549048e1f383ed075e0a7208ec2c30425046610d856681ff13a40d481da81df0e14196407f8da21be411b812f14aa0e1403f40db806626fa043c5711822021a069c60b0c1a0a2a057c5d3015e1742061c39b0ba6174415b80af815e0b7205fc29d00ad02ae1148ac90445029e0998c5a80c720ec0058063107501ae05f8abe80c701ac02e80ab0c0e029c40c81bb1886018c0768b1b14022e0c2f2874f107e0bbc50788448157012441f84851076131403187b5015620640618833003b007427840c3809220fc242883b01b6018c58d8258815720ec053c72100c501ae128806380c6030c03540638fce018c40c80c30b2602ac41b80a7055a301c3ac87530da21e4c06989751089034e04c860700c620645c78833075601e2055c06310462062053c7e700c6030c04bc09903ee181a031c0a700c621142ff809680c702ac05385510b06016c2db88370186058c02e82ad0c122e9403182d91415029e05380c3801620ea055c0ab107502d624284c70a2e0952055c1bb0016029e04c860700d7009c02e806a812f20ec04b81bb0c0e002c04c4097907603f404b883f00160bba04bc83b055a20e43da80778992103403485870aa2002c12d809914660e24585874f0eb21d4c25780f303ea11c447186d10f260c5c234808680d7211402d8836804b25d43c687990f261b0c3a9802480af015c0b883ea809b1b3c36688ef11b2302a01ecc8d129e0b2a01dc29f18a500a601484dd005227fc01489e301fa088a01ac0350052047408389e30486088c01c802d035e03f4555403980ce061c0a9403593d600a6053803d005208fc0db8869006a0fec08a4035805208fc05381b717ba1c44001828f078209f2014c03d014e00a404b8687007609cc0dd80a70052025c343803d007602ac01c8273006a000c661804c805300f401480ab0072029c3438223048600d400180ef009b227c148887b016a204407f82ff01320552014c223006a0a44053819901a600a201ac03d014e000c41f80350332034c5258cc305fa0b3c217845300ee0dca01ac83f007a029c343803b015600d41378959056601ac55b4035907e029c343803d006a013408c881105fe097c17e80c30892101a08cc0a7044616142a88229007a0fec08c80690abe1d3c3a988e30f2631bc31085b109fe009c3934119844600f41fd8869022b16142a8860f142500f6053803d149503fe1cc894f185100f6077889f0376029c001887b00ce00f441f80b51022077409287590ea61b443c98771073202640aa80d913de31aa05ac1730bfe0ddc05a8028807b019c045889f0376029c001887b02ca0bf408a8959044201cc01e82d510220b8407f8027030e0cd43f8863b08da16c41ed411580ce227c3b4811501fd034e06980a681ff180c0a9800b030d03be44f80a700160264013860681a70b542fe40a7800621ec02d88ba809b0bd4481403780ca32e2014c869102220fc07883090601000e13b8003023a13744b082ea800700a444f84850006034c2a88037009a1cec0fe821f0e222afc41d83ab114a08bc431404d81a615442428029022a16fc4b0897b009a2294058886301ea054c2ed880d01321c7c0b0403781a600a453f8003006e08840268119053a00a441d80d30aa2000c1028585185227043a788a511c60eac32280a707ca069c1ba404d92c202c40a54029805204744b080ff01620522014c0ef023201340a380d3053a00a415c84c50202000c1028123081a29bc1e78c76824701340778119053a0264001820501a60ffc2a885870ac61d5c3a988ef0f2627ec40886570d1204b2026c12303d20132091c00301de046414e820501a600a44e084af117503be4b080b101fe054c26280ff01de026207fc00304ca019c044833e81df2584058814b16aa0cf411480d912f604b44b580d301de050445d40ef81a6048c07f84fb0572036430980ef081a145c5e64123869e2bcc16a40ff84c6205a077c4fb0006081406988bb0b1603ba001c0d3028a04ec0018229047e048c13b81530296036407f88f904660b544088099064227e43ae4233824604ec13b814989ba054a07fc13b024609dc0a980ff0131048e001824302460522001c1230276000c16d829d07b22ada0a4c119066a275401640ff828a034c07f8366827704ec11941458246292c1d589d4824719140a482c5045208fc12183a90162048c1a483c7028a2b7c1a7881709fe18843c9872302c1051602e860902920b14114823f04860ea405881230692145c0698af3164a1e8c39b81448693034c16a864500ba204445d84ff1905048e08e834902450ea605881bf047a053a162c2c504de09de033804d811201320a4c14901120f74033827682930cec08c8149053a09de30282768643322445d414599122292069c14500ce034a17cc0f107e505160dd814485b709bc119806705b505ee0c3817b0059017e473832100bd04f6246810b095904ee17c80b0815b14f4056853a814b04ec052813c874f15440dd83670745) (q (ReplayFast.packedGroup 6 0x28040dd80b902be03d407b87730002090411f82c904e1057e3a9887514020c1c034825f082a21ec09084c916e62662035c035043618241e4809900b601ac43a40d1817200ca035c21b12ea1e4c3a982070f321b444e0860907920174303858303760a0413187c9009a0094019812d06d601aa057c06701a2325203bc1bb021d01960ce80ae805700ac0dd404d904a2e3c427403586ce00d402683470ffe0d14418834311020c1c03488970fbe026456f81630746160c0dd8c43114a0ffc1d38a0100ee1d3c45d86d3097e1724080811b053a0fac1bc833304520194102826b1842144a032c035009a0d0c440834510620a741a387ff04de019c032802d18461d32026c04d0b222292075c6f30f26295428280eb070a0c2a026c8a5009a1ffc1b3803502be220456f816307460ffc0da88310b4e2e3a0dac3ff110200d418383a70376096c1ae875903d21b441f6846f032306dc019415f86ce013401a88970fbe0644378815f14aa07140da8385072d064601a8307112e1f7c46588e711ae0c6409a857103363044079820d0609057e01987ff006a1bc436a815f03d60e140c8822a82bf02e41e38099006a0f5c1e982ed05ce0de40af883110de080c0d5834f04720554064816d00ca08cc3a641eb806a1bc452a876f0fbe0c341d985d8838b07cc47880ea809b03b401a81eb114a13541ff804c827f07141df813e82b32edc13d403586ce0564418885b041e1ffc04c8035051209e406c817b0c6621bc3078cbd00d21f7c10e820d062a0a44452417b82f605540a7806704790a4620685510b0a233430781150f1a0ff4471866b08d20afa147c58508110a2601a8285894e0a1213cc85b02b220c401a84a704f20a1620a825884f30564418885b006a16145d388a4841f04a41078413110109462f685e5136a0c6a107c1591062216c02e88a504fa03b42e741599046037442d8159050a1ffa0acc033110205640db825106ce2b7a0acc88103be0b9410783310b260d2c3b7815915a616c4236828901322b7c0ca84ed019205b431084590f3216a43618278851325444524287822204b2131c5030cc10106020803280f318543d740338066200403c82850fc501e6019878b100201e44018b8f0d9a23644fe880c80f3098c14383ab0c8a188c1e38033101a002c1d181f700f10a1e019878b102e18241e4880c850b0d443e84263900e00cc4118800817f03a413d4033850a00cc403805b102e008c3f188090f5a009c04c880d0c0e0ffc62181bb00ee0bbc408403380662014142805d101a07c405f81bb0c0e02640c787e2817f02fc250880c83e307a413140bf850a017440685910066201440b83a5017e07c408f8810850b002c406427782660c1c3de42738ac21f34136c591104909960768503094a24440f5418f87fe03b410d818f09e217b42f48b8518d5063e10d87290e4a1b4446c853f18d505360768347031d03be08680ee8117022c0a6425d861201a430784f90ef1071e01187f2834f31dc3ab87090e9e089c1ff840d095e132424281c70132108429a825c803b133c242801c82eb03c40d340d5880a0352031c17500c500de01b806284c70e4c03141cf839e018a12fc39f00c509561888062802b0054031400f801e018a129c2b300c5049e093806284a30cac031424b865e018a0b2c16500c508fe14480628197032c03142038406018a11cc38700c508ce4468062845f224403140c18182018a116caaf00c50246048806284472a94031422193b6018a10fc291129501d603a806280e701cc03142138536018a0fec2f700c507d6143806283d30bec03141dd855e018a0e0c29106e906de1b7806283570db403141a985220dc202ac05505c505d61b78174834f140c0d384a4822f077c07a84dd022e053a0d3c7230f262da204ac09503ae0aa20ccc28500c5061e4248029103d057e1bd899281a3054c068815482b30b942e9414985ae0b7c13d408981120f9208fc551023d051e0ea88db08c9051646d8b1c823f280408f874e82832e244df413b80461fe2097c6d1166d049600587f28247131c4c6409b80461f92049c09301360782063c099018d02b667380ad0531007e1ff8609003e185c2f4896c823f17dc206822711c62e540e340bf8c8a06ec31e824b01be02fa088c36900c5041630487930ee21e8430b85d10c5213b40ac40c5899212141ff849d045a007a059c4ff038224c2047c4c70939015e1f383ed078a06ac163802c8057183c1e382570aa2161402b86190f1a1e5447189230e7200ac2db85f10c562cbc0238395015d00ae3078cbd0b0a154430c87930ea6157c01581310f1a238c3ef80690612083406a866a80af183c082404f8b6e02ba019c355009e0dd414882fb0066031440b8645009e0f1c0598803022206ec303824b101a002c1d1804900ae1f8c25a8379011d0446307830900d220243d68551119a32f43c68793041a0874471866b0ea6157c06ac55107fe100c17940b38612047c40b800301aa094a019c2fb05220c2403488090f5a0f1c12b89750f1a1e643ca86d30dbe248c36887390472065c06280b3015e26fc18d85b7006609b4401404f809e03162c8880c809f23343c98753009e018c0ea880c809f013c1e382fb0166205c32280d50222048a059c291119a1e5439c87930ea61e3449186df0c1e0c2403488090f5a) (ReplayFast.packedGroup 6 0x57c0db83e901be03020dac15f036907160af81b6824f049c13481be8113049c0e981e3018202220dfc3e507ce07f40b841a782fa2f420d2c13d0675065e0cb8338834306840ce4187834e061a0cec0e102ce0d82039c159036900be0398455089600bc0ee419982b22b3c1f5418783320d7a0bac1970369048606381be821b086c53e410587fe05d207fc19f033a00b207ec159036d032e0ef83ec817f08544d38c068163069c09e824e815308541c640978b6216dc09e81b4811b04f401a808d06bd01962db878d0f2a238c4918739118a2c940328aea801f03840fa800f02d60d92047c0ff06c100d609e803480f716c40da4051890a023a00ec01d001621d200ec01d103e014410a8adf0c121622028c01d00a201ec04b87ec80a301ec3f6801d103e164c10a826301a20264303887507fe27f43ab870911de02a4153887b090a13240fc849d01b213b40aa819500a214a2054c84918be0c1c10a8875134e27f2040c1ab037e0694063841480f700745ff881e803b21d4005887507fe007403d8081009203f42a8859100d217fc0c985b704b61d4c0824081809215443038adf04b61824507874e80f7007443a81bb001601243038adf0c1201ec3f680ed09aa080203dc00b01620f2400fc2050436032c12982450151007603d887510e21f0443d8415003a13243f6800b010206ec1d18121021e182400f82450a0213cc0e2859d0516063460183c88103132408e840d020e0e24040810b021a08d423c80be80f721d412b884900f61fb40c384a7082a09640838a23071101ee43a80ed00f621ec20a8b8304b101ee43a807b10ea002c0e0c049018e2b7c3038c430975064e06382c08307064c0db417382e60702019c183006506260c4803281930324019416d82da00ca0e9c1d3006501d603a803281ef03dc0194181830200ca0f1c1e30065077e0ef8032839b0dac01940f581ea00ca0b5c16b0065059e0b3803282d305a401941c58c46173201ac641006906fe31c8034836f18f401a41b58c7600d206fc0df0069009e01380348357089401a41a7876e00d20d0c3b90069067e1d78034833b0eb401a4197877600d20c9c3bd0069062e118803482bf0e9401a4159875600d20a6c637006904f61da8034815b191401a4011802202b208fc5e905e5029658c80a480ff0d0c03f411d8b0e069a08bc023029900f62c2803c80af17dc02b410986120d72006c347001903be2fd80ee8117068404541078992067a05bc5fb02790276088824a8033027400c402b8b4200aa018c0b7006103ae28180f103e6233c33383ef01d503e652a81588087010c022837f0f7103860d5803280370d0c00d40db80d2183c1848b3081af2ee430c40c781ae00d2061c16113f623e205cc18b006502d6034860f06121a12059c30701b623b200dc30706f6233400d82370f3102c608380f91399027e2018405057902062a8858707fe2c2a02fc05b006a12c417387ef0f52017c378876f07a20f5c0c980810f321b443618219026a082c339809f0166116c13d82bb0586165c23985d4813f02043cc86d104321fbc3d4813504161c6c35087930e461b0c173805f0de20f441eb81930ede027c0e6827b0a0603c415d825109460a54223824c813f02043cc87ef0f521b0c173805f0de20f5c04f821b052d020617387a90fde017c37883d107ae064c3b7805b18221884466857103360d6c15182b509f21a8c373876b039a0204625839d0786170202fc8cb00bd025607684cb090a2874524406b80b600d41fc802701320bbc3b488230e82181c39d8583023e06ea031c00b1049015e2068108809f086c628404d856e174a015c03500b601a4015860918921e343c9879511c6248c3a98739009a15442c285b718522c340238b2515d626742e9851b023a11ec16e404d806a00ac3048c490f2e1d2c3c987530e461e34491800b09f201a4026804f0b060a0409887c9113e32bc10b82090a2e07fc00886510159013e01a802b0c12002c624878d009a02d444f404d809e00d4015860918921e64368878d1246002c03484a709ba013401481bb0c0e079c0f4884f006e0c1c02b803301e20c7c13a820500ce09c41228241016200b439d8a8d0a2206bc4ef8287045d015e0dd81e9006e018c08b83790e7618ac2d88000809b00d4015860918921e64368800b09f213744128593042a01c428a804c809f00d4015860918921e4c3a987990da2002c10d8207009e015c035803500b6038440f406b8f9201344128b21004a04b202bc0350056013c00585af11f2182462487930ea6086c10387990da21e3449184f900d200a40dd860703ce1f24427830718d6036407980e3191e06fc04a8555005a1944158824505a20544174847b0b621872027c00b0b5e227a015c06b013202e402e8607002a04b4015805d002a04b41848035119a1e3436f80691246065c59787950e721e4c3a987230132181c0b1804f006609540db822100ae031a027c58300b603c4281826300a6085414087b1009d02e601a806b00b61f044ba878d0f261e543a9873901722124061881f042a1f444fe8c588187248c01a860900d2016c14480290aa216142db8b2515d612142ed851d018502e601a805b12ea1e643688b8f103e1e4c3a987230f1a1b4c30488750792081405c803301e2140c02940b981321d4c01a805b10ea))) (q (ReplayFast.packedGroup 6 0x1ae0af812d0c1e03fc56781a700b30a340c84057959e21540d3889f07fe09940c84031801e031c265801b89aa227a007c0c701be00240038acf0036003c02b8031066e058c020807f0fe5015e004800701be006c06380ff029a015c02487f90fd21fcc20a807100ed015e0038009018e037c00d80ff02be04b4007804900ab051c3f9404982fa00e2019c17d098a02bc01987f880372b3c0ac8171066d003e00380df053a031c567800f003600c419b8163026e181c2c181bb01e22e9c3f9400f81be0a7456781cf038604b406380ff02fa069c0078191006600e408287f280730264057403382fa131405784c90fe500c63fc8163066d003e12b87f911161f4c00781e6803701040c883e88013002400d821b0076098a00dc009000e2b3c00d80dd10421ec440d850301e205640ce81bf1056044409683090c1e3374007828d1545006e0038acf060e037441087b10a0603c400787e5068e0254095882b02ce04b2007c0f10a0601a456783c7002a0e8c09685830c1e3374487820d043a1e343c988e30e461d4c02983290502047c1694009801e002400d818f1049006e004800f06a2086c39586cd11b2086c00d85eb04e50026004800f0062001c56783c70fca00cc40d4031800e2b3c1e380b9025a00c43f9884f006701cc1d140318c1e0c24172821b00d20ffc1a9874f0eb21d5c3a980db0da21b0c477879319da2d4c30f80f30922125c279827f0cd601f4041400980120d1c183800f0037086c48286cd11b2081c01d821b120a1b3446c810d00b22c8c08c866501da063c2798405104a0aac02a8bf10bad0026007800700822b3c1e3803b003602640b480b9074604b40fb860f043600241e4828080130c1c03483450ea202a405f86c709da13cc28083ff080a123c24a822703ca07443e4889f00120c0a00dc3070fca1fcc1a283ff017d003e003801b001e2b3c0448ce2801f006c003804103220c8c007812d18fe2b3c01880c701da04ac276804903a100c6003804103220c8c007812d18fe0f1c183806901da2cdc018812b0d8e1b3c366882b11161f4c27985010da61a4c46c82150b2602fc470838f042e08245918495014a040c182403180d203b42558116805b233409787988037001c567801b03ce009e04487e880370c1c00d87e5068a164c05f83ff0fe5006e0f38006801f2b3c0ee40098a2202da003c01d0046002402f8009001e006c003400f800e003c013809904fa00cc10d817b01b20a3a007c01d000e086c01383a103760f0c42a811d109d002600e80070012009c024800f0c0d006e01383a1001f310c0c94009804e003c09d8009038e09f42c883ff0992280408a874f00ae04b2004c13b00461fa43d487ef141a0c1c00d80eb00121644066823a801f003c04c8033006200b401c806704a605ec06c83a10b0601a413e828f040a01ac1ad878d04de0cd4471807b015500c606f8182801f0e842c181bb001e140c31087990f261b443a981f31402213a007c0d100d2008c00784850132181c0dd8551010e13b40e8819501be00c404b812d0386183c06b409781a203840c38189005a29e401c4087890a01a431080c50f1a1f24427888303ca0d0c004400f90aa222c3e983430036026411d812d0c0e0814070800f034206ec0c38253037205fc016407f84360be2038c107064e0e22019c243032d001e040881f000e03c401187e5013201a401387b11042140c1ad878d0f321e4c471807f0e461d4c40d80530c0e160c140826306521544106821d023e02d440e813d012e10ca003c007010e009c6308c6301a202643038583016213b4019821b00e2036404d40b1804e0264303819503a2037c063882b0162055406c818d104902c605e81f7005a062c0ba4033903e009c63180990c0e160c63087b1104213b40b680c90c422cac3c6879311c61c8c3a9809b01b20604029832900e200cc140820d043a04b42a8811f0169026e6318c61028620ac0628c58810f00741a68007800e020404d881e8103208c00e4007800e0e0401dc59304d9001e00e8099004e001c303858303ee0a9c41188210f622094415823b031a0c540664007800e208c40d40078132009c0034009860e1214004820d043a00ec36388cf0da61e4c077819b0ae2304415183050d36038c08580ce807708741068307026a03a4043878d0f321e5436986f90e7203bc52a827b05e20f5c1e88c4b06f201ea004c485060e01a4150823b03de1b1c46785850806156436982270cd61e4c077860d0c16034c310803b0dfa12542088bee800f0c1c0688129104620843d888250036164440e823b001e033441580c702422a340db81d1000e16c43a080b102da032423683db01020022066c21d07fe01a424284c9018a03345ac8501060603a406980d682e305645428170833b2b3c06380fc82d32b3c1e383a303ee04840e4819282cf031c0e2407382b201cc19c81f7048d015e09e81a5067204041148056817702b41f340b980822b3c0af81cd07cd01d6070813d011a06740ed4033827a088a017c0e100ea00bc01980bb02aa052c26e8a7881130644044402f80ea02e4019816b02d20784116802f03d5024e0ef819107c603040b3836303ea084c019818901ee03d404941eb83ea024a0f3c0ad032205960ef83ed07ce067c060406b805a02640bd806701ee03d40b2806a83bb) (q (ReplayFast.packedGroup 6 0x3406e881a801f07ec002400d80ba049a001c16f025900060008069000a18240928c4909a604cc076878d0f321e4c3ca838b16f6227449186690ea61ce42ae83ef0806121c2448b19002e04fc6078261009a18aa000c063000a016c00e8003001a00cc0048307037607a4002860909f2002c624878d0f321e4c3cb89230da21c8c3a5800101e20584061831f113e007c0eb811b097a14440d781ed050e0f8a000c00903d206ec01b8069000a06440ef822f02460de447c889f0c5a18ac28885b109762a3400083f8801b001402d85850aa200740018009000a182427c800b1892320c0228065109d0026002800d001218242c982e5042213dc2f583f50aaa25d46758b8107620c7c3c98443014600843a981d50f9211f4071871c801b001430480090b260b94108806909ee17ac1fa85530aaa25d46758b8106962e6c1d8831f0f321e4c22180a308ea1d1c3cf85bb0d861d4c3e48ae105260464012828309f21ad424c80108013001402d801d0c1225d43cc86d10012017410d8cbd001a003c009c82504fa213a006c21b197a0c8c0078281000e008a004c0050c12016c00e80630012003c4278003014e0492004c0050c120034007800512ea1e64368830718d60364304821b197a06ec02d801d0f261d4c10387950e721e3449180690f9213e43f985af0012038c0798c8f11f2077c44f855505521944158824505a20544174847b1945003e10d83c880130c1c004400d84ee0012004c0f1121e23c4635400780ba0e82002c009000e003c0028013070603940de84ff120218843cc86d10d3a00340bb8157015a213c0ac87c90032006c096401989fe18843cc86d101ca06f434e817902ee1e34034860f01b6298403781b302ba0874106802909fe18843ca87390f3219a43c688e3120206f41e3864d0cde00ac140860706761314080892b003204e2015c5511276219405082dc805315745bd401b82220d82009c005001e064400980bb03a6030405683e4802706440cf80c1015a00aa004c009000a003c00980dd015a022401487e9025a0d14295401381ba006a004c035000e0494002800f001204b405680148013001c002800f0026002201cc43101aa157a009c1e9015a03c43c182050006002c4278bf70f261d4c39187990d3a1e3406d88e30da6183c51c88f9041a0874184806909fe004c0d881d7010a00e419487c90c0e0a040ad811f00f100e62c18585003d004e1f5837901fe019c137801302a500d6002800f015a06440b2802b03d21f92018c19103d2032a00dc00503ce003a002c00501ba001412b821b001e001c0568029007604b4172860f0f062e4c4aa8a1b07ea1554010847508f611cc3e4806d01c61952002c009000a006c00780ad0376181c262804e800b00240078007015a00a409680050cba0492002c00f015a006c0dd800703be0c4c57f8241000a0fac0db833704ce06b40a580f701ea002c39d4005801e000c0cf80ff053a019c10f800501ee0d02015c3e507da078c07f402982be07340da81b707ce0f940d1804a80471fcc42783471455006e0038c2d1851004e08082290665003e0078007002600e410d801d004601a402f801b035200ac014813d098e0cec1668101185200f43a785b1044e165401a402b8026001c0e5884e8037003c003801300720074011805f039600ac096884f0052006c242855104b900ae00780130046017c00381cb109e00ac09e8031059900e6275801c8063023c0464013803a008c009401b850a00a2009c01b0b221fcc00d8591003a003c003803906862fdc3c98723002605840184039807213fc31087990f261b44391816108de00c201cc0430027004c01c812c80872fdc3cc86d1026a1be422d878d0da601a418382a112fe03e444180e880370074007800700162fdc3cc87930da21c8c00d816103e6071c018c029109d006e005801b025a00c41a181c70073183c1848bf70f261c8c3c6822709f201a40198029094e131c242805103fe203c12e8079013e154452f81bb08160922019c00b109d00c65fb87950e7226e43c9875302621e6436886f9001608ec09a87c9064a03a40a4401b8016006c1a181c700270384009884e80372fdc3ca873913721e4c3a981310f321b4437c878d0da6002c11d8135038e038400d8013827a004c01580750599006e02180e901f2213a009c13d02d60d82007c0810013018c003c009000e003c56780fd159e06dc567837902be03fc09681a70c1e006c00983c70382321403d805880270f1c0e080490c1e05f420a8acf00661fe43f987e9090a01c41ff830f03762dc42768b73021e076437181ab01f60d6408980128037057c56780ff034e00e40b9803101fe0f1c0e0806b0036015a01cc031159e03fc0d383c70382064403b818f113d00c60af812d159e03fc0d3817d078e0704018803901e21fe43f980610fd100c60c8810903760e8402a400f8012001c06f829d001e05c40cc400f801e002400380df053a031c567803100e60fac0208137159e181c2c181bb0aa2321407383471466213a039c031001e002400380df159e0cdc02081370c0e06ec0738073025a07c40a28c2880e7140c0954031801e00c4039807b868e063c4274073800e057c0968031001e01cc03bc15f025a0de40c28147109d01ce0638147113d00c600380ff001e031c004803100ae) (ReplayFast.packedGroup 4 0x600041c1800100060374092800500b6007400081df000e0d14006800100120854002805b003a0244096800309f225cc3cc86d114c203642d7800b11f2237c0a7400d8066000a003c00500b600740ef80010012085400184f9028204b40498091007e00bc06c800e80030004001c0070012001402d801d00ba000c3048011001a03c4281890f0f1a1e4c391875300a61fcc1a3884f06fa004a006c05d03220104044800d18fe1f92008c0070012001402d801d00ba000c1a2835101ba009a003c009000a016c00e805d002a04b41848613000e160c034801712ea1e343c988e301b61c8c3a9801101e2140c1318053041a0a042a8804700710046002800900b6007402e809902c606440188010802f0024002805b003a017404c816304ae03740c8801187da06fc04580c080070024001800500b6007402e8015025a0c24309801112ea23d43c687990062022436986df1246036c36887b10166206a008c009000a016c00e800300ba00540968309122d000e002805b003a017400480030022010404e40118012001402d801d00060644020805d001a022409681c3122e00b43f2400f800a182430b87990f261b443a98401063900360f483ec8007001402d801d0012000c088800f03e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264373 : (runProg 6 (evenMask 217) (s2264373,get4 s2264373 0) p2264373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h30 h42 h50 h56 h58 h62 h64 h90 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264373 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3960,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),(R u42 Z1727 42),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u7 Z305 7),Z4078,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),(R (R Z2058 u100 100) u120 120),Z3388⟩,⟨Z493,Z1225,(R u62 (R u42 Z2346 42) 62),Z3652⟩,⟨Z697,Z1557,(R (R Z2646 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,Z902,Z1839,(R (R u62 (R (R (R Z3184 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4107 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1115,(R (R u42 Z2141 42) u58 58),Z3471⟩,⟨Z535,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2411,Z3708⟩,⟨(R u71 Z739 71),Z1581,(R u37 Z2719 37),Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,(R u37 Z1907 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1148 7),(R Z2221 u123 123),Z3531⟩,⟨Z573,(R (R Z1393 u89 89) u123 123),(R Z2461 u64 64),Z3756⟩,⟨Z774,Z1603,Z2832,Z3909⟩⟩,⟨⟨⟨Z178,Z4052,Z178,Z178⟩,Z995,(R u37 (R u7 Z1973 7) 37),Z3331⟩,⟨(R u26 Z446 26),Z1193,(R u37 Z2291 37),Z3591⟩,⟨(R Z623 u5 5),(R (R Z1496 u89 89) u125 125),(R (R (R u50 Z2563 50) u54 54) u58 58),Z3789⟩,⟨Z797,Z1652,(R u57 Z2922 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3966,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z868 50),(R (R Z1763 u106 106) u114 114),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u57 (R u42 Z2074 42) 57),Z3425⟩,⟨Z503,(R u57 (R u26 Z1242 26) 57),Z2370,Z3658⟩,⟨Z702,Z1562,(R u50 Z2651 50),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3989,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,(R u101 Z1889 101),(R Z3232 u64 64)⟩,⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1125,Z2191,Z3505⟩,⟨Z546,Z1359,Z2420,Z3715⟩,⟨(R u71 Z746 71),Z1585,(R (R Z2748 u113 113) u125 125),Z3895⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4035,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z956,(R u101 Z1932 101),(R u124 Z3309 124)⟩,⟨(R u1 Z392 1),(R u71 Z1165 71),(R u42 Z2225 42),Z3564⟩,⟨Z581,Z1399,Z2484,Z3760⟩,⟨Z778,Z1611,(R Z2853 u120 120),(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4057,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1003,(R u101 (R u71 Z1999 71) 101),Z3339⟩,⟨(R u26 Z454 26),(R u56 Z1198 56),(R u101 Z2317 101),Z3611⟩,⟨Z631,Z1528,Z2594,Z3823⟩,⟨Z801,Z1656,(R u57 Z2926 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u50 Z877 50),Z1788,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z327 71),Z4090,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u42 Z2124 42),Z3434⟩,⟨Z515,(R u57 Z1253 57),Z2382,Z3666⟩,⟨(R u7 Z710 7),Z1566,(R u56 (R u50 Z2659 50) 56),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u101 Z1895 101),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z361 71),Z4123,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,Z2195,Z3512⟩,⟨Z557,Z1366,Z2434,Z3721⟩,⟨Z758,Z1590,Z2806,Z3899⟩⟩,⟨⟨⟨Z141,Z4039,Z141,Z141⟩,Z966,(R u101 Z1936 101),Z3319⟩,⟨(R u65 Z415 65),(R u71 Z1172 71),(R u42 Z2234 42),Z3570⟩,⟨(R Z596 u92 92),(R u26 Z1408 26),(R u57 (R u50 Z2490 50) 57),Z3776⟩,⟨Z785,(R (R Z1628 u30 30) u64 64),(R (R u56 (R Z2880 u54 54) 56) u64 64),Z3920⟩⟩,⟨⟨⟨Z284,Z4065,Z284,Z284⟩,(R Z1018 u92 92),(R u56 Z2023 56),Z3373⟩,⟨(R u42 (R u26 Z459 26) 42),(R u56 Z1202 56),(R u62 Z2332 62),Z3615⟩,⟨(R Z651 u69 69),(R (R Z1548 u90 90) u126 126),Z2618,Z3828⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R u57 Z3010 57),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3980,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z881 26),Z1819,(R (R u62 (R (R (R Z3180 u30 30) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4102,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1103,(R u42 Z2132 42),Z3445⟩,⟨Z525,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2389,Z3690⟩,⟨(R u7 Z722 7),Z1572,(R u124 Z2682 124),Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4003,(R u65 Z70 65),(R u65 Z70 65)⟩,Z940,(R u101 Z1901 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4142,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2214,Z3524⟩,⟨Z568,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2442,Z3739⟩,⟨Z768,Z1595,(R u56 Z2813 56),Z3905⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,Z971,Z1957,Z3324⟩,⟨Z440,Z1182,(R u124 Z2255 124),Z3577⟩,⟨Z602,(R Z1470 u30 30),(R u50 Z2544 50),Z3783⟩,⟨Z791,Z1634,(R (R u56 (R Z2885 u54 54) 56) u64 64),Z3926⟩⟩,⟨⟨⟨Z290,Z4069,Z290,Z290⟩,Z1023,(R u56 Z2030 56),Z3382⟩,⟨(R (R Z489 u90 90) u106 106),Z1213,(R u62 (R u42 Z2341 42) 62),Z3619⟩,⟨(R Z678 u30 30),Z1553,(R (R Z2641 u113 113) u123 123),Z3833⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z3014 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z859 u89 89) u113 113),(R u50 (R u42 Z1729 42) 50),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u7 Z314 7),(R Z4079 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1049 u5 5),(R (R Z2060 u100 100) u120 120),Z3390⟩,⟨Z496,(R Z1231 u120 120),(R u62 (R u42 Z2348 42) 62),Z3653⟩,⟨Z699,Z1558,Z2647,Z3853⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3986,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z912 u90 90) u114 114),Z1842,Z3211⟩,⟨⟨(R u7 Z338 7),(R Z4109 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1121,(R (R u42 Z2142 42) u58 58),Z3472⟩,⟨Z538,Z1341,Z2414,Z3710⟩,⟨(R u71 Z740 71),Z1582,(R Z2722 u54 54),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4012,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z948,(R u37 Z1909 37),(R u124 Z3296 124)⟩,⟨Z386,(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),Z3534⟩,⟨Z576,(R u26 Z1395 26),Z2468,Z3757⟩,⟨Z775,Z1604,Z2843,Z3910⟩⟩,⟨⟨⟨Z179,(R Z4053 u100 100),Z179,Z179⟩,Z996,(R u37 (R u7 Z1974 7) 37),Z3333⟩,⟨(R u42 (R u26 Z450 26) 42),Z1194,Z2299,Z3593⟩,⟨(R Z625 u5 5),(R Z1497 u125 125),(R (R u50 Z2565 50) u58 58),Z3791⟩,⟨Z798,(R Z1653 u92 92),(R u57 Z2923 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3967,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z869 26),Z1765,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z320 71),Z4087,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u57 Z2076 57),Z3427⟩,⟨Z509,(R u57 (R u26 Z1244 26) 57),(R (R Z2376 u106 106) u126 126),Z3661⟩,⟨Z704,Z1563,(R u56 Z2653 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3991,(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u101 Z1890 101),(R Z3233 u64 64)⟩,⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1126,Z2192,Z3508⟩,⟨Z547,Z1363,Z2427,Z3716⟩,⟨(R u71 Z748 71),Z1586,(R (R (R Z2800 u114 114) u120 120) u126 126),Z3896⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4036,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z958,(R u101 Z1933 101),(R (R Z3314 u120 120) u126 126)⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),(R u42 Z2227 42),Z3566⟩,⟨(R Z593 u92 92),Z1402,Z2485,Z3762⟩,⟨Z779,Z1612,(R Z2855 u120 120),(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4058,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1012,(R u101 (R u71 Z2000 71) 101),Z3351⟩,⟨(R u42 Z455 42),Z1199,(R (R Z2325 u105 105) u125 125),Z3612⟩,⟨Z635,Z1529,Z2607,Z3824⟩,⟨Z802,(R Z1657 u92 92),(R u57 Z2927 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z878 26),Z1791,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z328 71),Z4093,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1098 u30 30) u54 54),(R u42 Z2126 42),Z3437⟩,⟨Z520,(R u26 Z1291 26),Z2383,Z3668⟩,⟨(R u7 Z713 7),Z1568,(R u56 (R u50 Z2660 50) 56),Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,(R u101 Z1896 101),Z3246⟩,⟨⟨(R u71 Z362 71),Z4130,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1132 7),Z2196,Z3515⟩,⟨Z560,Z1367,Z2435,Z3722⟩,⟨Z759,Z1591,(R u56 Z2807 56),Z3900⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z968,(R u101 Z1937 101),Z3321⟩,⟨(R u65 Z418 65),(R u71 Z1174 71),(R u42 Z2236 42),Z3572⟩,⟨(R Z597 u92 92),Z1411,(R u57 (R u50 Z2493 50) 57),Z3778⟩,⟨Z787,(R (R Z1629 u30 30) u64 64),(R (R u56 (R Z2881 u54 54) 56) u64 64),Z3923⟩⟩,⟨⟨⟨Z285,Z4066,Z285,Z285⟩,(R Z1020 u92 92),(R u56 Z2025 56),Z3375⟩,⟨(R u42 (R u26 Z460 26) 42),Z1203,(R u62 (R u42 Z2335 42) 62),Z3616⟩,⟨Z652,(R (R Z1549 u90 90) u126 126),Z2626,Z3829⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),(R u57 Z3011 57),(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u50 (R u26 Z882 26) 50),Z1824,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z334,(R Z4103 u100 100),Z334,Z334⟩,Z1105,(R u42 Z2135 42),Z3446⟩,⟨Z526,(R (R (R u26 Z1311 26) u30 30) u58 58),Z2392,Z3691⟩,⟨(R u7 Z723 7),Z1574,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4005 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,(R u101 (R Z1904 u69 69) 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4146,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),(R (R Z2217 u105 105) u123 123),Z3527⟩,⟨Z569,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2456 u64 64),Z3750⟩,⟨Z770,Z1597,(R u56 Z2815 56),Z3906⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,Z973,Z1958,Z3325⟩,⟨Z441,Z1187,Z2256,Z3578⟩,⟨Z605,Z1487,(R u50 Z2551 50),Z3784⟩,⟨Z794,Z1636,(R u57 Z2919 57),Z3929⟩⟩,⟨⟨⟨Z293,Z4071,Z293,Z293⟩,Z1025,(R u56 Z2031 56),Z3384⟩,⟨(R (R Z490 u90 90) u106 106),Z1219,(R u42 Z2342 42),Z3620⟩,⟨Z680,Z1554,(R (R Z2642 u113 113) u123 123),Z3835⟩,⟨(R u1 Z830 1),Z1712,(R u57 Z3015 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,(R u50 (R u42 Z1732 42) 50),(R u124 Z3095 124)⟩,⟨⟨(R u7 Z316 7),(R Z4080 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1051,(R u57 (R u42 Z2067 42) 57),Z3401⟩,⟨Z497,(R Z1233 u120 120),(R u62 Z2349 62),Z3654⟩,⟨Z700,Z1559,(R u56 (R u50 Z2648 50) 56),Z3854⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3987 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z915 u90 90) u114 114),Z1844,Z3225⟩,⟨⟨(R u7 Z339 7),(R Z4113 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1123,(R (R u42 Z2143 42) u58 58),Z3500⟩,⟨Z541,Z1346,Z2415,Z3712⟩,⟨(R u71 Z742 71),Z1583,(R u101 Z2729 101),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4016,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,(R u37 Z1910 37),(R u124 Z3297 124)⟩,⟨Z387,(R u71 Z1161 71),Z2223,Z3545⟩,⟨Z577,(R u26 Z1396 26),Z2482,Z3758⟩,⟨Z776,Z1605,Z2847,Z3913⟩⟩,⟨⟨⟨Z181,Z4054,Z181,Z181⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z3335⟩,⟨(R u26 Z452 26),(R u56 Z1195 56),(R u101 Z2304 101),Z3596⟩,⟨Z626,(R (R Z1498 u89 89) u125 125),(R (R (R u50 Z2566 50) u54 54) u58 58),Z3792⟩,⟨Z799,(R Z1654 u92 92),(R u57 Z2924 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3968 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 (R u26 Z873 26) 50),Z1773,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u71 Z321 71),Z4088,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1072 u69 69),(R u57 Z2080 57),Z3432⟩,⟨Z512,(R u57 (R u26 Z1245 26) 57),(R Z2379 u126 126),Z3663⟩,⟨Z705,Z1564,(R u56 Z2654 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,(R u101 Z1891 101),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1127,Z2193,Z3509⟩,⟨Z548,Z1364,Z2430,Z3718⟩,⟨(R u71 Z749 71),Z1588,(R (R (R Z2801 u114 114) u120 120) u126 126),Z3897⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4037,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z961,(R u101 Z1934 101),Z3317⟩,⟨(R u1 Z398 1),(R u71 Z1169 71),Z2228,Z3568⟩,⟨Z594,(R u26 Z1405 26),Z2486,Z3763⟩,⟨Z780,Z1614,(R Z2856 u120 120),Z3918⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4060,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1015,Z2011,Z3353⟩,⟨(R u42 (R u26 Z456 26) 42),(R u56 Z1200 56),Z2329,Z3613⟩,⟨Z637,Z1534,Z2615,Z3826⟩,⟨Z803,(R Z1658 u92 92),(R u57 Z2928 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 (R u26 Z879 26) 50),(R Z1813 u100 100),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1100 u30 30) u54 54),(R u42 Z2128 42),Z3439⟩,⟨Z522,(R u26 Z1296 26),Z2385,Z3670⟩,⟨(R u7 Z714 7),Z1569,(R u50 Z2663 50),Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,(R u101 Z1898 101),Z3247⟩,⟨⟨(R u71 Z363 71),Z4131,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1135 7),Z2203,Z3519⟩,⟨Z564,Z1384,Z2437,Z3724⟩,⟨Z761,Z1592,(R u56 Z2808 56),Z3901⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,Z969,(R u101 Z1939 101),Z3322⟩,⟨(R u65 Z424 65),(R u71 Z1175 71),(R u42 Z2238 42),Z3574⟩,⟨(R Z598 u92 92),Z1447,(R u57 (R u50 Z2497 50) 57),Z3780⟩,⟨Z788,(R Z1631 u64 64),(R (R u56 (R Z2883 u54 54) 56) u64 64),Z3924⟩⟩,⟨⟨⟨Z287,(R Z4067 u100 100),Z287,Z287⟩,(R Z1021 u92 92),(R u56 Z2028 56),Z3378⟩,⟨Z467,Z1209,(R u62 Z2339 62),Z3617⟩,⟨Z665,(R (R Z1551 u90 90) u126 126),Z2627,Z3830⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z3012 57),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u50 (R u26 Z884 26) 50),Z1830,(R (R u62 (R (R Z3182 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4104 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1107,(R (R u42 Z2138 42) u58 58),Z3458⟩,⟨Z529,(R (R u26 Z1312 26) u58 58),Z2401,Z3696⟩,⟨(R u7 Z725 7),Z1579,Z2700,Z3881⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,Z944,Z1905,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),Z3528⟩,⟨Z570,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2458 u64 64),Z3752⟩,⟨Z771,Z1598,Z2817,Z3907⟩⟩,⟨⟨⟨Z162,Z4050,Z162,Z162⟩,Z992,(R u37 (R u7 Z1962 7) 37),Z3327⟩,⟨(R u26 Z443 26),(R u56 Z1189 56),(R u124 Z2259 124),Z3579⟩,⟨Z609,(R Z1494 u89 89),(R u50 Z2557 50),Z3786⟩,⟨Z795,Z1641,(R u57 Z2920 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4072,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1028,Z2033,Z3385⟩,⟨(R (R Z491 u90 90) u106 106),Z1220,(R u62 Z2343 62),Z3645⟩,⟨Z682,Z1555,(R (R Z2644 u113 113) u123 123),Z3837⟩,⟨(R u65 Z840 65),(R u50 Z1724 50),(R Z3024 u60 60),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z866 26),(R (R (R Z1759 u100 100) u106 106) u114 114),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4082,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u57 (R u42 Z2070 42) 57),Z3424⟩,⟨Z499,(R u57 (R u26 Z1239 26) 57),Z2359,Z3656⟩,⟨Z701,Z1560,(R u50 Z2650 50),Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3988,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z916 u90 90) u114 114),(R u37 (R Z1888 u5 5) 37),Z3231⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1124,Z2170,Z3501⟩,⟨Z545,Z1349,Z2418,Z3713⟩,⟨(R u71 Z745 71),Z1584,(R u101 Z2742 101),Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z952,(R u37 Z1912 37),Z3300⟩,⟨(R u1 Z389 1),(R u71 Z1163 71),(R u42 Z2224 42),Z3563⟩,⟨Z579,(R u26 Z1397 26),Z2483,Z3759⟩,⟨Z777,Z1606,Z2850,Z3914⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,Z1002,(R u101 (R u71 Z1997 71) 101),Z3337⟩,⟨(R u42 Z453 42),(R u56 Z1197 56),(R u101 Z2311 101),Z3610⟩,⟨Z628,(R (R Z1499 u89 89) u125 125),(R (R (R u50 Z2567 50) u54 54) u58 58),Z3801⟩,⟨Z800,(R Z1655 u92 92),(R u57 Z2925 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3970,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z875 26),Z1787,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R u71 Z322 71),Z4089,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1075 u69 69),(R u42 Z2122 42),Z3433⟩,⟨Z514,(R u57 Z1248 57),(R (R Z2380 u106 106) u126 126),Z3665⟩,⟨(R u7 Z707 7),Z1565,Z2657,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3994,(R u65 Z64 65),(R u65 Z64 65)⟩,Z926,(R u101 Z1892 101),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4122,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,Z2194,Z3510⟩,⟨Z551,Z1365,Z2432,Z3719⟩,⟨(R u71 Z751 71),Z1589,(R (R (R Z2805 u114 114) u120 120) u126 126),Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z964,(R u101 Z1935 101),Z3318⟩,⟨Z410,(R u71 Z1171 71),Z2232,Z3569⟩,⟨(R Z595 u92 92),(R u26 Z1406 26),Z2487,Z3775⟩,⟨Z782,Z1623,(R u56 Z2866 56),Z3919⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4064,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1017 u92 92),Z2022,Z3372⟩,⟨(R u26 Z457 26),(R u56 Z1201 56),(R u42 Z2330 42),Z3614⟩,⟨(R Z647 u69 69),Z1540,Z2616,Z3827⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R (R u57 Z2929 57) u58 58),Z3946⟩⟩⟩,⟨⟨⟨⟨Z35,Z3979,Z35,Z35⟩,(R u50 Z880 50),(R Z1814 u100 100),(R (R u62 (R (R Z3179 u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4101,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1102 u30 30) u54 54),(R u42 Z2130 42),Z3443⟩,⟨Z523,(R u26 Z1302 26),Z2388,Z3689⟩,⟨(R u7 Z720 7),Z1571,(R u56 Z2666 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,Z938,(R u101 Z1899 101),Z3257⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),Z2205,Z3521⟩,⟨Z567,(R (R Z1388 u89 89) u92 92),Z2439,Z3733⟩,⟨Z764,Z1594,(R u56 Z2811 56),Z3902⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,Z970,(R u101 Z1940 101),Z3323⟩,⟨(R (R Z436 u89 89) u105 105),Z1177,Z2241,Z3575⟩,⟨Z599,(R Z1469 u30 30),(R u57 Z2499 57),Z3782⟩,⟨Z790,(R (R Z1632 u30 30) u64 64),(R (R u56 Z2884 56) u64 64),Z3925⟩⟩,⟨⟨⟨Z289,Z4068,Z289,Z289⟩,(R Z1022 u92 92),Z2029,Z3380⟩,⟨Z477,Z1210,(R u42 Z2340 42),Z3618⟩,⟨(R Z675 u30 30),(R (R Z1552 u90 90) u126 126),Z2630,Z3832⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z3013 57),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,Z891,Z1831,(R u62 (R (R (R Z3183 u30 30) u54 54) u58 58) 62)⟩,⟨⟨(R u7 Z336 7),(R Z4106 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1109,(R (R u42 Z2140 42) u58 58),Z3469⟩,⟨Z531,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2406,Z3707⟩,⟨(R u71 Z736 71),Z1580,(R u37 Z2716 37),Z3882⟩⟩,⟨⟨⟨Z88,Z4009,Z88,Z88⟩,Z945,(R u37 Z1906 37),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z368 71),Z4152,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),Z3530⟩,⟨Z572,(R (R Z1392 u92 92) u123 123),(R Z2460 u64 64),Z3754⟩,⟨Z772,Z1600,Z2824,Z3908⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,Z994,(R u37 (R u7 Z1971 7) 37),Z3328⟩,⟨(R u42 Z444 42),(R u56 Z1191 56),(R u124 Z2268 124),Z3589⟩,⟨(R Z621 u5 5),(R (R Z1495 u89 89) u125 125),(R (R (R u50 Z2562 50) u54 54) u58 58),Z3787⟩,⟨Z796,Z1642,(R u57 Z2921 57),Z3937⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4074,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1032,Z2052,Z3386⟩,⟨(R (R Z492 u90 90) u106 106),Z1222,(R u62 Z2345 62),Z3651⟩,⟨Z684,Z1556,(R Z2645 u123 123),Z3839⟩,⟨(R u65 Z843 65),(R u50 (R u42 Z1726 42) 50),(R u124 (R u122 Z3089 122) 124),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264373 ok2264373)
