import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2470677 : Store4 := (node (node (node (node (node (lf 548869) (lf 16040452267) (lf 436900847076180048) (lf 3211631)) (node (lf 5435957257) (lf 4362575901) (lf 7047258153) (lf 131951865233436)) (node (lf 6375612447) (lf 8560262138234951729288) (lf 508966138500743216) (lf 15436636262)) (node (lf 125905424130211) (lf 4353827965996922093590) (lf 69827176611950) (lf 125905424130211))) (node (node (lf 11074084997) (lf 132503030849709) (lf 106993846205060452603936802) (lf 12885426183)) (node (lf 10403111059) (lf 1581121) (lf 1080992019110232232) (lf 12215222326)) (node (lf 35736342749209) (lf 1925339) (lf 549504032302579762) (lf 15301640271)) (node (lf 88858040197222780681601030) (lf 6510288921) (lf 3195139) (lf 88858040197222780681601030))) (node (node (lf 40133852209157) (lf 417811) (lf 130307766132933) (lf 16107044871)) (node (lf 47832446984211) (lf 1614019) (lf 132507057873125) (lf 109963377180726)) (node (lf 123708011454623) (lf 1712335) (lf 8523800679) (lf 123708011454623)) (node (lf 468396903785332744) (lf 16846151899) (lf 3178785) (lf 468396903785332744))) (node (node (lf 95118293049477) (lf 64874877337622) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 396334361072549896) (lf 8412634141899923931268) (lf 132507192090855) (lf 125357211287616)) (node (lf 11476967587) (lf 6107619411) (lf 1007707) (lf 11476967587)) (node (lf 130303739125901) (lf 105784551419033653416149022) (lf 3195211) (lf 130303739125901)))) (node (node (node (lf 1335429) (lf 1450033) (lf 123710025179345) (lf 3187075)) (node (lf 14026940557) (lf 1581215) (lf 7047028777) (lf 105564391079976)) (node (lf 423355959239458838) (lf 745551) (lf 8892402629997261095088) (lf 17047249022)) (node (lf 125905424130181) (lf 8191327264458147414166) (lf 17249067255) (lf 125905424130181))) (node (node (lf 1613957) (lf 97318390276241) (lf 15772475619) (lf 13422362631)) (node (lf 1286291) (lf 35738154827808) (lf 16040960235) (lf 13423181896)) (node (lf 35736342732817) (lf 6241755205) (lf 2023603) (lf 16107044943)) (node (lf 127004935774371) (lf 14564384921) (lf 3285391) (lf 127004935774371))) (node (node (lf 79790579942186610048679940) (lf 12282388627) (lf 1062975421309026468) (lf 85772107743256)) (node (lf 100615582834835) (lf 1613893) (lf 132507057823917) (lf 123157516910646)) (node (lf 123705863938193) (lf 1712209) (lf 7986798647) (lf 123705863938193)) (node (lf 8560118009301034123428) (lf 6510321755) (lf 3309863) (lf 8560118009301034123428))) (node (node (lf 647199) (lf 9076626847213796245654) (lf 62129454243941) (lf 11544002588)) (node (lf 119307280507017) (lf 98531217821735768159698950) (lf 140203907735727) (lf 13422362691)) (node (lf 15235113123) (lf 1728659) (lf 17114816731) (lf 15235113123)) (node (lf 1062946280693907620) (lf 140202833862871) (lf 3342667) (lf 1062946280693907620)))) (node (node (node (lf 1335443) (lf 62126769446953) (lf 1153045214564843680) (lf 10469212167)) (node (lf 14027071633) (lf 17114341551) (lf 132506789404873) (lf 11274936360)) (node (lf 10671579287) (lf 1695949) (lf 1007735) (lf 125357748158536)) (node (lf 1026915284316102788) (lf 9076798001593970114710) (lf 141304358904001) (lf 1026915284316102788))) (node (node (lf 188423) (lf 132503030833297) (lf 57731139264549) (lf 1695879)) (node (lf 1286277) (lf 17248559265) (lf 62129722712165) (lf 15033794656)) (node (lf 53330676293657) (lf 15906513101) (lf 1859763) (lf 131955757547606)) (node (lf 127005875298467) (lf 15101272265) (lf 3162383) (lf 127005875298467))) (node (node (lf 110511187370117) (lf 491570) (lf 61029808136231) (lf 105563317338136)) (node (lf 118209782145171) (lf 11953940561512599404548) (lf 1067481769849749676) (lf 139650191573046)) (node (lf 123708011454617) (lf 123709085556937) (lf 17114783927) (lf 123708011454617)) (node (lf 8560118009301034107016) (lf 6241755165) (lf 3326257) (lf 8560118009301034107016))) (node (node (lf 1433745) (lf 105565532897432) (lf 7584161895) (lf 13087506460)) (node (lf 10537361555) (lf 8486466157489704943750) (lf 1974385) (lf 1695939)) (node (lf 55528088969251) (lf 1777875) (lf 8255283293) (lf 55528088969251)) (node (lf 1062946280693858444) (lf 122610245099679) (lf 3244381) (lf 1062946280693858444)))) (node (node (node (lf 1089541) (lf 11216124826914795094032) (lf 6913040483) (lf 1409031)) (node (lf 3422740499) (lf 2089143) (lf 132506789388457) (lf 125355600674856)) (node (lf 1826975) (lf 1794255) (lf 1007667) (lf 14362001487)) (node (lf 56628540153895) (lf 48934106505241) (lf 141304291786944) (lf 56628540153895))) (node (node (lf 1237127) (lf 132504104607889) (lf 486445941139456068) (lf 15033491552)) (node (lf 47830433718291) (lf 565315) (lf 62129722662989) (lf 17047060606)) (node (lf 87046201075363972919820304) (lf 663631) (lf 1040503) (lf 139653278580836)) (node (lf 1384489) (lf 1794139) (lf 3326223) (lf 1384489))) (node (node (lf 110512261243017) (lf 30239925518358) (lf 4353927053985891008550) (lf 10201194520)) (node (lf 18143619768329) (lf 15369576645) (lf 69826572574767) (lf 12885549120)) (node (lf 2617548835) (lf 132505178546321) (lf 1144050110474928310) (lf 2617548835)) (node (lf 15772000427) (lf 69825498701911) (lf 3342661) (lf 15772000427))) (node (node (lf 927837191354318982) (lf 2056347) (lf 7047274537) (lf 117658213859356)) (node (lf 51131384602653) (lf 3837319128084159971336) (lf 62129722499121) (lf 15033983072)) (node (lf 55528088969221) (lf 1761367) (lf 8188035132) (lf 55528088969221)) (node (lf 11879702695) (lf 9371950412022486253726) (lf 3342687) (lf 11879702695))))) (node (node (node (node (lf 548899) (lf 1433767) (lf 436900847076180000) (lf 3244399)) (node (lf 3288604689) (lf 499741) (lf 7584161865) (lf 139648446742556)) (node (lf 2080595991) (lf 8560262142083443769480) (lf 141303419347177) (lf 16107044931)) (node (lf 125905692565667) (lf 4353854988144777674774) (lf 69827176611934) (lf 125905692565667))) (node (node (lf 1155205) (lf 132503030849705) (lf 15504023779) (lf 12886007872)) (node (lf 12013756563) (lf 4362567728) (lf 7449976939) (lf 12886310976)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 2056439) (lf 15302516836)) (node (lf 88859811084653856798556166) (lf 5973286937) (lf 3227907) (lf 88859811084653856798556166))) (node (node (lf 22541666230281) (lf 3691405331) (lf 1062977070778040516) (lf 16107233392)) (node (lf 47832447049751) (lf 1630403) (lf 132507057873069) (lf 12214460470)) (node (lf 106113677893785) (lf 1695943) (lf 8523800663) (lf 106113677893785)) (node (lf 468400752277372936) (lf 14698569883) (lf 3178789) (lf 468400752277372936))) (node (node (lf 112711552966797) (lf 16577405111) (lf 9076870068535266164902) (lf 131951596797976)) (node (lf 48380659310600) (lf 56630687899719) (lf 140203907735787) (lf 126456722931776)) (node (lf 15235063971) (lf 12470404365078690807826) (lf 8523833451) (lf 15235063971)) (node (lf 130304007577765) (lf 123710025195735) (lf 3244363) (lf 130304007577765)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 1153045214564909264) (lf 3219847)) (node (lf 11879456905) (lf 2089153) (lf 132506789404901) (lf 11274838056)) (node (lf 10805829783) (lf 876623) (lf 9445818464107209818288) (lf 13422420040)) (node (lf 125905692565637) (lf 9076798002144061571222) (lf 17249067231) (lf 125905692565637))) (node (node (lf 13221798021) (lf 132503030833321) (lf 15504007331) (lf 13422878792)) (node (lf 10537345157) (lf 12953526433) (lf 15906726059) (lf 1409103)) (node (lf 53330676293661) (lf 7315497029) (lf 2056419) (lf 16107823216)) (node (lf 100617059377319) (lf 123709622509769) (lf 3326211) (lf 100617059377319))) (node (node (lf 92918464454789) (lf 1466531) (lf 1062977070777794724) (lf 92369177608216)) (node (lf 100615985504407) (lf 55530505183301) (lf 132507057627309) (lf 125356540198966)) (node (lf 123708011454621) (lf 62127843418129) (lf 7986667575) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 6241869853) (lf 3326247) (lf 8560081976655523119240))) (node (node (lf 647215) (lf 106115288719529) (lf 7047274597) (lf 100066027552796)) (node (lf 14563877001) (lf 127008023060679) (lf 140203773485287) (lf 13423370312)) (node (lf 8338730055520019054755) (lf 14698602707) (lf 2089211) (lf 8338730055520019054755)) (node (lf 8707655931444491223180) (lf 123710025162911) (lf 3227987) (lf 8707655931444491223180)))) (node (node (node (lf 1597587) (lf 62125695639569) (lf 9445746397715736690848) (lf 10470088732)) (node (lf 14027202705) (lf 17114341535) (lf 132506789404841) (lf 13892911144)) (node (lf 1302683) (lf 1679555) (lf 974899) (lf 126457259802696)) (node (lf 1368103) (lf 1777753) (lf 141304358772929) (lf 1368103))) (node (node (lf 319495) (lf 106114751733905) (lf 59930162520101) (lf 14362001415)) (node (lf 85772108710020) (lf 141300197695649) (lf 7584194667) (lf 15302230116)) (node (lf 53330676293649) (lf 13758931085) (lf 1728691) (lf 126458870415456)) (node (lf 127005875364007) (lf 15101272217) (lf 3211535) (lf 127005875364007))) (node (node (lf 92919001391241) (lf 409636) (lf 4353927054535982596166) (lf 10201096216)) (node (lf 6715326495144419672198) (lf 13758963909) (lf 1957999) (lf 12885450816)) (node (lf 123708011454609) (lf 114912724066449) (lf 16577781975) (lf 123708011454609)) (node (lf 11745468587) (lf 12839366271999406604316) (lf 3350935) (lf 11745468587))) (node (node (lf 1695889) (lf 101717040758936) (lf 62129454243913) (lf 109961632350236)) (node (lf 14698127515) (lf 1646665) (lf 62129856946257) (lf 14362001475)) (node (lf 6778298403) (lf 1728709) (lf 7315628093) (lf 6778298403)) (node (lf 3288719399) (lf 140202699579551) (lf 3277149) (lf 3288719399)))) (node (node (node (lf 2483101701) (lf 11216124835161333678096) (lf 7181475939) (lf 1409159)) (node (lf 5570224147) (lf 2089135) (lf 128108474212521) (lf 126455112319016)) (node (lf 1318945) (lf 1925327) (lf 811091) (lf 14362992726)) (node (lf 30239724199971) (lf 5973401625) (lf 141304291655872) (lf 30239724199971))) (node (node (lf 1368199) (lf 1466419) (lf 486445941139456036) (lf 15301640199)) (node (lf 30238650343447) (lf 581699) (lf 7584194637) (lf 105565330604086)) (node (lf 106113677910173) (lf 647239) (lf 974951) (lf 131956831289446)) (node (lf 26940786663461) (lf 6376104027) (lf 3227927) (lf 26940786663461))) (node (node (lf 6198790635083801870468) (lf 64874877435942) (lf 9076870068535266394310) (lf 13892780056)) (node (lf 48930482233367) (lf 13490495621) (lf 69826438324327) (lf 13893107776)) (node (lf 6644080675) (lf 132506252353681) (lf 2056315) (lf 6644080675)) (node (lf 1053937981860438178) (lf 69825498701855) (lf 3211591) (lf 1053937981860438178))) (node (node (lf 1187857) (lf 137450900242586) (lf 7584161893) (lf 123155772080156)) (node (lf 10537361549) (lf 3837319128084159954952) (lf 508967238281003088) (lf 15301640259)) (node (lf 6778298373) (lf 52232641470487) (lf 7248511036) (lf 6778298373)) (node (lf 1450159) (lf 1843297) (lf 3342691) (lf 1450159))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 436900846807679008) (lf 3285391)) (node (lf 5436088337) (lf 1581239) (lf 7584161833) (lf 11544100904)) (node (lf 6375596059) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 16107724912)) (node (lf 95119098552453) (lf 135804653084887) (lf 69827176546398) (lf 95119098552453))) (node (node (lf 13221601413) (lf 132504104607919) (lf 15772459235) (lf 1105987)) (node (lf 10537345171) (lf 4362567712) (lf 7315742819) (lf 1409091)) (node (lf 53330676293663) (lf 6241787981) (lf 2023651) (lf 15435874383)) (node (lf 88859811120685952352403462) (lf 15101272279) (lf 3252619) (lf 88859811120685952352403462))) (node (node (lf 40133852274697) (lf 1499315) (lf 1062977070778040484) (lf 17046683655)) (node (lf 84022336846697872777953286) (lf 1728707) (lf 130307900350637) (lf 13893025846)) (node (lf 123705863938201) (lf 1827023) (lf 8523800631) (lf 123705863938201)) (node (lf 468400752277356552) (lf 16846119067) (lf 3211559) (lf 468400752277356552))) (node (node (lf 918820095555379332) (lf 12282388647) (lf 9076870067985174806694) (lf 139648178307096)) (node (lf 10805780631) (lf 98530627489893313900199942) (lf 140203907735783) (lf 131954281152576)) (node (lf 11476983971) (lf 1761491) (lf 8523833435) (lf 11476983971)) (node (lf 130303739076749) (lf 140202833862875) (lf 3260747) (lf 130303739076749)))) (node (node (node (lf 1204359) (lf 62126769446959) (lf 1013431976446263456) (lf 10200743943)) (node (lf 14026940553) (lf 12953510063) (lf 128108608659657) (lf 13087604776)) (node (lf 1319071) (lf 745539) (lf 9445818464106941382832) (lf 13893173320)) (node (lf 1026915284316102818) (lf 9076770979996205891734) (lf 9445881521099734106334) (lf 1026915284316102818))) (node (node (lf 1105927) (lf 106114751766673) (lf 15772442787) (lf 1695751)) (node (lf 1286297) (lf 17248559289) (lf 9224444023324234498218) (lf 1695916)) (node (lf 35736342700049) (lf 7315628109) (lf 2056403) (lf 17046683727)) (node (lf 127005338443943) (lf 123709622509721) (lf 3350935) (lf 127005338443943))) (node (node (lf 110510650499205) (lf 1466515) (lf 1892455) (lf 11543969816)) (node (lf 118208171548823) (lf 55530236715013) (lf 130307497500845) (lf 126456051843126)) (node (lf 106113677861009) (lf 62128917192777) (lf 17114783975) (lf 106113677861009)) (node (lf 8560118005452542083208) (lf 6510321741) (lf 3178801) (lf 8560118005452542083208))) (node (node (lf 9961593105864873607174) (lf 101717107875993) (lf 57731273498697) (lf 105563585773596)) (node (lf 7969822190145161576584) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 1695811)) (node (lf 1351717) (lf 14430134419) (lf 2056427) (lf 1351717)) (node (lf 1062946280693907596) (lf 140202833862815) (lf 3277139) (lf 1062946280693907596)))) (node (node (node (lf 1597603) (lf 62126769446929) (lf 1153045214162190496) (lf 11274616839)) (node (lf 7674638256168252833928) (lf 1499311) (lf 128108608430249) (lf 117659019165736)) (node (lf 1302679) (lf 1794253) (lf 1007715) (lf 131954818023496)) (node (lf 30239321546787) (lf 6510288983) (lf 141303419248833) (lf 30239321546787))) (node (node (lf 581639) (lf 132504104607913) (lf 59930430971941) (lf 14362402902)) (node (lf 1237015) (lf 1153027619828400288) (lf 7315742821) (lf 15436447846)) (node (lf 87045020344130017658339344) (lf 1062963875027648652) (lf 1126035161941164210) (lf 139653010145376)) (node (lf 6715398561535624495238) (lf 14564270233) (lf 3244303) (lf 6715398561535624495238))) (node (node (lf 110511187435657) (lf 491556) (lf 4353927054535982596134) (lf 13087473688)) (node (lf 7895918115861830975622) (lf 125907840344261) (lf 69826572574827) (lf 13087801408)) (node (lf 7084274890716363292816) (lf 132506252353741) (lf 16577781943) (lf 7084274890716363292816)) (node (lf 11611234467) (lf 1826911) (lf 3178821) (lf 11611234467))) (node (node (lf 1695903) (lf 105565532782744) (lf 62129454243881) (lf 10469629980)) (node (lf 981871590655615122) (lf 3837319128084159971396) (lf 62129856946225) (lf 14362894422)) (node (lf 2751766533) (lf 1777861) (lf 8188166236) (lf 2751766533)) (node (lf 7449485359) (lf 9371954918371161129118) (lf 3244383) (lf 7449485359)))) (node (node (node (lf 4630814725) (lf 97318524526761) (lf 6778806307) (lf 12214255623)) (node (lf 1237139) (lf 2089119) (lf 132506789159081) (lf 131952670539816)) (node (lf 18144022470681) (lf 1794243) (lf 811059) (lf 15033172047)) (node (lf 56628540137507) (lf 6510288969) (lf 141303352131776) (lf 56628540137507))) (node (node (lf 1630343) (lf 450611) (lf 468429893160960036) (lf 15301927012)) (node (lf 47830836387863) (lf 680003) (lf 7315693645) (lf 12214362166)) (node (lf 123705863954589) (lf 778319) (lf 974935) (lf 139653412798566)) (node (lf 22542605918217) (lf 6241869907) (lf 3277079) (lf 22542605918217))) (node (node (lf 7379382255801213173892) (lf 64874877435926) (lf 9076870068535266394278) (lf 117657945423896)) (node (lf 48380659310614) (lf 15369609413) (lf 69826438291503) (lf 117660629778496)) (node (lf 6644097059) (lf 8265082710607389065360) (lf 1040507) (lf 6644097059)) (node (lf 130304007577771) (lf 69825364451415) (lf 3227975) (lf 130304007577771))) (node (node (lf 2214731785) (lf 4362575901) (lf 62129454227497) (lf 125354795368476)) (node (lf 87971467575436) (lf 8560262142083443769540) (lf 508967238281003056) (lf 15302418532)) (node (lf 10773348921001831055364) (lf 4353854988144777773126) (lf 2089087) (lf 10773348921001831055364)) (node (lf 11745452199) (lf 53332690051153) (lf 3244397) (lf 11745452199))))) (node (node (node (node (lf 1106053) (lf 1958063) (lf 436899747296051232) (lf 3252619)) (node (lf 9731940489) (lf 1581231) (lf 62129453998121) (lf 100066832859176)) (node (lf 6375596055) (lf 647245) (lf 9445818464107210014896) (lf 17046683715)) (node (lf 125905692598437) (lf 9076798002144061571270) (lf 69826908110942) (lf 125905692598437))) (node (node (lf 1351813) (lf 106114751766697) (lf 15369789603) (lf 1597575)) (node (lf 1253523) (lf 4362469408) (lf 7449960547) (lf 1597612)) (node (lf 35736342732825) (lf 7315529805) (lf 2023635) (lf 15436734566)) (node (lf 100616656707747) (lf 14564384969) (lf 3260675) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 12282388643) (lf 1044961022799544484) (lf 17046757502)) (node (lf 84023517546408279781031942) (lf 1859779) (lf 132507057823949) (lf 117659958689846)) (node (lf 106113677893777) (lf 1958095) (lf 7986798679) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 1126021967331868826) (lf 3227943) (lf 6789194545579406164104))) (node (node (lf 647185) (lf 12282290327) (lf 1908841) (lf 92369446043676)) (node (lf 10268893321) (lf 98531217785703672605851654) (lf 132507192058031) (lf 139650862661696)) (node (lf 15235080355) (lf 1794259) (lf 17114816747) (lf 15235080355)) (node (lf 792728653582860428) (lf 123710025195679) (lf 3293515) (lf 792728653582860428)))) (node (node (node (lf 1335431) (lf 35737416572945) (lf 1153045214564909216) (lf 10201653272)) (node (lf 11879587985) (lf 12953510047) (lf 128108608659625) (lf 109962437656616)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 117661166649416)) (node (lf 1026913085091496068) (lf 9076798002144061472918) (lf 141304358904033) (lf 1026913085091496068))) (node (node (lf 73735) (lf 132504104607917) (lf 1876069) (lf 1105999)) (node (lf 1253509) (lf 17248559281) (lf 1941613) (lf 14362706006)) (node (lf 53328528744465) (lf 14027432133) (lf 1859795) (lf 17047347326)) (node (lf 127005875314855) (lf 119311441666201) (lf 3293449) (lf 127005875314855))) (node (node (lf 92919001325701) (lf 4026941476) (lf 61029808365607) (lf 100065759117336)) (node (lf 118209782161559) (lf 11953832472922519257092) (lf 1080994218402152652) (lf 131953610063926)) (node (lf 123705863905425) (lf 53331750363153) (lf 17114783959) (lf 123705863905425)) (node (lf 8560118009301034123400) (lf 6510321693) (lf 3244337) (lf 8560118009301034123400))) (node (node (lf 1187975) (lf 106115288604825) (lf 57731273498665) (lf 10469531676)) (node (lf 10671595675) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 1597519)) (node (lf 2751766563) (lf 14698569875) (lf 2056411) (lf 2751766563)) (node (lf 1062944631225090188) (lf 140202699612375) (lf 3342675) (lf 1062944631225090188)))) (node (node (node (lf 873787397950718084) (lf 11215908654132681310224) (lf 1859683) (lf 11275395112)) (node (lf 1204243) (lf 1499295) (lf 132506789388489) (lf 123156577386536)) (node (lf 14966579351) (lf 1925325) (lf 1007699) (lf 139651399532616)) (node (lf 30239724216359) (lf 5973401673) (lf 141304291786976) (lf 30239724216359))) (node (node (lf 1122439) (lf 132503030800529) (lf 59930162274341) (lf 15033171975)) (node (lf 30238247673875) (lf 1597507) (lf 7584194661) (lf 16107536496)) (node (lf 87046200935750735069642768) (lf 1695823) (lf 2023543) (lf 131956697071716)) (node (lf 8486322024707295297670) (lf 123709622395033) (lf 3260687) (lf 8486322024707295297670))) (node (node (lf 110512261177481) (lf 1499191) (lf 4353900032388126785574) (lf 109961363914776)) (node (lf 1253401) (lf 112713432342661) (lf 69826572574823) (lf 109964048269376)) (node (lf 1335331) (lf 132506252353737) (lf 16577650871) (lf 1335331)) (node (lf 129204227498147) (lf 69825498701915) (lf 3227973) (lf 129204227498147))) (node (node (lf 1695919) (lf 1400987) (lf 7047274569) (lf 13892812828)) (node (lf 1286173) (lf 3837319124235667931144) (lf 62129722695729) (lf 15033172035)) (node (lf 6778331173) (lf 14497235140) (lf 8188166204) (lf 6778331173)) (node (lf 7449468967) (lf 9371954918370892693662) (lf 3318163) (lf 7449468967)))) (node (node (node (lf 1122437) (lf 106114751783085) (lf 7181492323) (lf 12214919222)) (node (lf 1269907) (lf 1144019870683611294) (lf 1049465172316979368) (lf 139649252048936)) (node (lf 35736342749213) (lf 1925315) (lf 679987) (lf 15034081376)) (node (lf 56628540203047) (lf 53332287234073) (lf 3162371) (lf 56628540203047))) (node (node (lf 1122313) (lf 417827) (lf 486445941139210276) (lf 15436144742)) (node (lf 47832447000599) (lf 811075) (lf 13429734148749317144652) (lf 13087719478)) (node (lf 106113677910169) (lf 909391) (lf 974903) (lf 139654083887216)) (node (lf 468400752277372964) (lf 14967070931) (lf 3326231) (lf 468400752277372964))) (node (node (lf 95118293082253) (lf 531454995955236886) (lf 8781695141208057757862) (lf 123155503644696)) (node (lf 48380189523976) (lf 15369543813) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 11208532131) (lf 1728595) (lf 1007723) (lf 11208532131)) (node (lf 130303739125925) (lf 69825364418591) (lf 3342663) (lf 130303739125925))) (node (node (lf 3288473609) (lf 532541) (lf 7047258185) (lf 126454307012636)) (node (lf 2214846487) (lf 7969930299079227113608) (lf 508967238012370992) (lf 15435874371)) (node (lf 95119098552483) (lf 4353854988144777773078) (lf 572024230805094494) (lf 95119098552483)) (node (lf 1433771) (lf 53332689952801) (lf 3309933) (lf 1433771))))))
set_option maxRecDepth 524288 in
private def p2470677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a31cc6390d4d183e30786548ce3187c34646138c4619c2305c6350c15181e31f86068c0b184c30245fb8c7a17ea2fbc6470bed17be30b85ee8bdb186c2f645eb8c5617aa191c6310645174e31785d2858700f416142b78c4a0ada313c03b0ec10bc61a182f085db0d0c17642ef86860bba2f3c6310bcd0ba619d82e885cf0cec17342e586760b92174c2bb05d10b9e15d82e685cb0aec17243238c4e0c8a00ac0150645002e00583228027004c19140178e0a005a353c6f9002d195632a80168d1b1afc00b46718daa005a305c6f5002d181e38080168c0b19c400b45fb8dfa005a2fbc709002d17be34680168bdb1a9c00b45eb8dd6005a2f3c6f1002d174e3778016863b0c7400b42c38586005a15bc2b7002d0b16162801686270c4c00b42c18582005a163c2c7002d16ae2e985aa8ba3174c2e845cb8ba6172a2dfc5d30b7d0c3e2fb830e8b5f17dc2d740058c0a00121b1c60706c5171e30385c68b77181c2dd45dd8c0e17722d0c60b0b4110862fd842086c717ac1b145b58bde0d8a2d3c5ed06c50c3e2f3830e80db16d403640058b4e00122d5c5ab00091f6e01887da8bc30cfc2f04777858e1dda028c3b500a11ea623587a88f2f12643cb41a5806606920d0c0330341031601880c4834700cc0d14363857a0d8a210c2bf0841137e19f84de87c30cf41f042d185720b42167c2b9059d0126017804885d300d417442e7806a0b9a172c03505c9031e01880c68ffb0d1c3fe405b806e016a02ec03700b90d761a0835c81a700e4069476183fa1d820dac03b036906de01d81b687eb0d141fa42e185820b82276c34709d90fe61a283f887ef0d141fb42f185860bc2176c2c305d913be1a384ee85df0b0c17740a18072028242ac4d708321152429c59310a30fa4207484f8aa60bac22d47dd85d61f722dbc5b700d92136120823f02ea168a2d0c5a10009212e1ea87f48097012c0e3484989ae1602423c2bf0a41211624084850e6d1e060eb81e8811f023c3c04843884e05aa304c52b08b9167e002817d0b3e18242e14841887620fe28e825287570fa41ab83ab081520f61148078844308c411080788c03075c0b545e1861e137c2f0860b0c0120ee14185789073033c1c448378aba15d241ac4b70ae920ce0bb873690631324225482f84e60ad2416c3df07ba1dca2d8c5b100d9170605a87c0826b01b409a85b18b6218242e0438f8992061c22543898712149c1c7482b8aa60bac1c745b78c0a16da414c16d0ea11f3629c87cc904f05dc3594825847a1d7a411c23d04b520863fa86470f05207e24884e50a1920760bb87a890370a0c1274819847a1d7240bc4230889205614182509027061c2118446902302d41bf428d851e0a3403c480f8a5a1632389c713091211dc34d47138e261a3a406c617091218aa405c34706821432404c34d0a01201e24b8442900b144c12848038aba15e2400c4230fd91ffe05a83d507151ff6211842509dd1fee0bf81d503cd1fe60ea816a8fef1e9412847f58aba160a3f9c6090b3e00122ebc6070bad13f60f984fc8fe305dc21d47ef80b2073a3f6c54d09ca116a3f5c38d071e0dac1fa47e9879e15e23f3c27f0dcd17a62f4830e8fcb12a428647e38a4e0dda086c269040604323f0c52f08c91f7e0b681c68fbb016418047db817602dc2d247d982ee1d423ebc0bf0a9609723eac1470f051f4e17184568b9b08b410f8078842f085c2e6806c8fa3134c2854407873e101a2d9c5b300d904ae09582a88f9f122c2224407869a101a3e6c53f0da1178e2f1830e8f97049c15247c9819e0e323e3c04701c51f1624e850e8be70b7422445e58be616a618785a90bc91f0e03181f08f83011c1d180de8f7f121c3dec34d05f11eee06782688f73108c2a982eb091a11823afc5490ebd1ede2a187b58aba1e6a0c8c43b0a2a15da0c6c18d001206423d9c4b70aed1ec616e83768f5f108c16c848d088d1eb60c482df088d088e111807884731304212844280a3014416d8300844b08e411280788f57033c175838c8f53106421d45878aba15da2c2c2f701020bd2288c5870a2216123d3c5130a32160a3d2c5190af11e8e14a829700f11e8616c84428f3f135c27d474985361d223cec1d504f51e0e14387828f370f642c14799839e057c0e847978456061c0e84795830207323c9c42308851e4625785088f1f06bc0e6478d85d6154c1c6478b85b2111a3c4c1a7048e09a23c3c41908d610f23c2c01705820b0c1804783851201e23c0c1fb021b043403c4777884e1dda3bfc54f07151df63be822704561b923bec6a3046a1ada3bdc1870936072a181c35706051de629783768eef029c00b47758d1e1c4424c87148ee701b418785b30c16178206ac269022a03523b8c36507191dbe211848f08b9028608880a101a51db61b2838a8ed7132411881f10112143a3b4c39b0e1d1d9e1b283868e2711e43894765817e0e6c06e45b98bbe16b603685ad0b711d8e13f82508ec305940db475f8332096a3aec177049d1d6e09882a48eb3017c0f8475782560a923aac36f0a691696002806d0b42182c2d945a3800a16942d14753847a09423a8c23d04a51d3e002830f0b46181c2f1474d86b608dc286474b84de0ad23a4c29d00f11d1e03682190b9b16c430485cc8e8b09dc0f64743892606bc0e7431f863e005a3a0c2d906ed) (ReplayFast.packedGroup 6 0x1dca4a2c27f04a916c60ba816f0b4504de2d881368ff3092c215817f0ff1250e11e85490332097a3b0c0f30ec1250629784428b53211c2d4485d801e21723d5c5570f5524e61a1834708bd16a619e85a890c30854430412b84fa04aa49ac2b91269235619f88d4832f00cc0cb40b9806202e2416c33d105921b619e886c903b14bc49c447588ea2072479c48b11e5175615c85d4914719d4451485d84da2172086c93102191eae1d787aa922b123c48a4781898a1e02025c229009523c62a788f08f93155c3e447cf88461f3a16ac4c705a916e601a85b891ef124447b485f8ace217a432c42910c9170e19985c285e300f417842ef807a0bba3c0c1830f01076e397800b03b524fe0ec827a91cf066447342cd859a05ec21e41db8e5e005400985f682c30a1c13d816103b524f62928444927706bc2aa88be8097061402548bf891e22fa06ac93101a90bb601e82ec839b022c02e81cc92730ddc014809d058d1f4e21581a908b911b623684190fa524de48788e0869f0d3c17d493585960b343a74115822a09a2499c55d0afd230e0b688c2926300e401d82688043072401081ce925f135c456492d8a8213742c0492b8aba1772494c4b70b0d074601f81d0924f091c1248612924b12dc234492387b6160a234c41908d210ea42ac54110a924861a383450b1912a625484ee923f01640e8405780ae0742020c04101c520ee2ae83cf1075247612381b104d1246e00f80ec9233091c161408b8392022c0e6483d83f620f248bc55d0fd12456211818903020b0c23048698cee21a2489c27f12230844151454385c6150c1ec84530a2a15fa101c047073e038a0ffc1ff040605aa407c343068a0d1c2a7880f07210dbe1b7809f078d06f60de825e921f157c25a8576921b178c2d385630a41107620d841c846708cc146490b819e155c1d4877092130f3c14187f691c70f2c4714907850609523f9c5190aed17563f985d5059d24161418586920705dc12a478f84da1e3a065c26d019603b2480c26d0e8507d60fa81f308a91d7628e875c91ff05ec46e48fd849e147421e48fb82e6168a47cc177043123d60a388f491ef1384214884e91eb04ec03c48f3884613240c38444810301fc04085008e97050c3a548018916200246fc8df0aed23c61f4858f0b1923be272854d02321632202c08100fa1012476c23d049d23ae115850691d308f43eb45a580e201720cbc197032a16920dec1bd01bd034e08b80d291cf152405f839905c6097c1c0c51f070106ee11e81bb054523961e488e38ac215e2470c5790aee0cb41e485e28377096c0dd824e8267083c09982a891bf145421c48dd8de2094240ec4b71039236e0bb843e837f05dc0df48d982da095246bc4b311ad218610688610ee6235e2af857691ab136426a8772909b0954426825091a7007c01381cc88e70d34239879e91a30d943a0485588d22152467c3d50ecd23361a6840491970e341c38117013a034a464c27d054921e62ee851508a51fae1c481190fd512c62588878918f0b3437848c586ca0dda461c209038d11be0bb846e91830b8c22948bf88461182092c125054922ee0fe88ba917b05ec12948bb82ca076a111c237044522e627982f4916f042c06948b580520b82459c5190b0102f61238249058102e605e80b90b4922c61f48766915f15142c148ad8a860f642bf48ab840a06d2454c0d106da1e32253c4a70a41229e0fb81f5037d22960fa85e0883b178c20e85a29147184433787728bff082c151430f897e0c3c2ff48a1825a0aa244fc1230176038244ec04705ed226e26a85808bcb17941e94899808e0be244bc4bb0ae9225619c833d0801224e19c833f09f505c620e81709123108c2468444911f1c8437d863b0ee5223612d886704b9222e096806c9113109c224488785921122442c72b002a002c0098016908305dc420417182e210ea0e0c0470381220e098887e91030b14163853490ff0ce419e840490fb04042c141398b6204e243dc33f067a15fa423c2bd108d21de349887690f312e42f148778016005400985ee900f135c2a0857e85ab0b544034875882e10ea435c6db10d521ce232872690d3002c434402f806200bc06f446f883211bc21d48718262049c33d486f8d8a005400580130ce1212622d8461040a13b23cdc5430f3517762a0884885cf01b42ee82e690db0f5c1ed87728087010c09780e2890f011c24381c48fc31f841c8486b802a004c0058612854f08441534869802a004c30247bf808e0e7c3df4867832e06543ed45b9867616e417448658a9a13ac22d486380be079a430c20d09661dca42fc4eb085212b22c5c4150b16103242ec24503aa05fc0d3816b0a4a09a4065829500f2014c11481c690b71c7c1d0865a90b31c341ce871e90af183c1cd860a8ed318e41d0860e8ec315bc1e347098d820e8c32742af84ee0abc0f647058e0a1da432b4705872e0e8c32e470187420e7432b46fd87120e2c2a982ee8df3109429a46f5849a092c18e46f1847e09042d146ef845a1e0a2d4c3d707b217a42d485a70b56107429046eb8af615dc1e583d10abe178a36ac24b04f51afe33381770cf9118e11e825c88bf117c29284628d4f0a2c3da872e8d1b074c0ea85e700f1170e012806482fb1fcc2d185c30bc612f40be465583da079c26184c9002a002c0c740178c86)) (q (ReplayFast.packedGroup 6 0x132435641798e561ab40ef81790d260a7c0e8c7530d8905e639581790d261ab418c81df09921c8c0e88727045612bc18d83110f5205b40f3828310d2018405480fb0bce092c0b5852b04f50a7e0e8872709921c8c11584af0596140c2e885770f5205b40e4826b053d17462ae82990e5d0b2e16585770b1709fc34d41df8d2612bc34c81de8597156c2ae81dd0e5d077e0ef8279832609e2159c5570ecd077e29d853f03bd09e641186c483c30d0c29c853b0e5e200439341df8e4e06bc36241dd8aa224820e8c493127105e635682790e5612bc18c831b062207540ef81dd03c21324391817910160b2c2c885950e5e15742c38575050621a4289811b0566098432d885b08de038c0e88692859712bc36d825f84fe09662bb82198a3209420bcc72b09921c8c13c84af0d321b140bc86db0b16152423384190e561bb419b81b9093a1c3421c82cb04fe15dc48785190ac217a42e8825b054a0a8c0f98083043105e625784c90a061a64362854908ce1c8c20c81e10dda18b419b831906360c44145872f0aba05e424e870d047a14843d48439059a161c2ba817305960a0c12c83bd10d2046c130814b0cb6216406e80b7017e0d8c002890c82f31a4c145872f08ce1c8c20c844d093e0bcc3d4843902e205e40cc85490c5a15742ba832904b2098432d85d50487090c05b825e8d330a6439789650d35162e237869284f31cac393858b0e4609e434c869b850a1b6a34cc2990e5e195625789648b170c6c264848b117624e213cc6c50e4e1cac13c8693092624e42c4c193090d144e07e80f109a302c42f344878a7e208a19ac27f0aed09e618d8311085e13440f0872b03aa1b1439384af00ee06e40da89390a0609e439782a78ad6153449042798e4e1cac49c84910e1a15742bb857504f20a7e13f86da84f30d0c1a2834704b2046c130865b008e0e8c07080b5017e1c6c13bc5530fc1096618c831b06820d14188841104ee1c7c07e825884c30c6418d831102a2050c38f8259879e21a20fdc115052a01e20f6c8e70e290796130851304b106fe10482a283771ffc2c14163801e00243ce81d503ca25640b1859d0b12092c0fd8655085606fc0b5816d03da12bc422844d053e1c0c39b81bb0afa157429c87d50fea160445382a711b60eec20d83290bc106ee39f827905321b940dd86ce853f003c004879d03aa07944ac81630b3a162412581fb0caa10ac0df816b02da07b42578845053e259419a82850ea2094c365851d054d0cd62c586e0853f058c2ce81e50b12092c0ea842b037e05ac0b6827912c60a6448987510d7509e614582850ea21b420fdc24b03aa058c21581bf02d616740f2800f00121e7410486ef03c6023c0fd80fd022609e403c82210126044c215816b02da0044056829f10be005419a82d3128a121a14fc275053e155406a83650a6906fe0b1859d03ca162400780090f3a07544ac819302be06c40f382090dde06fc37086cb037709fc29f81ba837f12040df459d83521fe22c4c00f0b12003c004879d03aa256434c81e70caa05b434e847b0b1720fc153458984121bbc4ad446984fe24a21b8c27f12050a9e0f681e7095e05b421d416383aa003c004879d03ca256434d82a701fa09e408981630b1225542928599050a254c0b6837082c707943fd800f00121e740ea895902c607b40f38655095e05b4234828506e325743a886cf124a1b2a0b1c7fb0d36003c004879d03aa07944ac824b0412023c0fd86ef01fa09e4089895500f2024c2ce85990b160dc429a816303de12bc39d84688ff7079400787fb0452023c0fd895701f91a6e0f2800f054e03f4089869b107a1fea34dc1e5054e03f413c8955001e00243ce81d512b21a6c0b681e704121bbc39dc8330e76256e0ff86888e7705dc39d483390661a7234dc1e5054e03f413c89550226003c004879d03aa256434d84af03da0824377895b03fe1b924adc00f00121e740ea81e512b212bc0f686ef096e1a6439dc9130dc11a6e23485cd12bd11a639d829912b61a6434e84690d35256e4b0895b0dc9258648987510d9d25763a886cc8e7725744b087370f521cea4b0c96112261b8a4b0c92b12c5257e14282b510c702b413947d58aea14542ae843b0e710a9e00780090f3a07540f28959011e218c0f3865502da1f5408d895f05320a9c34484750d0d0a9e15386e50d9e11d613f88ec854f2584153847492bf046c4af496584fe161a4afc95d12be1cfc4b1c9130dcd257e4ae895f1256258615386e292bf2514372495d8d321a74492869a92b71b8c23ac4750dc125660c186d503dd255612581d504f6044c0f2800f00121e7411088630ca917ce0c184cd0be51b56262895483ff09fc15141e583aa003c004879d0496018c02f80150f061d2421686d50ada044c3d1829f03fe081c0f284ac90c7075400780090f3a092c0bf87fb10c6018c00a842d0daa07fc4abc11300f119560f684cb0ca92556266801492a70754125800f03fe079c377829e890f1b9432886d7090e1a224a8c27d04a91e76079856f0dea1e72279c56507ae15fc2798400834b16842e281a48e8b187c36287d50d4208bc30f86c50f06017c07e874501e6132c261886e929f12640e5494d80c207c236ac56d0da9252e26084448b7b05dc0be45b78b6e16f406349498a32093a4a3c55d121e161c2bc84bd0792) (ReplayFast.packedGroup 6 0x9b40d788d2811f013c48d808f004e071a316c4a3114918261d2814b10a5173627284930b99179e24984e508bd17460b985aa8b9b1824478441b850a1b321a2c41b05160d12010c531035e1184010850488370d1420d853f05321aea2c5c32905e90d163e682850689144e2b782dc8a0b092448c45038e8a1b3a16ec2df05ba0c8c26ac013002a0b02268c4270a69133e16e84cd089511f604e80b281ab06c406a446f89ca124428244658ad60d2a20dc27f10090d4e00a85ea8697091429a43478912121438a43458a721f9c4024343807200f41c640a381460f1a0dac15f03690d06272845c866f209c34241fb85be1812069c0d3070d030e1b280c28047008c0fd433580461b520b1c02302c508ce01182328637008c3f54319804623d2111c0230445002e011800a8027008c00943118046173216bc02310b90b2e01186ee802b008c00a428d80460a32047c023011d0a9e0118748853f008c410422180460882086c02302190896011822484f3008c3d1426180461e0a03cc02300f1085621184c90f41077e25b843a83bb018c01381e683a309fc351404d809a0b5c1a9830483870a0c13f866c830b061400f81ca832b00a41bb4093811a024c0e74171878214d2061c3a70e81030623e843a812f091413440778072207203ac215114101ce14187528047008c397807505161b6a011c077004613c42be80c10b2e01d436d807306360c4439184cf096e161c14186ad0cee089c0a580970e4e1674289806101520982060c0c10e4601de2ae802300ee070a060c0230aba0304362858b0f65030601180c10e360d9429c855d03860d0c1a28553072202d423140c18a72157401180750db601cc04b872700ee1c8c3d982830d5a19dc113874b0b16196c36280bf08c501de29c8073091e01dc13c8938812f24ac011407584fe01d2039c0730d2501de0398693035e24e203ac0750e5e157401180730d26177439380970d8a15142c38823096e064c03b8722812f008c0398693068606bc2aa88bf12521c8a03bc48f127101d614c81d080e70a7c362807302ce1b6a039c29f0d8a08f4011853f012e01dc318834300ea01cc1a386ad03be0a2c3af825b02e2118c39787270e36030c2ae85830b0203041ee837b09aa148420b81950326119400c852903b9065614f86c5032a008c24286ed0c5a0cdc2d185ab032e178c1098421097a0d2c28041df853e1b1429f81df10450a7e011828512261b6a04bc31b06320c4404b8283054d025e011829f09760b2c04b86ed0c5a099a165c02311ae1bb419b831906360c442f188e3054f02a4434429f8046161c397828b12221b6a04fc4bb07a215ea03bc31900ea027c056807682cf09fc3a9407782ce196c03b829f0e5d01de2be8077004615740e1c5dd0e4d01de01186ad096e1c8c257865b0372070c2aa855300ee1b1438d87050e1a02fc02380de8387008c25b872308461214397855d0a7213c41a1831b068e11944248193091a1c3402381c309ea16020b3c65b053e1cbc4b286db050a059c32d429f8532059e362853f047a059a03bc077112212340c181b51271099e2d8825483ff05940da416782e21f5c38d40238d5a1cac011816706820d1c2848209045e07fc36d41e1819209a20eec68d04f505e613e87568047008c13f872b054e07840ee817904aa05ec0ba872309321a4a0bcc27f02f21cbc4b2832d0aba1bb431682510de2099c1dd858284cf157437683370bc60866251858083c3008c13f82190046119c395871f04fe078434984990926127439187270e1a1064166826683c3008c13f872b0e3e0a9c2bb83cd07920b2c0f0849712061c8a0f0c72703721cac38f81e104fe119c3768343066e127c217830f094a128c14f84550e360664362890b0eb6196a165c4670e3e1bb4316833709161244391870d126e05dc3ae82cd0de2093a0f0c53b03c21c9c391849306e21a4a153c27f0fed077629c81dd0b1e1cba14fc467094a128c25a8723092e122c38688c10e4d05e60b3872b06820d1c2c781bf0a15027e04f80f48047059c3958341068e1b6c0bc8693046a142c2ca871f0d26008c3564277830a2532133c6ed0c5a0cdc46e893680470c6418d831100460984054890910d1008e0c2802303e10986318807500e6179c346817f03d1077e291852b06860d1c0c9819910e505e6395869b0d8a08f40bc875f0e4d05e624587d90e4505c61a18345068e1d7c12d825d0e4e064c05a827682cf1cac0ef817902e21b6c391872b02ce140c2578261054e259439741dd86860d1c29b85390a7614fc29e872f0e4e1b1438d81dd101e14ac133846482e31c8c0b3872b095e05e428181710fb21b120b8c17104c311bc393417188ce0d0c1a384910aaa05c423284170fe105c60d8870d0ba205c42e88341068a15d420584110726046c13087c70cb505c6386862d066e0c6418d83110e3e05dc0b8843b087e15d420d83cf079224d4434809709a1059e0bc84af0e560d0c1a3829f0e46120416583350b221654397871f0d321c9c0bb81670aaa21d422d4167927214e40dc834300ee0d1c0da816708b6154c353871a8d331c8c0bb8698866b0d041a383348d331ea439143358a1a08bc35642cb82f20a7c39181b9095e1cac1a1807705961cbc23787270fda24e4215829903690b2e257855d066a1b6a14fc72b03bf))) (q (q (ReplayFast.packedGroup 6 0x41e08383328aa314f4171847708ad07160bb81c487570ca421c40db854a036c19943438ea61a82085c3a507d20d943bf854f06861f243f083ab0816042c177835b0d321542263c4c70a1d1fae29983670209161626285848fc30e9442847dd893a061c16c88308f230b743c845e7835e179a3eac18103911f362f1856111c11f261d288b08f8b05ec47d47bb866a1122111c22304560034003800f0bd90f061e083f88f730d643e2454b8ea61b3a1c0c54b07010eae2c783aa8e8f01b43c48746820b0c8c00981048c671c6437986330ee51ed625b81908f57157443d44ab8ada12aa3d3c48110811e8e0b186a08e5f1cbc2bf4505801a001c307425b82ee14120cfc25b04ba067c0ce87da80b70b6418082fd011a007c02d44ab895609ea316c58710060cb41dd862c8f3b0cb42f246f98ada1be23cac19303c91e4626384428f1f15bc29a478984fe213220fc4a3083e114a1c0c0bf07011e0e05480b10c710e061c087d68c630ddc0ca80a905810d861dd836106f90fce05f863107e607923b0c42512951c9624d87250f1500ae01582c08a5b14b42b6856f05ba0dda391c0af002d0dae054836a806b00d401984568c63151445987d6820b002c00a888081ff03fc43e851904b9040e08281030f4e0972080c2a50546020c08045cd8aaa1732011c245004503562aa80d4875f12541d741bb868a06ea2f9c5410e45107615f841c811f001c04745cd891e18c2011c931004503ae00780ea81ab091c06a40218a5200822a8c54f0b990ebe1d787dc85cf00d4173446d8a8e11b2232c55108c9118e2478812842b122c10a436d884e17ca199c34508c507fe2ab836c804b0ccc01241fd83fa07fa154c12905511d7609388c88eb3123c40b420f841e160a1a9c5570f7504de009800b06a5040608081368eab0484445474b85720afc21c42e185c215b4009420f8bfe0a94080820e80af1274111805700f11d262ae858086071274181474585760afc22945b7806216da1c5c4c90a1d0db61b680d107151d0e26987908e77011c24481c48e6b12d42ba4733840213ba397c4d30a1109e637883630a4108c613c82310eb11cae0c9803f0395161621284448acb15941eb8582887f0ca421f404b8b0a012c36887e70ea51c9605787768b0b161436f804b02ce1b22391c4d710f11c7e0bf81a903951c762d585b48b0b012c37b883b0b091c6e45a88c48e1b061c49e46f7815a1bbe0e18752837706ec23146db82c60da405882c48c6f157442340f581ea09ea089c0a7015e181207ac11301e916ee126875485c30934078893f0025009601282e0887f0cb421f445188c2116c0afc15f11550fce269819308bd0c6e2288510843b09b42ab86368097012c10e412582c61ae2025c04b024a029c05785ba8097012c05687b5107619e2025c12504da012c2ab80cf06361e2405383f28dab029c05786128d2f06bc2aa848f122a1e3a349c05905b2126c1804637819e1e2405386928bc30d7c1be431b819e0c6a282c75d08790496092871b0dbd101616c849705f9049609280ad0e3d04ce19585d4824b049405681790ccd049605681c30bfe049448b825104aa19bc3088675047e09040ba85a1026616ca114c5330a0a1f22025c04b043b1b9c39a80ad02f21a0a075c17f038e087411480788097012c36f80eb080916ee31c82d70d6103ae075826d015a02bc053867b0c7209f44a881a707b3230c15140998b4217140d0404b8132012c1ec83a90db9012e04c804b0dc60e4c1d486dd076a1b5c28bc2e30a2e0df204cc04b07260ea42f080ad0c6e026436d867e8133095c06b81c30dde049439180990b76094428c88ad10f6136c47046378e460dfc28bc5170b05178605683d907521c8a2a1c2d70d5d101620286e70dbe0ea43db86dc880b012c20287350e661c7437b86370d2e09fc2ae892d0e19083e15182a5041e04da202c04b015a070c36a84051076199a202c393076a1c4c1d486ef0e46101419f85430e4910161ec85e10bfe049441d88030b0e0f341e484050cfd150e2a1870a880b1574499880709b60c3c3b98177041e10140e246ef85760af437983d906f9099e13e80c504ce17fc377472785c619ca391c1790cf1178601880350705015601b805481d309f4334404b87261784136804b0dce1b7c1d486dd07b206bc2aa87228097178405680e904da06bc2aa827d0cd2091404b87f91262008c064804b0c091c8e3cd85171022025a074c555035e09b404b80e90546082446c81c68e3f20ec33645e18bc21b7c37383a90f6a1b722f0c5e10e371c7437b86370d2e09fc2ff870d815a19ec06282670ddf0a94376c11f025201b2062c24104a10266062809904a10b9e19d82e68bc302b42f046db879e0a0440145e18386178436ac7570d0517862f089170ccd178622685ff107619bc1d4855d1006259433c88ad07920f3425189110bc11b162aa891c8d5b0d9c3b040d5802203522c2c0ad0cd5012617b858500911a4e48583f3815e0b0a026c3af00990dae058860e8367002c00a8692809b033c17587ab115212343dc882b10ca0dac01d81b303620fcc1628079009a002a108c34905e904ae108812a8c6309b40d78631117e141413446a785be062c224469b892623aa34cc1ad00f11a4e009860e8d1b088c3a14677834e1e5232dc6f905b9015602a80788c63) (ReplayFast.packedGroup 6 0x11bc20d446388c6106a1d7c3af083512462e6841a842b085420d448f8b3a106a246c9150835122e479841a88c3213c20d445f8f26106a22ec8f70835116e3e7841a885723bc20d44299002106a211c44d0e25101e40f841a88071fb420d43ff8f5e106a1f7c78d083506b60d6841a835306a420d41b18362106a175c2eb08350e46273841a871313ac20d438589c2106a191c42b083506be0d7841a8637153420d43038aa6106a178c49308350bbe247841a85d3125420d429f889a127a13cc5550835098e246841a841f124420d41b7889a189a0cec44d036d056e22f841a82b3117420d413188c2106a07dc45b08350366272841a80df10a420d403d8846106a01dc44d05e100e622684ee806f1134177400f8916106a006c44d0941001e2268558800b0014150820f10161d4a002c00f000e0034304861f041e08f40028623001e02b43038504800b14dc002402d8fbe1d42002c20f047a04c406c800f0a0a1b3431a8389074e18ac181804106ca001c00686390c4a18bc016806f018a093c07d803700720f341e48571000a235c2f1874f02b609e201cc303007a003c0038039001a100c40183d50bee153c1c840058c86083c29f80c50c4a18bc01683cd079215c4254863d061e1f3c25284a30836148423b85a708aa06740024037818a00ec01b86250c5e00b40078007001a209c2bb857b05d2157c1e686430bda178c2d887c50c2e18f4115894e81f70314312862f005a003c003800d095e209c2bb857b05d2157c1e686430bda178c264826280df001c006800f0c72242430286cd0c6a0e241d3862b06ca083c29f8303101617b40ac84af053e03ec1748643099601bc19142e9807a00e446683d50722154c2a7841b08e6191a07dc62b0c6a0d940078007001a18e401e80390986076432181e7119a0f541c8852901f612aa0acc00f000e003431c8505041e14fc18186cd0c6a0e241d3862b05d215cc0378159053f18ac1048227045e2034404864280df01bc35683d507de0a7a174c403080e0f5432186ad045e05663e181e903b20c8a098c829041d0366107853f0606003c28286e30ea20364003800d0c721b3431a8389007a00e41b283a70c5604c41c885530a9e106c3238477025e083c312862f090e067c00e82fb05ee0ffc18d41318d9a18d41c483a70c56083c29f8303001e1414371875102da036405b8007001a18e40988623025e00ec01b8385090e1bfc30b81590396089c30d4159841e121c0ac86250c5e00b4233873d0c7a22f40cf85ab0c7e177c24982e90f7a190a39ec467041e00f401d86250c5e22fc20d819f003a0bec24c834d0c851bfe10786250c5e05d443346e3841e14fc12e46cd841e003c47485048d6b1ea400e84388713083c29f800f0a6e141435a83890c691ad6474820e871300f401c838907aa1dc42a787f50c8d187e14186048607083c0078007001a0c0c3b480ad00e61812181c393041e00f401b800f000e00e400685370a0a215c1d183650ee20e24315878d0a9e0f5420d86470aba201c32183031046185c3ec863c8c131d4c1074537841e08f40078007001a02b440a860484c71f1431e420f8c3e00f401c82990c8e098c29c820f06ca1ad2107c03900760a64323800f001a001c14286130a72025c312862f005a157429b80d7009609b41fd880b0c2e099c10745378532191c007800d000e0a1430986350c4a18243028537101618b2304c2810d9914de14c86470aba14e42c084db0b060f743cd86250c5e03dc29b88030f3a161a29bc2851015098e30f82990c8e003c003800d0aaa155c31a828504c6184c29b87b70c7114de20d800f000e003429b860505021824366c00f0f96141229bc0f707f6157431a85370c4a18bc13f88030b0616044b283dd09b61e72304c03700720ecc076811b1191181e29f803d00721f5c31a83a50c120e24425864683db198c34e873103da1b3a20dc41b0dc6181c37f873d0ea60a643664833896a12f4062825104aa08fc0bd88e30e9d106e3038251047a106a349c3b50d2520c63e285e28a232354288482b85960ad2408c3190f771eec15a47b984de0532254c0c5102224da1acc35900e2127428684a90f711f560d387d484f30d1413c42a985020aa2413c561079215d2411c357076210123ddc289044908ce11982b48d6b212c1c8467f86ce0dcc3dd460785061ad433f81630162181a410c31901f9181e0548606903b0cd444447bb8a5e0da43dd82c48dff1bfc31648178aba24dc409c7c5128920463e28254901f0b8c1c044d5877a14820a6c2b5029a0982154c09f0ff5039646b88e3013e1dcc43082a8813b039404e88b685a70b6c16984d4901709fc311480585b2236422447ff86460054005801305820b141bb477f899a1314435477d8efe1a8a13bc77d04ed144e2b685128e6b157c39a436b86d6058c326462d8aba14e43fa85810546161c27a862c883f15dc2bc832d083e0c3a3fdc8e305460a9408f886086330a1c18c477f82c61dfa3fcc4b703191fc60e182548683124c2a683408fc30d9c3a0418f899a1314009417f82da05fc12a418d929215da0bfc18d0d46009c0bf86130152070a0c6c18d004e05b412a87e103a202a40c18612831b009c0b6818d031e058c3f0c9070cd91f261d288c48eff02c4054861281d7069c075438b89320e2a34cc3a91189)) (q (ReplayFast.packedGroup 6 0x1c2c394835708061a4433f84070c85100e07c870b06ae116427581770f561cb41f6840708de089411084af03a2063217ec35707620f8c175845d05a60bf216ac6970706165c1d882d9092e08e428a84030ef20b5228ac3bf06ed13ae1858309060e01ac03480670a7214f42cd872c8707165c34b838306ae102a214c35508150e0e34b833d06760ce41c983a507660ec438c86590e160bb429e84290e4211fc28a83830f560be405f872d008e1b0c27586908a2b11fc28a44298bc214f421486428d2f1ca433dc30b06120c1c035806900ce03e422c870b0cf6224c242847b0d22223c1ff81870d5519ee07c870b08b20c2c184830700d601a403384af096e223c315c263007a1e820d6c4b70359024620780910815178623b85158a8e0cf419d85148b4f0d5c287459b87d218ca2cbc0f90e15152603c8225072214322a2c2810ff5067e2a4819e8a2f150428b40998066026218ac3150f21040e2a281028b2b0ed42d34593893a18aa002c26b00090e3e24c838e87f70fec2cb441387f6166a1aec3fb06b90fd61fd83f487ef0fec1fb404b8826012a206c40d00951046208804a881f103c025440b8816012a20ac4150095053e0a7804a82a7054c025413d827a012a0a0c14100950f8e1f1804a82a3054402543a5874a012a1d6c3ad00950ede1db804a88131024025435b86b6012a1abc35700950fae1f5804a87db0fb402543e787ce012a1f2c3e500950fa61f4804a86ab0d54025435186a2012a2c7c58f009505160a2804a82930524025442b8b2a012a1d9c3b30095106e2c9804a8297052c02543b18762012a201c0150026002c2e941ad88f613ea0adc30305d604c207cc0f9090617843488459112612bc355810b096e1c82085c187083503e607c804b0bc21a4417984590e520bc431f872d01b2163c3a6810b05da100c0ad852b035a10ac03c410b8b1e042a31fc3450f5503e61a287ab0e5a03e411e82990d8503e61ce872d05161b6434680f90cb1178619d83390912146c32c863f05ea0d14164867b0bc2012a33dc345067a0cec34c871906fa147c07cc33d0672100443f80f90cbf02b433a45e1867a0cec1d987c90e3217841bb463f868a0ce419d851b0cb20bcc1c9839d072e012c31f86438f561cb231fc71906ca0fa42ce80b5019e0ccc361451b8912190a28ac37d0a3618fa07cc0f904a1116622c851d0a2a1d8c36c45158d2e116428a833d067e191e1a2857e88b30d1422c872108d618fa22cc34508b21ca4238863e88b3191c348833f06760d1431f845908ee064c38587ab0cbe012c33d86590d1a1b6434bc28b0e591a361d088828cf719ec33fc22b0d5519ee02c877b0d5518ae11a862a8cbf208c061803a8c8f0d1423c863e8c870e8c44c463f86760cfc229463d84fe1d6a2d8c1630b6217321bdc37b0a4112fe418830e862702a405883128433086425f421b8106173c3aa821a8c73004400480b28c6b05dc483463182ee06320f3c2cb03cd18be18c86168bab017c130414d895e161a025c14d0cf6012c36f828500e61b22100c187099212640f482010a0d012e1a282a10c5e197c025816705321b22124c49d123d078612481e08a6f11ec25b827f0ff215dc0bd81730a2a10e4062853706521752317c62f029b053435841ef83b213140f7462f90e2232433d44c18502094428c88330aed0d0619181a9068107e60fc81b48303126426084250df21d842218369030200aa2d3c0590b7a06040c480a70b4d0b1e21382c68c5709bc3f7462781b21632312c2f102b5188e1d383ee8c37014c076455389b213f627e8486818320fc060414d82c61e0a09fc617029a04fc18842338aa608cc30d873f095e005c05489050d0103d600881d502c603d230dc61b0aab0a0c2aa86808c3f0a0c2a54233816208ca30dc4af0b0e1cfa119c6810e7e12bc4824005800a08ca18cc0050631185e002882a8c1300144084607800a1eea2f9c0050f71179e002867e8bbf001441042d3800a0b4a015c00500550536002814c8b9b001431845bd800a1c9202bc00500ad08c600282308b63001436d4493800a124a05ec005017916ae00286f48623001418842c1800a0b02163c005058d0c76002831c8b4f00143c242c5800a0b12165c00505950c4e00283128b3b001437e428d800a0a32153c005054d08860028220844b00141124261800a09822b8c0050eed01e600280788ab3005c2aac1630d6d154e14586e48a9b06a40ad45038f4619aa1c6c6bb0a0619aa1c3c3a7070d0c7e0028313063a0c7c1c683930ffd14a605f860a871b0e342944537921e03143d285790af6093c45e856102e616f21c6c00505820e34305827f0f921d6c31c438d800a1574163831305820c7418f82c312ca09fc47484af0ce21ffc3ad82550c7205b41d884490bd617ec3d98903002e17bc1c6844c8a5317dc00282c5058e1d8c11e84650ce1141617184770be511361788279035e04c21c6c47f07f60d142e982b705c6106422984db0eba09fc2ae89650af212f41b085e481a7034c1c64359889a0d62277c44d0e65106e3ac841a86830d0420d44eb8bce106a273c90108350fce1f9841a89cb1f4c20d44e19276106a255c71f083512a634b841a88a3114420d44a18d8a106a06ac0d508350136026841a893f1dbc20d40218042106a24ac69b0835124e346841a88df) (ReplayFast.packedGroup 6 0x105c05387ad0bd9022e34280510d66025c05e849b09321aa435b82990a0a1ae2011c68500a21acc04b80bd05321ae4011849b09321aa428286b68047008c14a829680471a1413680510d66008c29287ad00a619dc05385ec804709b40f0802300a6022c33b81890bd9025e136827905de06bc0f08023091a022a028c68504da1a8c04b86a900b2026402881af05d206fc0e7405181321a1404b86a900b209b4351861908d60a6435c805107b203a612788fd032208fc12080ab0265014605380bd06f200ec0c981a710aa17b435b849d00a1026604c86a2812f1a8c04b8099815a03a204bc3450d0a02f41cb847f04da091412b86a50c32094428e851f047e090416685a3013209e40d781c7012e008c08a829902da02d402984930d7206441bf86b707ba0d7a04cc46d013211ba0e3c68504da1a8c13c81af0046014c0df81c684930bac1f78767022e0fd2114c55d125d026e04d80bf06c50346068821d874a1dc2108c19508f9044608883c6835701bc256405580aa0f1a08cc22b04910436164821081db172c0d640bd843a0c1a047c3070aae033c13683ad011e08a41a981ab035e03b40868079017a046401b883881db014c0a780ec811f0c1c1d68557019e09b448d808f029e099408643078a860c1a04cc1f701310a5e14b807886d7029c05785eb05ae1aa2027c26d08ce11c423b846b0e2a1c4402787970d51013e027836b014e17aa1b5c26d0faa0a5c111432786b61052183c0a7015e182a05ec059076e03b2014c029017901362bc847f079a15dc25a804d11fe0c1a0b2c16504fe0c9c3ab8680864f09fc056875b0cc505960b2868101620c660548558859712bc12c416582ca1d7433141658e0619040b2869d015a099c34041ef83de11220eec32b064e0bd20b2c1dd02ca09fc05780a7002e02b4340854b085e1c5413f83450e0609b412381a706a61cc417684e10fee1d8c23b82e3079614641a041dd8e06190439b8169015a1a020b2c0ad02c9032602c821d0d2600ec06441658d021c0c32086b702ca05a439b81870b7905a60b4890682cb1a041d981dd0fc20b640f7881d02c907be0c1816483bb1a7431a873683b70da41624169895212920b2c0a70e45021e1ad826080cf0ec41ab8414800f001c21588630c11001e215814b046a0a24130835b08220fe41e0832101e603f405480b100be021c18e85ab02c209ec0b4816500ce072c00382f0805b00b44748648805b076c33386ef0cd2089c016826083b7076c0ee41e78ac6129a0eec7d90cf9076e3a8816d0cd202bc0538605049607542c4884283a70b2c35b418d86d619220bac77d0cd903c61da874081df00f422240058856001203ec0dd00fa037a026c18d096a093c47e88c70099018614186b900c21a0a04ac1750ea100b61378053090e064c016406383b2131421281ef03d2112411685c280c3058c031831706420b842fb81d900c2009c0f3406385960c6403181db01e617542ef406382c6018c07e80f101de17dc01381dd003e07c40e98331012a01e21d7c4a505061c1c32283ae895312f425a84b70506238c06283c4894b0a0c12c449f8abe15dc248c4a5094611ba182c49d06ae0c12055c01d04a9029605580a50bed032624880c9095111be23b88c088c30f541a4840a8803052403c435987ca100211bc23706b1067e03d819e800b0a340a9800488bb036424a44598a721fd220fc2210a1505060a0815300f1012e1ad804a883b01c41ae4407893a169a201c61702a60982059c27901650e1e19684a305a90bf6215815302821522107c36506060bac1c3820f05f9100618d8626859f0b3c2eb815e80fb01f409c404d809a1f321e2c04d097d086e026821a8787013429b43bf809a13021d7c04d10650e560268746855301341544383809a205a1afc04d09610d06026841e81cb0134072433f809a151219ec04d0e9d067e026819e867701343aa4101809a040219cc04d0b6d099e0268266861f013420e4135809a04d2185c04d0dd9085e0268216861301344a34307809a23820cbc04d032d02e602680b88273013409c4301809a223216dc04d0ee50b56026830e84b701342f241ad809a17a20bec04d0b5905c602685b282bf01342f1406d809a01b20adc04d02f903e602686ea819b01343ed40b3835e127a035c4830d1d01a607b80b280cf0efc0b8405587860f1429a404d868a013422c8323019a196405780a70ba50136026872100aa06b439440558616019c0358069060e0c2416a8055072a18cc1ce870b08b2083c23087ab01b21cb202ac0550592013439082d5067a0ce407c86910902236c12d8573080103e622c80f90e160b6c16a833d067e0ce449984010e5a0f3c1a086750152174a02ac15b0e5201542cb415b809a06b43904055819a19641da82d506160c24183806b00d2019c0ad83950c660d9422c805482b7033432c815f070503363d5872d05aa1a3414586d880ab083c0ad846105d60fbc1028301019a01520afc2d5079e197a026c33d067e0134499872c809b03e438582d908b20ffc131803d05aa0c2c184830700d601a4033833b072a0e84319865902b611841d7804d02bd0cee07c870b08b20ffc0b6803d067a0cec06187190ea20df4361835f08c90e0e44a82d585aa18fc396858f0d2d06b619f833903590b5616a8721070613ac07c84590cf6)))) (q (q (q (ReplayFast.packedGroup 6 0x49e09386e7098612c2093c4bf024e0496092868285fb060c17e4125816202a409285f6898701843a944bf80c212fa260c355098d12fe25f82a50dcd12fe3a984b1850a1b42255c2a1047a0e32254c26102a6181a253c7fd0a1107460e8834e894b02f436341d18d16066435e41cf83a2073a216c2770d39020e0bd841908d60d1401a86f10b9e0a8c15281f5010623e2009c01500250a9e13f84e3037e0fc4285835b054d075e21681d70959128e24c8760892b12343a040138026002c18f860e845f0cd42224007845e001a112c225000d046608c80068807100c003406380c6001a249c6a7000d117622e8006891f18bc003413f827e001a07ac0f5000d080610080068217042c003446388c6001a246c5e7000d122e255800688ff123c003447d892a001a230c617000d114e3bf800681d703ac003418f831e001a18cc319000d0e2e1c58006889f1614003438f871e001a21dc7dd000d08c6118800685c30b840034421899e001a20fc48b000d058e0b18006830b06140034335866a001a200c781000d0db61b6800686230c4400342d785ae001a157c2af000d0ff63cb8006843f087c00341d783ae001a0f1c1e3000d0fe6262800683ab075400341eb83d6001a1fac4cd000d07a60f4800683e307c400343f18986001a0c5c18b000d08ae1158006845b08b4003427782ca1b9413b868105060a142a54319885a180202fc05f000d09de1f782a104660c641508277000d0fbe0b286e487b707dc24343d9893616521ebc5631135018603087e6879b16c4003436387aa160a1aec555002d0d3e15d82bf08ad0c8641383cd11450886110800683df001c19081ee866f02bc2b84321898a133444242fd903a001a17cc7270cf10ba6443834e83b30764003429781ca1942094c4cb000d0396094855d01ca1fa40c640e584fe0392094c28103190396329811f01ca063208fc55d125a18b2072c2a50aba14e42bc83cb0b0e0cb425780070c1a194c08f812901ca05f416d86630bf212d425186610afe0f8417482970c950ba63ee810b093e195a156c3b10e810a5e306865304cd0a1e3b5800684cb13240034237883e001a117c4990e19089e33e800702c602c405485fa842b08540034225829603cc2ea80fc830f10ac17e850f08220f9c11241838306001a049c0150016004c161408d830e001a038c35d012601c404681d18f3206720e3c4831011069e1e484f3104d06062ae853909b216020b0c3cd112d0576117800681c3157427d84610afd02161138006808b011417c808501c104261d2876680af1a54485864a809b1a2c35e808f0ca5012604580490b5e1722011c13d0801001e17481090d46008c350853f0c3202b4326823d000e0134217828b04c21f5c243825d0d7201ec05b80bb0aba1fd42c083d703ee05f42da852103ce113c0ae8420809b001c17480570d5202b432682370d6601340e886b8800f0ba408486a3046e008c350853f02c21adc21581d10d72001c13087f5074a0f54048416182121a8c14586b90aba008c350823d05d202b432682970bba1f5c1c186ae80af008c35080570d5e08dc1418669015a23a43264057874e0424351828b04c21ae42ae80230d42015c1c188251256071c342405782121a8c1b181090d4609943348181055a042435183db0d6e0cdc1328669034e0c842b786ad01e60fc40b0828700ad069e1ec81090d46099433480ad0c9a234435980230d4208f445e857d0d4a069c0cfc19f04c10cde342833711a21aca1edc57d07b213c41fd43d982121a8c01186a10a7e106c21586b90d6e24ac3fa82eb0606233a091c8d50a220ff427d41038246040a1e9c0bf1285069e18181a6878315742c384b5097a093c40188ff086613540af438386ca0c0c0dd437f896e11ec46f420b87621f82084c2a10415040e05d810307b604220c0c24b049a060214bc0230d420ecc1d282970c990cde21781b9066e008c3a886a086c70a2c35c404d8c321a9401186a106a608f429f88bd08fe1edc2ae804d061e1cd42ba84bd06bf16a43fa430f879215cc1874353816e0cca1a1c7350aea12f40d6430f8aba20dc1e6830f0a4210ec2e885b4860f14841de857885d3099433442e5884e092c29a429791d21aba132c02300e61a82124c0a10b39091e2d58534846f008c1a1420b80461a8411e87630d4507862af856102bd021e3fa83d5010e10420e8c28b03a1070624481c0838f08dc35b4023850a008a0d3c365074e09220c8c24709a10626141809f00a30a0c471884d11ae057a011c0230d461a9430c82670312014432641898d4606240e880230d4a186415282a30f12082c10d418983a21a8c488802280a302b433440238d46008c35981d100a21a9430c8345018a204c2f881690b0e200c1c184bd07a60eec3fa4181816217b2099c3a51189045619d82a48133106423583a307360d1413f878702f605cc06285a10bb61714172808b88a6115c0fb81a080471a8c028808b0d0a12641228965095e0264011852b0a26110a04cc4990a4e0d9c4a0818105b9008e122802300a21a8c326875d0cd2022c4b284af0d0a12640588099127a05b44a240998a6a109c05485ec8117014435b86a30d0a2594257892b128a0bbc0b680ee80a30a6435c402380a21acc342802301921aa2011c08b0d0a008c0d3819300a21acc04b80bd0aa2) (ReplayFast.packedGroup 6 0x8940b180b105c217aa06dc27f01b500a606b870506ca0e4c1bb80ed0e36155c0148513032103ce07980188053035c382855701da0d941d083930e3606541bb80290bd6065c1f181370ada196a076c1070dae03b406b87050742044c058827f01b61b042ab81970212058c1614113820e1b5c06b870506ca0e4c07682110b39041e06b839307421c14145804106ca1ec408382830032058c18941078aba1c443d9871506aa10ac20a81530ea603fe14686c081db0e8406b870507d201042ae853907d60f541c983650f621c44374862904fe0f0c06d8715044204a41aa80ed02ee1a3c397817704fe0bc42bb8437013103b6094827f0aba14e42bf84d30a12119c07440eb8e82030c060852f06d2124c30540cb84a214643d940c989ca153418182ec81830b6410582fc815b0d6402040a5882e10642264097868a041c07f88cc811f0f340e1408b879e01ea044c01903b6173203fc12f0102038a030c16f0ea1013e10281ca808301843a9804109621b9c02781790031013e02780ad0cc9013e25886e70c7a010602081270cc90106020869f0da209b402783b700b201fc39c83af0032051406580eb014901fe020869f009e0324368404f8da2010434f82850dce023c03083450e0e1c5c1cb87630fee146428e823f0aee0cb403f8739012e013c171849f01160d84076407f875e01ea020c041024901ee056801880831b4402082850dcd010614185ff05061c1c322884d06160a92016c14b0033006401686bf0cce19f403f8681096e0302016c07f02d600b4324828504de19ac09f828b04c20ac419983fb016a0102016c07f0d02006433e847b005a22f40bd851d03bd00b60b5866f05160a1403d86830cd600b411e819f0cf213141b283a50aba06ea03dc07f0d0205ac00c81b9068a19f423d82a10cde1844145828504c21a0c335807b005a040c1eb8565047a067c24383330cf202d405b83650c4619cc1a6808909720b6c0cd833c81370f6c27e40898aa6085c280407f80fe1a0c29c816b050a0984089866b07aa00b433c808908560e940a9804a811305ac130807b050a19ac03f86830a72044c08386110aba16041ed806d02fa0ccc27884ab003219f4337856506120d0c1c185730c920c8404d81e680830ecc137861a803305ac1a2801903021a04215815d04ca0104046820101110106020822902d5065e1d281fe8303010403f8484822705ac14587f50d05018e21584a880830104031853306ce0da417c80f503f5018e01e84c5068a00641728535048a09343358605005a0b7c0998678808300f42b6856f0a2621a41fa828908910066217816b043219cc14480630032199c042811304ca0fd443483670ade01fc02084c508c600f416f824680ff0a2c0b540418d020d3423b839d02d619bc308868307f615743cf81a7100e135c0c085f302c212cc27f886d0c92057c097807f0bae010416884cc811302140f8838f0932170c143844501121644253411382d600643338085051207a40f8810b00c60a2c27784850d020e3c24c85c30112142200cc113043219cc0b584af04ca1a0400c8473064500661328681095e086433981c704260a240b5806307ea21a42b783670cde131401e8535047609142d5866b003202bc180864882270a240b58197022606660ea8261045a07a20cbc289043219cc32481990cd6065c05b87c083330a140b54197808e12241ce866f012a227c2438199032e00f4174428982da05ac3a882850cd508660b582190c560a24046822885130b64315816b0896126c114c3a90ccd086610c863901860fd41fc886904ca05ac2b782290c0a0dbc145828907ed08a606186790d0205ac01383ff04520c8e145868285f314bc1b3836905fa181424983f507f221a210cc3b5015e029c3028183092905ae33682190cfa05ac337827f04a2095428c87b30105086610c84af06450866265829905f21a0c336842f02d614ec3378611038625942ae880304aa13240b686810432111424c866685f31a0c336842f02d614ec33786110a4a109421381c312ca157440184c90d020864333838f08760dd416e8673006e01dc1dc84770ee20be41a04219865a21342fe8218872b04841ca44cd869a0e7417d44c982d612164958682864b0d8412d83250b1505ae0b587f08647070c12c416b838605ac3a9866a82d70c8c0b6866d02d61a0422d867d038619bc30880c50f8a180c0bd8173121e121414c8682890b0d142ae811f12ca200c26f84c902b505ae191866702da05ac33e81c302f605cc24244c584f21312242c66f0c2212dc3d9890f06fe15ec2b08329018a0cf20b5c16b007a0bbc085844f0f5a108425781c310d2076c2c385770d06156c18d8246864705b40dc86bf08b61a0433681c3122105ae191824b090a07540b581b109971bbc335448582da11fc33384cb0d0212140c1867d03861ed2265c4cb02da1fc2265c47f04960c8c0ea81c302d606c433588ed0d7e116e132845a89930eec2bf44c5898a19aa263c5b90a350e0e1c181c2898b0c0c0168678826b16e43df8134880f08ac20344c382de08fc12743a9850a2094335435f868a15940af86f1068a0d7a1c1c283054213c4142838d09560d14145848704ba01840c980b50aba00b43fa867907aa0d941d483830b3a06642c98666891f123c339441d883a142225fc90902e9)) (q (ReplayFast.packedGroup 6 0x24407b411b8322067c0c34079828618d4020c0410d1201ec03a864a808301041b8814280cf02a4058817d063d0106101813f00f619440a1817700ce1b5c11184af0e76082408d811f027e01e41d28155042610441a4851b05c606640204079827e1054207835b03b2070c03c4067827e019c1ab83b1027a0524205807902d606840fa8129046d088e09f86510f52036408f819b030e084635d88e90425080e37281bb828612dc3d3417d823e03aa0a1c14302fa0a14370417d82fa089c14183450df6200c1e58965037613c41c387488377089c14186fb0c761cdc04f833e821f101c02c810f060905f60cd8142819f033c09c4143844e01cc3654135805a074c15a80b983760c42021c3a1008605f42ec87c10422080c05c82d1026a0cac23940eb849603aa079c0f3038a098206ec085028500be017887d01b908860a3807881eb071c07a4219874a1f8c084421787be0f74416817d097a0eac1a1404181b20102109c0750db908460238162840f0ad40e7c14704c103a60748688830f05040c38040836b05040c3810881a70e9418180d280a7081c01c81cf00a6045e0dd81b500f1004e009886a81f7066429581970322024c07d4111822e04420a1c26f02860ad20dfc2d70da9046e0df81c300f2046c0a083a50121046e0cd81bf038601e40a7865102361aec3b286dc841b0364312413986ca0e940c38141027216720ffc07302e9071602f8018834b02a430940e9841a1b842408177034a188407441a5841a1b840bb848103fe19443698621049e011c40c84c30a3a09040e281c1059a07cc0d2420d842206e40ff82750ca2083431586d7008e00f4249803d01be09543a98251016a05b435d823b0942112413c861303b6144c08a865a842312bc31886e1097e1b4c310826508a61b941b3858702d6065c0c480f3078d0836328839300520e6c13186dd05d6016a0ffc1ff0dca083403d86350dc200f4249845b0306029c309420d895e07fc372863104ca1b82100c6d30c4206240ba41ff8da618840c4807a83fb0b8c1cc82f683f712bc046844483f302a4058861281d7075407580f304f507d61f8823682ab0ec4204850b02aa143a094c12910d5043e1ab8067093a102c087816b04461f941694155853e036207ec4d302ca1b7207bc0f702a9019607b8064803303f400c413d827a00620a4c149003104ee09d801880bf017c00c40b1816200620a3c1470031050e0a18018815302a400c41ed8afa0fea0f3c57d082507962be8598807315f401c41df8afa13b2020c58d008107661f6804083a7106c02041c7871201020e1c29b008106fe14e804083770a4c02041b5852201020d5c28b008106862748040833f138c02040d981b201020cdc2990081066618d8040832f15a402041918ace01020c3c54f008104e61d3876c826b04d409c407d8a720f02017c02f00f9060620c86b482f70e5c28b416f8a7a12420b2c54708dd058e24184cc82b7060c0cc415385720b3a0a2c183045d04de0ae81d2825f0e8c3e3412d84ee07b208ac56f0b7503d62b6814481d7092c07a40c584560e2a04cc425025d001e132800680530e8c0144083817a13841bc82ec8047008c00c407584fe1d6c13f82a3018a0d14075808300ea1d8c0b2827f04aa05b422d84770a3a00bc04c81f502a604b41ca40758eba09fc04c807511ae096425d825b0fed03160ad808304fe1d8c12a851902da15dc257811506ea2224224842502c604dc18980c482c709fc12a816d01061d8c28c8577095e04541ba888902c60c7405880c482c702a4062411584fe020c0ad852d0ec614642bb84af0ea61b0412a816d047602640b18115084e1734062416b87ca010208ac629085e09fc22284650a6a010413c811512561dd20b1c52f06e611220adc27f01060ec43a0852f100a1d8c25787f281d7020c06b839307460e841cd80eb0051020e041875d044d054e13f82a481d7082c07583f507f2004a0a5c317062900c6018803303ca187208fc56b0081045608f8789022905160ec81aa827f163c020412184160ec416c8357092e101411c8093062a14bc3d84099813203163ae8018813302a40b180b1056d020e13f875b0542097c25b83ef128a13c40bb808307360e8c014812104fe0d1425e84b5086610dc062813f0d2a18541078813078a02640f0823d060d04fe1a284af01060e8c01483570456127420385090b1e134c3a48040824309fc1a282b90de60dfc381820f06ae11ac3c381770d1608ac24e87450e861d2a041c27f01060ae41bf87030ec6146411e85770d7a12bc12a816d0eba08c400c40838ec609fc12a827f0a3215dc3d2823f121e03140bb817b005e056c1dc83bb01061164020408384fe14642bb8177095e0a843d983ef0b1e020c06c845d054e06fc285835510ed01d6186827f0ac20d143d9813f028a244c2bb80c50af20eec1de807504a209543a9802f0a3a08fc2cf801b003a038c06f81210546083427b84f509f20cec19c82fb0b8e0df40d0845505cd05161d1802907360e4c13f88e50ac215dc25780ea82830fa4020413f84fe238c113412f87f2124a093c42b08be0e441c2814105ba061c1ad807907ce0dd4207412583f210740da411383fa12b2083c367048a1e3a076c753050601ea06dc3e304920f1a014c3a101da035c014870901b61b5c3a982830032) (ReplayFast.packedGroup 6 0x1e00380008217042c000419f892600020c7c4210001061e19a8000830b07bc0004145828a00020c1c18300010606156800082f3118c000417785ca00020b9c62b000105c622d8000816702cc0004169841600020b3c019070d058600c859e81e303c400040ef81de00020afc3d900010566177800082ab1384000403d807a00020a9c48d0001053e131800082930ffc0004147842a0002007c00f0001050e421800082830bf4000413d883e000209dc18f000104e600c8340818b0314000412f91120002094c44f0001049e1c78000824b10ec000405b80b60002091c52d0001046e16e800082331004000411186da0002080c78b0001039e00c82d481cb1eb400040d387fa0002067c3f90001032e22380008187110400040bb87ea000205bc2df000102d62218000814b111400040a18892000204ec427000102461328000810f1264000407d85b2000203bc49b000101660008199007a003c13280d908b6052c092815880ab065c0b5836700a90116000842b001e09940ae81270a0d00ce0618000803310bc00040038d7a14e411e8636800300044848019000600cc00c807502e900ce03d829680330a14001855d00321af40018539057e0af411e852080330a14001855d022200041d0853902860a840188033071a11ec25b8019034e0584491807f024500ce0008033008a0f240a18003000208f445e87b70aba14e43a88173086214841a9871c808b050c0018837086a1d42019c1430006000411e88bd0f6e14e403e8353061e050c00180010aba20dc39a84bd06bd009606e84f103d9006600c80028047134c11b40198aba20d40a140018002050c1b8803300f600040128003052e01141d886d700460062022c02502860004047890280670244000402f864e0982012c2850286000401182a10fb204a2011c1bb000100660a18177038200cc1298143090205dc28e843d05721cec0e0812f059a07cc378821a8003000c0a180010032008c23486888047008c012800080470064000864b0c2a00bc1428686803300040128001028612dc001801900460ec4047858680330a140008143096e000c2c382830062006423f818d004200be11e8143096e11ec00185390e96161c141883704ba1fd41eb88e9016e02ec1dd83e104b617d43e2843e804700040118025828601ec25b89050005008e001802300ea0392011c0010286000c2ae87b30506008c00c847f03f1008e0008285003211fc0a180030aba14e43d9828308f612dc0c680a90162008401482c3058a026c0698529005d008605480ca803324ac00140018002006430a868b004a01ea00cc0010c96006403a8688803310b42158403000614e41558086800b029c160400180020064002816702861af430e8020800b006400281430c421b4c010c16900f5000600c83b3085a08ac1368001093a016408c80a7019e0c12000c019017a0de41368005085a08ac0a182ed014a06fc00082f104f2139c0d7802101ce09a2000c27f017a095c06b80030a72050c1b5817b000211b40b2803303ee040200cc003000a10b414b8019004601141088075052d011624e835705e608ac10780450006050c23584190a72157402088af0e92134c26d8509095e15d421c818107760ca40a94045841e1aec369814308d6000c29c8419006a0ec408d40238006001414b8075085a00140118018804b05a40a1402382860ec41ab86d30c4205a400185390aba160c1ea840d052a008a00cc005085a011400c813d00060a5c03a813a8033006418182f106ca0e9400185390aba11fc0128041115e0f543a4859d09a602d403b879502b1009631081388033050c23580030a720a5c20c8035006e0d941d2855d0272010445783d50eba08642ce80250142027400c4139874a000c09c8142827b0bc41768003052e084c09e83f3008104f6001829711d21aea09dc0290dae1b7440786ba82731b4c35d811b847a023c03e4045800a10b402281af05e2000c14b822b028601d4369862102d211fc0c281a4808b000c14b80290a7215740a1841908d600d408d821300ea1b4c36b816902ca0b3417184dd09b60c9441b84bd08b20f7410b815f008a1bc41bd411b800614e401b855d074a0d8c1594005885a0a8408d80050253050c35e861d02d20e3208dc0030a7210ac039802d010d045e1ea864680db05c403685a10b8e068c1214017816202a400b40cb816219c205cc0b90195000e0d58002822301ec0c6406f833201bc0e38158821f04ec11040cb856a051c08b404180ea193a001c0cb00ea032c0018143008205e403d40f783fe1aea067c7990055032e25f800280f3080434440038356000a026c3a5028204e404e840e80930574417400381ee01d400140418c1a194c0b4818c8007000c3068653028605a40c6800382360d1407b827f008206e40a180cb04ee04fc03d810f00060de4067804d0c3a0efa001c13f045606e425282ed000201e406c82f10222083419883f101f606bc056886e800311ac20c8035077e0aec000800305721ba41cb80488237059c07b410f8766043a088c0d905e21432025c14f009503de0a186210da605a403d865103361aec11e80f70fae1b7207bc19b0d7604e405a833280f3036423e4041828601e434480410c2a1a2c1df40918c6a050a009c14102720d941d284290236004c0cb8111081e))) (q (q (ReplayFast.packedGroup 6 0x642168011000600ac387869508ee0022015c001003200442168003006e00ac23b80090d16157414188030b0e01cc471868702ce0e9408b82b2801300040ae80910856003c09380c5011a141c0d182c906920d6c17d803f01a6072c13581b7040a06740f5800900c900ae21580030d1e0314039835b01fd00662168011005a0064142800a804b06940294019885603141ad800f01ba0a3400c4011802206aa00bc0170aaa053400fc09d03060292008c285107601ec00f883b04e6004410f815d021e07b42304011812602440e78010803f20ec00f8025003e09dc11a800f04de0a841c68487032602340e4401f803e009e4958000803f20ec00782770033000411a80030122049c04681f1016e07a402f81b700ba072a001c01f050a0004001801900fa057c0b4812103420614238853b004e00c40e88188804f057c064401f800200cc01d801900060ec40b4807d03020da4034801f05fe0d4404c87fe804301f40c0852f06d201a401380a105060b2a00ec183025d00664848002802b20940004003850a005403e80190006050200cc00101620084054823d0ebe17ba00ac077011a04040c781290a4a14ac298800302090046230826100be0abc0e2400b88560122002c42b005d000e0e780f28003000c0008199007a0914083811f0a6a005404c819f0176002a001c001000a06ac00183b3011e004407480050766066401e8019003a02ec06787fe803b00f40028199076600640cf80f5023602840a0816d03b611d40d3886e80330d9c08a8019015e0c72008c1990039000e00081ab00220fbc0cc801d00f209fc001812b0ea61a1a001c11f0332001401e817d0006067c07a81db0a6a08ec2d5824f0236014200ec03d02b20394046817908fe007408a82c0802304f40a38058800712bc045857a80030014000800304f200f400883b3011e00ac04180e912ca12bc0cf8245002a048c29a402b800a057c0b9865501d10046015800480070a14000c003000100160028045002202ec0678045023e001413c87eb000a09e401e834a802300f40cf8279048a004400ac36703b604440d8818306320052026c2b905761ba4014804c80a305b40504045800a01141428296808b01d40288345000a011414286d700aa06e4059813d02aa042c21684d303ca0bb42578483074a038202ac00501d209d4141808f074a03540fc404580fa05cc0a78149076203040bc80bb019e062c022805a80a3014441d818c80a301d425f828500090136244889c800b01340cc80050d7a194c41482b9057600f40a481710dd200a4381848305ee011c345815908fe00740728115056d01360018004801f021c13b4005809a05b40028001011a09cc00787510d9e187402086870d76062409a400f807a003c0a580d9027e014407d80ac809b0014000805500821aec30e8171009a1b3c03581890d0d0156002800102e201b413883ef00de0a0c02a80e900ea183415440558292066401e815901ca073400e81a9032e0d9c02a816b01460c72037c001000a01b40c6807500c101b6039804c80d7066401e815901ca00742d58054809b074c0a48199007a02e4026827305da05640728179015204c40d482c0800b0004002804103561aea030c17d03f10016414800480a3062c0c1808d033200f422882c3027602d408d8191038e044c0374011823e14d2002c00102921c040cc803d02e21d4c141818d016202a41ae800500a2004403580610236030c1608191038e075a030c0a1028212bc2f585ef013601fc3e0809500c20332035c19701d60c72008c0cb003a02dc0cb8367048d001601e815901ca05e4054801d0582065c0754001800a000400883b3011e01ac35d861d00f6161c13384af02161a1a035c06d047a01ac0a680ee80db056431680e8802300ac002c001052e01d407b4001800a004403686cf0c3a01ec141818900021a1a036c0ed002101ae0b6881b00f501461a3806b0859000601e81590002161a015c83b00f50076065812902350016008800f007a02440b8819f016a060c00240198ade05da008c01102da241c008818302da1d440104011805606bc2ae808504e6014405f81570266119c018815b095e030c0c3801106ce140c1bb818d0726025c3a8809b05420d140f68081020601fc247801d003201b2099c02b035e021402880bf04e6157401e80ef0196051425782c9002201ac2818081012f00b40794081813607b43db848f073a0d340b1809705ea02042dc406b868e01aa008c00900220d742bb4051850600c440183d10c3e0144064c0730d0d02fe01580c9035e02140dd8467054200f405084af046602a41a281c102661c140c68021016208f43a885ef0c1602fc0de41c184e607b4247818d004202c41cf834d012e01fc3db809b098e17ba0ddc03d0196032605b80a90581021601e815901ca042c0428179025212bc06482c1120a02a2064c1590192122c2d281de835f01f40b98149029e05e405d80cf03c6060c0c58273008a016c1d8883b012707b4103404581260b0c0d78168805701140b88183001e00f404880b5005606be41d80a8800307ec0004043858e000200cc0190085052e0a58000834f1ec4000409981320002090c1210001020e041800082b7056c00041a5894600020d1c4c10001030606080008317062c000408d811a00020d0c3370001) (ReplayFast.packedGroup 5 0x242403d400781ae00160058009002e194c30682a90006000400b860d0ca600240058281002a14ec00383ef024204fc0028657002611dc32e82e30022238c3258139109a07840ee80f8802f01d400440159212002e005818c8023049c08680c48017002400380668013000c00580090c421b4c0c48003000219440058011001211c431086d305061d4c128823f0482095446b88e3013e05840d68021003602ac2df80290dae038c06f81fd023a031a005c00700060182004c003001600243728007002204fc09080130dae1b7400080030ca21a2447386bb000e066a005c00300021b94115808d001e00240488007024a029401b86d7082e242409f81b501fa141a004c00302e9001e001829700ea000c00380270dc9001e0018009052e00540038075000600040908541001611dc01b855d0d12011c00b821305c605ec0fe83dd0592000400186d309e2024409c8283003a000c0fc40178aae0092003c003052e00540048003000213c40078121001611dc01b8091024e001c046822b003e0b2405b80a50582105c068821303fa1cac2a8401580060a5c03a8011800612fa004c00300020a5c00481210052002c008801504260b8c00b83810081005e00180010d760f4c344401580060a5c03a8003074a1aec11e808f04a100460008003052e0024090800b08ee09c400882130002049c06982c9007e07f2008c00900020d941d28121006e001c4654009800609c414b81e7001201d400186bb002a1a22005c00300ea1b5a004c00109e2003c09280c5024e08ac19780708007000c0d54005800200dc0da87048007000c0088027000214ec03d82830b0e238c40180050e06002a002c587095e00040ae842b0a7609841ad87d10e91000e000892b0002000c00280190aba14ec00482830b0e15e4471800b82ce1d22004c001000600241bc80050372157429d80110016008c0068016801700040168003001604b2004c00112560a1400440258b820872011c09108560a3c146858106b6008a00cc04d0ca5002600281b90022000c13980630e62187c09b8024800b00440048027085a05441d980048013009c0008003001210b400c828300561a3c34588030b0e05bc1e583d101cd00ae0ae8091002210ac001800f024e0314046850706b6000405b81a500ba013c01c4009804e0022012c001006e0e941b281a7032a022408c87ff07c60424159852301b500260008011085a10ac048815d001200ac34a800f011a0a1413780250a0d00ae000842d085614ec1d6855d04c20d8c0254009800210b40ae80110856000c01b800900521c14325800f000e02340d18109034a0f8c0d940098002)) (q (ReplayFast.packedGroup 3 0x29c057804300120ecc2bb8153095e03c41bb80a505920034005800f017a0e5c17188b902c9003e001800500020044003807b04fa11c437b8251013e14ec28e80350d7a0cfa003c003000a001c000807b002209f429d800907de048401b800f0d16108c34782510dee146434388e300ae0b8c09c400f800a003c03d801104fa029c057804304a214642bb8255095e05b40524011800a000c000817f0daa02bc03d801108f21884369853b00120ecc047818907de048401b86d700261aec48589270dba0b8c128851d08ae00560ea81930285004e07680048023001400186890dee06fc35d400b800a0dac3604009800a) (q (ReplayFast.packedGroup 1 0x29c001827d000211e429d82510476147401a825504ce05b41a78015056d000e0018005000201ec008827d000e09540b6847104a2147428c86f709e2) (ReplayFast.packedGroup 0 0x14008807b015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470677 : (runProg 6 (evenMask 217) (s2470677,get4 s2470677 0) p2470677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h22 h26 h28 h58 h60 h62 h64 h74 h93 h94 h95 h106 h110 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470677 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1171 71),(R (R Z2456 u64 64) u176 176),Z3820⟩,⟨(R u7 Z341 7),(R u62 Z1516 62),(R u60 Z2662 60),Z3976⟩,⟨(R u7 Z714 7),Z1868,(R (R Z2885 u64 64) u184 184),Z4094⟩,⟨Z894,(R Z2194 u171 171),(R (R (R Z3233 u31 31) u64 64) u191 191),Z894⟩⟩,⟨⟨(R u65 Z64 65),Z1212,Z2511,Z3909⟩,⟨(R u65 Z424 65),Z1606,(R Z2698 u124 124),(R Z4000 u22 22)⟩,⟨Z764,(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4120⟩,⟨Z938,(R u60 Z2242 60),Z3319,Z938⟩⟩,⟨⟨Z156,(R u57 (R u26 Z1245 26) 57),Z2579,Z3931⟩,⟨Z509,(R u101 (R u65 Z1692 65) 101),Z2780,Z4038⟩,⟨Z794,(R u101 (R u71 Z1988 71) 101),(R u57 Z3010 57),Z794⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2316 101),Z3469,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z290,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2644,Z3954⟩,⟨(R (R Z571 u28 28) u140 140),Z1761,Z2833,Z4073⟩,⟨(R u65 Z843 65),(R u57 Z2076 57),(R u62 (R u57 Z3111 57) 62),(R u65 Z843 65)⟩,⟨Z1112,Z2404,Z3663,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1182,Z2466,Z3866⟩,⟨(R u71 Z364 71),(R u95 (R u93 Z1582 93) 95),(R u60 Z2667 60),Z3984⟩,⟨(R (R Z728 u31 31) u143 143),(R u37 Z1879 37),Z2908,Z4102⟩,⟨Z906,Z2218,(R u95 Z3244 95),Z906⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1220,(R u121 Z2525 121),Z3915⟩,⟨(R u106 (R u74 Z473 74) 106),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 Z2729 101),(R Z4005 u22 22)⟩,⟨Z772,(R u37 Z1910 37),(R u121 Z2938 121),Z4124⟩,⟨Z947,(R u106 Z2253 106),Z3324,Z947⟩⟩,⟨⟨Z162,(R u121 Z1277 121),(R Z2592 u122 122),Z3939⟩,⟨Z522,Z1712,Z2792,Z4043⟩,⟨Z799,Z2011,(R u57 Z3014 57),Z799⟩,⟨Z1018,(R u62 Z2332 62),Z3505,Z1018⟩⟩,⟨⟨(R u7 Z315 7),Z1391,Z2648,(R Z3961 u22 22)⟩,⟨Z581,Z1791,Z2841,Z4079⟩,⟨(R u65 Z856 65),(R u121 (R u106 Z2100 106) 121),(R u121 Z3143 121),(R u65 Z856 65)⟩,⟨(R Z1124 u94 94),Z2414,Z3670,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1200,(R Z2485 u110 110),Z3897⟩,⟨(R u71 Z369 71),(R u95 Z1588 95),Z2679,Z3988⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),(R u57 Z2919 57),Z4108⟩,⟨(R Z916 u90 90),Z2222,Z3299,(R Z916 u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1224,Z2545,Z3920⟩,⟨(R u106 (R u74 Z484 74) 106),(R u95 Z1642 95),Z2754,(R Z4010 u22 22)⟩,⟨Z777,(R u101 Z1934 101),(R u121 Z2943 121),Z4143⟩,⟨Z958,(R u106 Z2260 106),Z3382,Z958⟩⟩,⟨⟨Z182,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),Z2613,Z3945⟩,⟨Z535,(R Z1737 u42 42),(R Z2804 u126 126),Z4049⟩,⟨Z803,Z2048,(R u121 Z3038 121),Z803⟩,⟨Z1022,(R u62 Z2349 62),Z3551,Z1022⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1443 u90 90) u124 124),(R u60 Z2652 60),Z3967⟩,⟨(R u93 Z631 93),Z1817,Z2859,Z4084⟩,⟨Z868,(R u106 (R u74 Z2147 74) 106),(R u62 Z3166 62),Z868⟩,⟨(R Z1128 u94 94),Z2421,Z3745,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨Z35,(R Z1205 u22 22),(R u57 Z2490 57),(R Z3901 u22 22)⟩,⟨(R u1 Z401 1),(R u95 (R u93 Z1592 93) 95),Z2686,Z3993⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 Z1895 101),(R u57 Z2925 57),Z4116⟩,⟨Z926,Z2232,(R (R Z3312 u124 124) u126 126),Z926⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1228,(R (R Z2562 u58 58) u178 178),Z3926⟩,⟨Z497,(R u37 (R u1 Z1666 1) 37),Z2765,(R Z4016 u22 22)⟩,⟨Z782,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3000 57) 60),Z4157⟩,⟨Z970,Z2276,Z3390,Z970⟩⟩,⟨⟨Z187,(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z2620 u179 179),Z3949⟩,⟨Z551,(R u106 Z1752 106),Z2815,Z4068⟩,⟨(R u1 Z814 1),Z2056,(R Z3050 u124 124),(R u1 Z814 1)⟩,⟨(R u93 Z1058 93),Z2388,Z3641,(R u93 Z1058 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u95 (R u93 Z1489 93) 95),(R u60 Z2656 60),Z3972⟩,⟨Z668,(R Z1843 u164 164),Z2875,Z4090⟩,⟨Z880,Z2170,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z880⟩,⟨(R u71 Z1161 71),Z2434,Z3757,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u95 (R u71 Z1172 71) 95),(R (R Z2458 u64 64) u176 176),Z3821⟩,⟨(R u7 Z342 7),(R u62 (R u26 Z1519 26) 62),(R u60 Z2664 60),Z3979⟩,⟨(R u7 Z716 7),Z1869,Z2896,Z4095⟩,⟨Z897,(R Z2195 u171 171),(R (R (R Z3234 u31 31) u64 64) u191 191),Z897⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1215,(R u121 Z2516 121),Z3910⟩,⟨(R u65 Z430 65),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u37 Z2703 37),(R Z4002 u22 22)⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4121⟩,⟨Z940,(R u60 Z2243 60),Z3321,Z940⟩⟩,⟨⟨Z158,(R u57 Z1251 57),(R Z2588 u122 122),Z3932⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2783,Z4039⟩,⟨Z796,(R u101 (R u71 Z1997 71) 101),(R u57 Z3011 57),Z796⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2320 101),Z3488,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z293,(R u95 Z1374 95),Z2645,Z3956⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1773,Z2834,Z4074⟩,⟨(R u65 Z847 65),(R Z2086 u42 42),(R u57 Z3116 57),(R u65 Z847 65)⟩,⟨Z1115,Z2409,Z3665,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,(R Z2482 u110 110),Z3868⟩,⟨(R u71 Z366 71),(R u95 (R u93 Z1583 93) 95),Z2674,Z3985⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),Z2909,Z4103⟩,⟨Z909,Z2219,(R u95 Z3247 95),Z909⟩⟩,⟨⟨(R u65 Z71 65),Z1221,(R u121 Z2529 121),Z3916⟩,⟨(R u74 Z477 74),(R u95 Z1638 95),(R u101 Z2736 101),(R Z4006 u22 22)⟩,⟨Z774,(R u37 Z1911 37),(R u121 Z2939 121),Z4125⟩,⟨Z948,Z2254,Z3327,Z948⟩⟩,⟨⟨Z179,(R u121 (R u93 Z1279 93) 121),(R Z2593 u122 122),Z3940⟩,⟨Z525,Z1724,Z2795,Z4044⟩,⟨Z800,Z2027,(R u57 Z3015 57),Z800⟩,⟨Z1019,(R u62 Z2339 62),Z3506,Z1019⟩⟩,⟨⟨(R u7 Z316 7),Z1425,(R u60 Z2649 60),Z3963⟩,⟨(R u74 Z587 74),Z1799,Z2843,Z4080⟩,⟨Z859,(R u121 Z2102 121),(R u121 (R u93 Z3144 93) 121),Z859⟩,⟨Z1125,Z2415,Z3701,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1201,Z2486,Z3898⟩,⟨(R u71 Z370 71),(R u95 Z1589 95),Z2680,Z3989⟩,⟨(R u95 (R u71 Z745 71) 95),(R u101 Z1890 101),(R u57 Z2922 57),Z4109⟩,⟨Z917,Z2223,Z3300,Z917⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1225,Z2548,Z3923⟩,⟨(R (R u74 Z487 74) u90 90),Z1651,(R u62 Z2755 62),(R Z4011 u22 22)⟩,⟨Z778,(R u101 Z1938 101),(R u121 Z2944 121),Z4148⟩,⟨Z961,(R u106 Z2262 106),Z3384,Z961⟩⟩,⟨⟨Z184,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R Z2615 u179 179),Z3946⟩,⟨Z540,(R u106 Z1749 106),Z2806,Z4065⟩,⟨Z804,Z2050,(R u121 Z3039 121),Z804⟩,⟨(R u93 Z1051 93),(R Z2351 u42 42),Z3613,(R u93 Z1051 93)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1444 u90 90) u124 124),Z2653,Z3968⟩,⟨(R u93 Z635 93),Z1818,Z2862,Z4087⟩,⟨(R u26 Z873 26),(R u106 (R u74 Z2152 74) 106),(R u62 Z3178 62),(R u26 Z873 26)⟩,⟨(R u7 Z1135 7),Z2427,Z3746,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1206 u22 22),(R u57 Z2493 57),(R Z3902 u22 22)⟩,⟨(R u1 Z402 1),(R u95 (R u93 Z1594 93) 95),Z2689,Z3994⟩,⟨Z758,(R u101 Z1896 101),(R u57 Z2926 57),Z4117⟩,⟨Z928,(R u60 Z2233 60),(R (R Z3313 u124 124) u126 126),Z928⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1235,(R (R Z2563 u58 58) u178 178),Z3927⟩,⟨Z499,(R u37 (R u1 Z1672 1) 37),(R u62 Z2767 62),Z4035⟩,⟨Z787,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3001 57) 60),Z4158⟩,⟨Z971,(R u37 Z2278 37),Z3425,Z971⟩⟩,⟨⟨Z188,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2641,Z3950⟩,⟨Z553,(R u106 Z1753 106),Z2817,Z4069⟩,⟨(R u1 Z821 1),Z2057,Z3105,(R u1 Z821 1)⟩,⟨(R Z1072 u69 69),Z2392,Z3644,(R Z1072 u69 69)⟩⟩,⟨⟨Z334,(R (R u93 Z1498 93) u94 94),(R u60 Z2658 60),Z3973⟩,⟨(R u74 Z683 74),(R Z1844 u164 164),(R (R Z2880 u64 64) u184 184),Z4091⟩,⟨(R u26 Z884 26),Z2183,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u26 Z884 26)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z2435,Z3774,(R u95 (R u71 Z1163 71) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1174 71),(R (R Z2460 u64 64) u176 176),Z3823⟩,⟨(R u7 Z343 7),(R u95 (R u93 Z1580 93) 95),(R u60 Z2665 60),(R Z3980 u22 22)⟩,⟨(R u7 Z720 7),Z1870,Z2906,Z4096⟩,⟨Z902,Z2202,(R (R (R Z3235 u31 31) u64 64) u191 191),Z902⟩⟩,⟨⟨(R u65 Z68 65),Z1217,(R u121 Z2519 121),Z3913⟩,⟨(R u74 Z467 74),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u37 Z2706 37),(R Z4003 u22 22)⟩,⟨Z768,(R u37 Z1907 37),(R u121 Z2936 121),Z4122⟩,⟨Z943,(R u106 Z2250 106),Z3322,Z943⟩⟩,⟨⟨Z159,(R u121 (R u93 Z1274 93) 121),(R Z2589 u122 122),Z3937⟩,⟨Z514,(R u101 (R u65 Z1703 65) 101),Z2786,Z4040⟩,⟨Z797,(R u101 (R u71 Z1999 71) 101),(R u57 Z3012 57),Z797⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2322 101),Z3500,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R Z295 u69 69),(R u95 Z1378 95),Z2646,Z3959⟩,⟨(R u74 Z573 74),Z1787,Z2837,Z4075⟩,⟨(R u65 Z849 65),(R u121 (R u106 Z2093 106) 121),(R u57 Z3117 57),(R u65 Z849 65)⟩,⟨Z1121,Z2411,Z3666,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1191,(R Z2483 u110 110),Z3895⟩,⟨(R u71 Z367 71),(R u95 Z1584 95),Z2676,Z3986⟩,⟨(R u95 (R u71 Z739 71) 95),(R u37 Z1882 37),Z2910,Z4104⟩,⟨(R Z912 u90 90),Z2220,Z3258,(R Z912 u90 90)⟩⟩,⟨⟨Z88,Z1222,(R u121 Z2532 121),Z3918⟩,⟨(R u106 (R u74 Z479 74) 106),(R u95 Z1639 95),Z2748,(R Z4007 u22 22)⟩,⟨Z775,(R u37 Z1913 37),(R u121 Z2940 121),Z4130⟩,⟨Z950,Z2256,Z3328,Z950⟩⟩,⟨⟨Z180,(R u121 (R u93 Z1280 93) 121),Z2594,(R Z3941 u22 22)⟩,⟨Z526,Z1728,Z2798,Z4045⟩,⟨Z801,Z2028,(R u121 Z3036 121),Z801⟩,⟨Z1020,(R u62 Z2343 62),Z3545,Z1020⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1428,Z2650,Z3965⟩,⟨Z597,Z1813,Z2856,Z4082⟩,⟨Z864,(R u121 Z2106 121),(R u121 (R u93 Z3149 93) 121),Z864⟩,⟨(R Z1126 u94 94),Z2418,Z3703,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1202,(R Z2487 u110 110),Z3899⟩,⟨Z386,(R u95 (R u93 Z1590 93) 95),Z2683,Z3991⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 Z1891 101),(R u57 Z2923 57),Z4110⟩,⟨Z919,(R u60 Z2229 60),Z3310,Z919⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1226,Z2554,Z3924⟩,⟨Z493,(R Z1658 u94 94),(R u62 Z2758 62),(R Z4012 u22 22)⟩,⟨Z779,(R Z1957 u110 110),(R (R u121 Z2945 121) u122 122),Z4152⟩,⟨Z964,(R u106 Z2264 106),Z3385,Z964⟩⟩,⟨⟨Z185,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R Z2616 u179 179),Z3947⟩,⟨Z541,Z1750,Z2808,Z4066⟩,⟨Z805,Z2051,(R u121 Z3040 121),Z805⟩,⟨(R u93 Z1054 93),Z2382,Z3632,(R u93 Z1054 93)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1446 u90 90) u124 124),Z2654,Z3969⟩,⟨(R Z647 u69 69),(R Z1839 u164 164),Z2863,Z4088⟩,⟨(R u26 Z878 26),(R u106 (R u74 Z2158 74) 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u26 Z878 26)⟩,⟨(R u7 Z1139 7),Z2432,Z3753,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1209,(R u57 Z2497 57),Z3905⟩,⟨(R u74 (R u65 Z415 65) 74),(R u95 (R u93 Z1595 93) 95),Z2692,Z3995⟩,⟨Z759,(R u101 Z1898 101),(R u57 Z2927 57),Z4118⟩,⟨Z932,(R u60 Z2240 60),(R (R Z3316 u124 124) u126 126),Z932⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u26 Z1239 26) 57),(R (R Z2565 u58 58) u178 178),Z3928⟩,⟨Z500,(R u37 (R u1 Z1677 1) 37),(R u62 Z2770 62),Z4036⟩,⟨Z788,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3002 57) 60),Z4161⟩,⟨Z973,(R u37 Z2281 37),Z3427,Z973⟩⟩,⟨⟨Z189,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2642,Z3952⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R u106 Z1755 106),Z2824,Z4071⟩,⟨(R u1 Z827 1),Z2059,(R u62 (R u57 Z3106 57) 62),(R u1 Z827 1)⟩,⟨Z1106,Z2394,Z3645,Z1106⟩⟩,⟨⟨(R u7 Z339 7),(R u26 Z1512 26),Z2660,Z3974⟩,⟨(R (R Z702 u94 94) u110 110),Z1865,(R (R Z2881 u64 64) u184 184),Z4092⟩,⟨(R Z887 u22 22),(R Z2191 u171 171),Z3211,(R Z887 u22 22)⟩,⟨(R u71 Z1167 71),Z2437,Z3813,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u95 (R u71 Z1175 71) 95),(R (R Z2461 u64 64) u176 176),Z3854⟩,⟨(R u71 Z361 71),(R u95 (R u93 Z1581 93) 95),Z2666,Z3982⟩,⟨(R u7 Z723 7),(R u37 Z1873 37),Z2907,Z4101⟩,⟨Z903,Z2217,(R (R (R Z3236 u31 31) u64 64) u191 191),Z903⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1219,(R u121 Z2523 121),Z3914⟩,⟨(R u106 (R u74 Z470 74) 106),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 Z2712 37),(R Z4004 u22 22)⟩,⟨Z770,(R u37 Z1908 37),(R u121 Z2937 121),Z4123⟩,⟨Z945,(R u106 Z2251 106),Z3323,Z945⟩⟩,⟨⟨Z161,(R u121 Z1276 121),(R Z2591 u122 122),Z3938⟩,⟨Z519,(R u101 (R u65 Z1704 65) 101),Z2791,Z4042⟩,⟨Z798,(R u101 (R u71 Z2000 71) 101),(R u57 Z3013 57),Z798⟩,⟨Z1017,(R Z2325 u110 110),Z3501,Z1017⟩⟩,⟨⟨(R u7 Z306 7),(R u95 Z1384 95),Z2647,Z3960⟩,⟨(R u74 Z574 74),Z1788,Z2839,Z4078⟩,⟨(R u65 Z853 65),(R u121 (R u106 Z2096 106) 121),(R u121 Z3142 121),(R u65 Z853 65)⟩,⟨(R Z1123 u94 94),Z2412,Z3668,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1199,(R Z2484 u110 110),Z3896⟩,⟨(R u71 Z368 71),(R u95 Z1585 95),Z2677,Z3987⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2911,Z4106⟩,⟨(R Z914 u90 90),Z2221,Z3298,(R Z914 u90 90)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1223,Z2541,Z3919⟩,⟨(R u106 (R u74 Z481 74) 106),(R u95 Z1641 95),Z2753,(R Z4009 u22 22)⟩,⟨Z776,(R u101 Z1932 101),(R u121 Z2942 121),Z4131⟩,⟨Z952,Z2258,Z3357,Z952⟩⟩,⟨⟨Z181,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2607,Z3943⟩,⟨Z529,(R Z1734 u42 42),(R Z2800 u126 126),Z4046⟩,⟨Z802,Z2029,(R u121 Z3037 121),Z802⟩,⟨Z1021,(R u62 Z2345 62),Z3547,Z1021⟩⟩,⟨⟨(R u71 Z319 71),Z1437,Z2651,Z3966⟩,⟨(R u93 Z628 93),Z1814,Z2858,Z4083⟩,⟨(R u26 Z866 26),(R u121 Z2109 121),(R u121 (R u93 Z3150 93) 121),(R u26 Z866 26)⟩,⟨(R Z1127 u94 94),Z2420,Z3706,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1203 u22 22),Z2488,Z3900⟩,⟨Z387,(R u95 (R u93 Z1591 93) 95),Z2685,Z3992⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u57 Z2924 57),Z4113⟩,⟨Z922,(R u60 Z2231 60),(R (R Z3311 u124 124) u126 126),Z922⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1227,Z2560,Z3925⟩,⟨Z496,Z1659,(R u62 Z2764 62),(R Z4013 u22 22)⟩,⟨Z780,Z1958,Z2999,Z4154⟩,⟨Z969,Z2267,Z3386,Z969⟩⟩,⟨⟨Z186,Z1341,(R Z2618 u179 179),Z3948⟩,⟨Z546,Z1751,Z2811,Z4067⟩,⟨Z811,Z2054,(R u121 Z3041 121),Z811⟩,⟨Z1056,Z2385,Z3635,Z1056⟩⟩,⟨⟨(R u71 Z332 71),(R u95 (R u93 Z1487 93) 95),(R u60 Z2655 60),Z3970⟩,⟨Z652,(R Z1842 u164 164),Z2872,Z4089⟩,⟨(R u26 Z879 26),(R (R (R u106 Z2164 106) u110 110) u122 122),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u26 Z879 26)⟩,⟨(R u7 Z1148 7),Z2433,Z3756,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1210,(R u57 Z2499 57),Z3906⟩,⟨(R u74 (R u65 Z418 65) 74),(R u95 Z1604 95),(R Z2697 u124 124),Z3998⟩,⟨Z761,(R u101 Z1899 101),(R u57 Z2928 57),Z4119⟩,⟨Z935,Z2241,Z3317,Z935⟩⟩,⟨⟨Z141,(R u57 (R u26 Z1244 26) 57),(R (R Z2567 u58 58) u178 178),Z3930⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),(R Z2776 u22 22),Z4037⟩,⟨Z790,(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3003 57) 60),Z4164⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2313 101),Z3430,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z287,(R (R Z1365 u28 28) u155 155),Z2643,Z3953⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),(R u106 Z1758 106),Z2829,Z4072⟩,⟨(R u65 Z840 65),Z2064,(R u62 (R u57 Z3110 57) 62),(R u65 Z840 65)⟩,⟨Z1109,Z2401,Z3651,Z1109⟩⟩,⟨⟨(R u7 Z340 7),(R u62 (R u26 Z1513 26) 62),(R u60 Z2661 60),Z3975⟩,⟨(R u7 Z710 7),Z1866,(R (R Z2884 u64 64) u184 184),Z4093⟩,⟨Z891,(R Z2193 u171 171),(R (R Z3232 u64 64) u191 191),Z891⟩,⟨(R u95 (R u71 Z1169 71) 95),Z2444,Z3816,(R u95 (R u71 Z1169 71) 95)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470677 ok2470677)
