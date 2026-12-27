import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2481023 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 99517413499043) (lf 52232641372183) (lf 12885426183)) (node (lf 647199) (lf 96768634421388) (lf 123710025212113) (lf 98967589650476)) (node (lf 47832447049751) (lf 4161200150) (lf 201218077605934) (lf 123158724870216)) (node (lf 10805829783) (lf 40136939708425) (lf 3326223) (lf 10805829783))) (node (node (lf 10000343173) (lf 30239321546787) (lf 5973401673) (lf 15436144742)) (node (lf 5436088337) (lf 1450033) (lf 6778560549) (lf 109963242962996)) (node (lf 13745439023113) (lf 100067639099544) (lf 140753059315888) (lf 126458199326806)) (node (lf 53328528744465) (lf 1794253) (lf 3211583) (lf 53328528744465))) (node (node (lf 1630343) (lf 57727112241189) (lf 123159866687688) (lf 125354526933016)) (node (lf 1220629) (lf 106114751766697) (lf 8781695141208057757862) (lf 125356540198966)) (node (lf 102814874558611) (lf 4362584096) (lf 16577781975) (lf 102814874558611)) (node (lf 123708011454621) (lf 14832738445) (lf 3293515) (lf 123708011454621))) (node (node (lf 9887797112474236461060) (lf 129205167055019) (lf 53332690001951) (lf 126454307012636)) (node (lf 3556941829) (lf 12282388643) (lf 128108608659625) (lf 13893107776)) (node (lf 88521223348365) (lf 125907840344261) (lf 3227907) (lf 88521223348365)) (node (lf 29139809902627) (lf 14027432081) (lf 3187075) (lf 29139809902627)))) (node (node (node (lf 1597573) (lf 95119098552453) (lf 9076798002144061571270) (lf 13422362631)) (node (lf 1302673) (lf 4228259887) (lf 123710025113761) (lf 13087637548)) (node (lf 100615582834835) (lf 12953510069) (lf 16040911023) (lf 14362001487)) (node (lf 999887088878043286) (lf 3837319124235667931144) (lf 3277079) (lf 999887088878043286))) (node (node (lf 13221601413) (lf 56628540153895) (lf 6510288921) (lf 92369177608216)) (node (lf 11879456905) (lf 35737416605737) (lf 1044961022799544484) (lf 123157382692916)) (node (lf 396330512580509704) (lf 12550815914) (lf 2007219) (lf 17047486560)) (node (lf 87046200935750735069642768) (lf 1925315) (lf 3326271) (lf 87046200935750735069642768))) (node (node (lf 40134926082057) (lf 468400752277372964) (lf 14967087323) (lf 94568469331996)) (node (lf 29139004465171) (lf 12953460909) (lf 1908841) (lf 1597626)) (node (lf 120409073901723) (lf 140750441808032) (lf 140754603131118) (lf 120409073901723)) (node (lf 123708011454609) (lf 647239) (lf 3293521) (lf 123708011454609))) (node (node (lf 95118293082253) (lf 1417261) (lf 140202833862871) (lf 100066832859176)) (node (lf 99516339626131) (lf 1482805) (lf 15638241481) (lf 126456722931776)) (node (lf 720662262378037388) (lf 918844288368394372) (lf 3326211) (lf 720662262378037388)) (node (lf 29140078370853) (lf 15101206673) (lf 10469212167) (lf 29140078370853)))) (node (node (node (lf 1597587) (lf 99517413499013) (lf 9076798002144061472918) (lf 1695879)) (node (lf 1433759) (lf 7449468967) (lf 9445746397715736690848) (lf 123156845821996)) (node (lf 118209782145171) (lf 12953510041) (lf 16040927409) (lf 15301640271)) (node (lf 53328528793625) (lf 7969930299079227113608) (lf 3244321) (lf 53328528793625))) (node (node (lf 1105927) (lf 127005875314855) (lf 6510288969) (lf 12483493912)) (node (lf 1204243) (lf 11215841098488869093392) (lf 1892455) (lf 12483739702)) (node (lf 10805780629) (lf 102816283967642) (lf 1859795) (lf 10805780629)) (node (lf 106113677910169) (lf 5436448837) (lf 3342661) (lf 106113677910169))) (node (node (lf 110510650499205) (lf 11342766217) (lf 999920078253867162) (lf 105563585773596)) (node (lf 29139004497941) (lf 11879653521) (lf 7047274569) (lf 14362820694)) (node (lf 1286173) (lf 1859779) (lf 17249067233) (lf 1286173)) (node (lf 23092294615075) (lf 1695943) (lf 3318163) (lf 23092294615075))) (node (node (lf 918820095555379332) (lf 97318390292645) (lf 140202699579551) (lf 109962437656616)) (node (lf 99516339626117) (lf 3557064724) (lf 1049465172316979368) (lf 14362894422)) (node (lf 990879889489035404) (lf 12027664488512367419398) (lf 3326217) (lf 990879889489035404)) (node (lf 55528894308389) (lf 14698569875) (lf 11543085063) (lf 55528894308389)))) (node (node (node (lf 2483101701) (lf 6641602578041397330052) (lf 729175) (lf 15033491552)) (node (lf 2214731785) (lf 16040468655) (lf 15369789603) (lf 100067638165556)) (node (lf 7896026202252887867526) (lf 12148088985) (lf 140753462165680) (lf 2080847)) (node (lf 53328528777241) (lf 647245) (lf 3326251) (lf 53328528777241))) (node (node (lf 581639) (lf 6715398561535624495238) (lf 123709622509769) (lf 10201194520)) (node (lf 12013707411) (lf 11879702701) (lf 495453140528185382) (lf 12214460470)) (node (lf 7969714099905612644488) (lf 1432179319744348190) (lf 16443547829) (lf 7969714099905612644488)) (node (lf 106113677893785) (lf 14832771277) (lf 3162443) (lf 106113677893785))) (node (node (lf 110511187435657) (lf 102816082665643) (lf 123160135155868) (lf 13892812828)) (node (lf 3556974613) (lf 12550840499) (lf 7047258153) (lf 2080954)) (node (lf 88521223397517) (lf 4899512325) (lf 141304291655872) (lf 88521223397517)) (node (lf 15235113123) (lf 53331750363153) (lf 3244399) (lf 15235113123))) (node (node (lf 385041) (lf 792728653582860428) (lf 53332622901328) (lf 123156577386536)) (node (lf 17044108140563) (lf 1098977826827436180) (lf 827437) (lf 2080963)) (node (lf 4228112411) (lf 7896134315035445444742) (lf 3211535) (lf 4228112411)) (node (lf 55528894275589) (lf 5906137108) (lf 12214255623) (lf 55528894275589))))) (node (node (node (node (lf 1106053) (lf 125905692565667) (lf 51682952798278) (lf 12886007872)) (node (lf 647215) (lf 1433647) (lf 141302345490653) (lf 100067101294636)) (node (lf 84022336846697872777953286) (lf 3691298838) (lf 16040943847) (lf 125357748158536)) (node (lf 14966595743) (lf 44535120437257) (lf 3227925) (lf 14966595743))) (node (node (lf 11074084997) (lf 56627600613411) (lf 48934106505241) (lf 2080775)) (node (lf 5436219409) (lf 26941189365801) (lf 57181383196708) (lf 12080242740)) (node (lf 18143619768329) (lf 105565331456152) (lf 2023669) (lf 17047404630)) (node (lf 53330676293657) (lf 1925325) (lf 3244351) (lf 53330676293657))) (node (node (lf 1122313) (lf 26940786663433) (lf 123159866687640) (lf 126454038577176)) (node (lf 15944596496403) (lf 97318390276241) (lf 9076843046387410583718) (lf 126456051843126)) (node (lf 120407060603027) (lf 4362469408) (lf 16577781943) (lf 120407060603027)) (node (lf 106113677861009) (lf 990906280989720716) (lf 3342667) (lf 106113677861009))) (node (node (lf 9887797121270329483268) (lf 129205167022243) (lf 1576312652513787934) (lf 17046929436)) (node (lf 83417800140907063963435012) (lf 12282388627) (lf 15638257865) (lf 117660629778496)) (node (lf 121506840682645) (lf 112713432342661) (lf 3252619) (lf 121506840682645)) (node (lf 55528088969251) (lf 15101206729) (lf 3219847) (lf 55528088969251)))) (node (node (node (lf 1204359) (lf 125905692598437) (lf 8191327264458147414166) (lf 13422878792)) (node (lf 1433745) (lf 7449485359) (lf 9445746397716005191888) (lf 109962706092076)) (node (lf 118207768879251) (lf 12282405033) (lf 17114718383) (lf 14362992726)) (node (lf 1318945) (lf 3837319128084159971336) (lf 3326231) (lf 1318945))) (node (node (lf 11074183301) (lf 88859811120685952419553286) (lf 729161) (lf 94568200896536)) (node (lf 11879587985) (lf 26941055115281) (lf 9003056068993060733092) (lf 125356405981236)) (node (lf 396334361072549896) (lf 12550815898) (lf 2023651) (lf 126459138850916)) (node (lf 88521357631641) (lf 1925339) (lf 3350935) (lf 88521357631641))) (node (node (lf 79791760533807327459983364) (lf 468396903785332744) (lf 14832853203) (lf 98966515908636)) (node (lf 1946329107) (lf 11879686289) (lf 7047274597) (lf 13423296584)) (node (lf 120409073868947) (lf 1614019) (lf 140754603131102) (lf 120409073868947)) (node (lf 8265006124671624773776) (lf 778319) (lf 3342673) (lf 8265006124671624773776))) (node (node (lf 112710479126669) (lf 3288703019) (lf 123710025162911) (lf 12483625000)) (node (lf 86321931657349) (lf 434212) (lf 15638241449) (lf 17047224384)) (node (lf 990879889489084564) (lf 1026932878448541828) (lf 3350935) (lf 990879889489084564)) (node (lf 24741763391493) (lf 8265082710607389065360) (lf 10470088732) (lf 24741763391493)))) (node (node (node (lf 1597603) (lf 125906229502117) (lf 9076798001593970114710) (lf 14362001415)) (node (lf 927837191354318982) (lf 7449600047) (lf 9445746396616225063072) (lf 125355869110316)) (node (lf 118209782210711) (lf 12282306713) (lf 17248886961) (lf 15302516836)) (node (lf 53330676293663) (lf 8560226109437932765320) (lf 3178789) (lf 53330676293663))) (node (node (lf 73735) (lf 100617059360931) (lf 53332287234073) (lf 105563317338136)) (node (lf 1543675923) (lf 11215908654132681342992) (lf 60480119693382) (lf 105565330604086)) (node (lf 10268876937) (lf 35738356211759) (lf 1859763) (lf 10268876937)) (node (lf 123705863954585) (lf 663629) (lf 3211591) (lf 123705863954585))) (node (node (lf 92919001325701) (lf 8560081976655523119240) (lf 123709890977949) (lf 13087506460)) (node (lf 1946361877) (lf 12953460881) (lf 7047274537) (lf 15033909344)) (node (lf 17594132414476) (lf 1613893) (lf 17249067201) (lf 17594132414476)) (node (lf 11208532131) (lf 1827023) (lf 3342687) (lf 11208532131))) (node (node (lf 918828891648401540) (lf 97318390292621) (lf 8265145767599913156766) (lf 11274936360)) (node (lf 702645114753925252) (lf 12148170901) (lf 16040943787) (lf 15033983072)) (node (lf 2214846487) (lf 12027736546106405347334) (lf 3178765) (lf 2214846487)) (node (lf 55528088969221) (lf 981902380672499858) (lf 11543830572) (lf 55528088969221)))) (node (node (node (lf 4630585349) (lf 8412526037914533249156) (lf 5973401625) (lf 15301640199)) (node (lf 3288473609) (lf 11745452199) (lf 15772475619) (lf 12483723316)) (node (lf 7896026205551489900678) (lf 12953395353) (lf 130857454665904) (lf 2080975)) (node (lf 35736342732817) (lf 22146564172) (lf 3178801) (lf 35736342732817))) (node (node (lf 1122439) (lf 8486285992611741450374) (lf 123709622509721) (lf 13892780056)) (node (lf 10403111059) (lf 106114751783081) (lf 60480052314150) (lf 13893025846)) (node (lf 155033153011739) (lf 1581121) (lf 17114783975) (lf 155033153011739)) (node (lf 123705863938201) (lf 14027432077) (lf 3195211) (lf 123705863938201))) (node (node (lf 110512261177481) (lf 102815948431523) (lf 121510666272924) (lf 117658213859356)) (node (lf 29139004465157) (lf 12148170915) (lf 7047028777) (lf 13087801408)) (node (lf 121506840682651) (lf 6778626117) (lf 3162371) (lf 121506840682651)) (node (lf 8338730055520019054755) (lf 12396576851988690042896) (lf 3285391) (lf 8338730055520019054755))) (node (node (lf 647185) (lf 96768634470564) (lf 53332622901280) (lf 125355600674856)) (node (lf 30238247673875) (lf 1499191) (lf 630829) (lf 13422420040)) (node (lf 4228112407) (lf 8486430125394151096454) (lf 3244303) (lf 4228112407)) (node (lf 88255274378863047984037892) (lf 557076) (lf 12214919222) (lf 88255274378863047984037892))))) (node (node (node (node (lf 1204357) (lf 125906229436579) (lf 51682952798230) (lf 1597447)) (node (lf 9961593105864873607174) (lf 3288719403) (lf 123710025212065) (lf 12483657772)) (node (lf 84023517438318590189256710) (lf 34088551759894) (lf 17114718443) (lf 126457259802696)) (node (lf 10671579287) (lf 57729259970569) (lf 3277077) (lf 10671579287))) (node (node (lf 13221568645) (lf 30239724216359) (lf 6510288969) (lf 2080903)) (node (lf 11879456909) (lf 35737416622125) (lf 1099005867797004484) (lf 13893009460)) (node (lf 18143619751945) (lf 105565197238424) (lf 2007267) (lf 125359358771296)) (node (lf 53330676293649) (lf 1794255) (lf 3277119) (lf 53330676293649))) (node (node (lf 22541666164741) (lf 26940786647049) (lf 119311374549144) (lf 17046896664)) (node (lf 29138736029715) (lf 11879686313) (lf 9076870068535266164902) (lf 17047142454)) (node (lf 120409073885339) (lf 12953460897) (lf 16577650871) (lf 120409073885339)) (node (lf 123705863905425) (lf 1695823) (lf 3178833) (lf 123705863905425))) (node (node (lf 86321394720901) (lf 1053937981860438178) (lf 1576312102153994270) (lf 94569274638376)) (node (lf 86321931657363) (lf 12550824099) (lf 15638257833) (lf 123158187999296)) (node (lf 121506840682637) (lf 125907571875973) (lf 3260675) (lf 121506840682637)) (node (lf 29140078338083) (lf 123709085524113) (lf 10200743943) (lf 29140078338083)))) (node (node (node (lf 1335431) (lf 125906229469349) (lf 9076798002144061571222) (lf 1695751)) (node (lf 1302663) (lf 4228243499) (lf 9445746397716005191840) (lf 13892943916)) (node (lf 118208171548823) (lf 12282405017) (lf 140203773485287) (lf 15033172047)) (node (lf 35736342749213) (lf 114912455614661) (lf 3326235) (lf 35736342749213))) (node (node (lf 13221798021) (lf 96218610196643) (lf 5973286937) (lf 98966247473176)) (node (lf 14027202705) (lf 35737416605713) (lf 1099004218327990436) (lf 126455917625396)) (node (lf 396334361072533512) (lf 12550750362) (lf 2023635) (lf 17047519332)) (node (lf 106113677910173) (lf 1053962173398220994) (lf 3178821) (lf 106113677910173))) (node (node (lf 79791760605864921497911300) (lf 468400752277372936) (lf 14832853147) (lf 100066027552796)) (node (lf 3556941843) (lf 106114751733905) (lf 57731273498697) (lf 1523791)) (node (lf 981871590655615122) (lf 1630403) (lf 140754603065566) (lf 981871590655615122)) (node (lf 1335331) (lf 909391) (lf 3211615) (lf 1335331))) (node (node (lf 95118293049477) (lf 3288703013) (lf 140202833862815) (lf 105564391079976)) (node (lf 99516339658901) (lf 434196) (lf 128108474212521) (lf 13423370312)) (node (lf 990879889489084556) (lf 1630279) (lf 3211529) (lf 990879889489084556)) (node (lf 55528357437477) (lf 14698602707) (lf 11274616839) (lf 55528357437477)))) (node (node (node (lf 873787397950718084) (lf 125905692565637) (lf 1777753) (lf 14362402902)) (node (lf 1187857) (lf 11879702699) (lf 15504023779) (lf 126455380754476)) (node (lf 6715326495144419672198) (lf 12953493673) (lf 15638077617) (lf 15435874383)) (node (lf 18143888220177) (lf 8560262138234951729288) (lf 3309863) (lf 18143888220177))) (node (node (lf 188423) (lf 127005875298467) (lf 6510288921) (lf 13087473688)) (node (lf 14295127719955) (lf 97318524526761) (lf 60480119693350) (lf 13087719478)) (node (lf 14563877013) (lf 35738356211743) (lf 1728691) (lf 14563877013)) (node (lf 123708011454623) (lf 630853) (lf 3227975) (lf 123708011454623))) (node (node (lf 110511187370117) (lf 1400875) (lf 123709890863261) (lf 109961632350236)) (node (lf 29138736029701) (lf 7084346957107568115856) (lf 57731273269289) (lf 15302344804)) (node (lf 17594132365324) (lf 5167980613) (lf 141304358772929) (lf 17594132365324)) (node (lf 11476967587) (lf 1958095) (lf 3178861) (lf 11476967587))) (node (node (lf 139271) (lf 95119232770189) (lf 9371954918371161129118) (lf 13892911144)) (node (lf 810731505810817156) (lf 12148056213) (lf 130857656139946) (lf 15302418532)) (node (lf 4228128799) (lf 12027736550504854511622) (lf 3326221) (lf 4228128799)) (node (lf 29140078338053) (lf 720964) (lf 12080021511) (lf 29140078338053)))) (node (node (node (lf 2483200005) (lf 1368103) (lf 6510288983) (lf 15301927012)) (node (lf 5435957257) (lf 16040452267) (lf 15504007331) (lf 105565196386356)) (node (lf 1253401) (lf 105565331554472) (lf 140753461969072) (lf 123159664394326)) (node (lf 53330676293661) (lf 1695949) (lf 3211569) (lf 53330676293661))) (node (node (lf 1237127) (lf 8486322024707295297670) (lf 119311441666201) (lf 117657945423896)) (node (lf 14161240211) (lf 11879702697) (lf 9076870068535266394310) (lf 117659958689846)) (node (lf 87421711769747) (lf 35738356162593) (lf 17114783959) (lf 87421711769747)) (node (lf 106113677893777) (lf 14832738501) (lf 3244363) (lf 106113677893777))) (node (node (lf 110512261243017) (lf 129205167038635) (lf 123160135041180) (lf 123155772080156)) (node (lf 1946329093) (lf 12148170899) (lf 15638257893) (lf 109964048269376)) (node (lf 121506572230805) (lf 6778560517) (lf 3187075) (lf 121506572230805)) (node (lf 1351717) (lf 14027432137) (lf 3309935) (lf 1351717))) (node (node (lf 253959) (lf 96768634470540) (lf 436900846807679008) (lf 126455112319016)) (node (lf 30238650343447) (lf 34638307581975) (lf 200117827764268) (lf 13893173320)) (node (lf 6375858207) (lf 8486466157489704943750) (lf 3260687) (lf 6375858207)) (node (lf 95119098552483) (lf 5906137108) (lf 1523719) (lf 95119098552483))))) (node (node (node (node (lf 1335429) (lf 99517413531813) (lf 48384350666774) (lf 1597575)) (node (lf 1187975) (lf 3288719399) (lf 141302345490649) (lf 105564659515436)) (node (lf 87421443301523) (lf 1107986125593821334) (lf 17114718439) (lf 17047289928)) (node (lf 14966579355) (lf 3837319128084159971396) (lf 3211543) (lf 14966579355))) (node (node (lf 10000375941) (lf 56628003282983) (lf 794713) (lf 85772107743256)) (node (lf 14026940557) (lf 35737416622121) (lf 1099005867797004452) (lf 117659824472116)) (node (lf 396334361072549908) (lf 102816351084699) (lf 2007251) (lf 126458870415456)) (node (lf 87045020344130017658339344) (lf 1794243) (lf 3309887) (lf 87045020344130017658339344))) (node (node (lf 22541666230281) (lf 216195324652584968) (lf 123159866572952) (lf 92369446043676)) (node (lf 1677893651) (lf 106114751766673) (lf 9076870067985174806694) (lf 12886425664)) (node (lf 102815008776339) (lf 17248559265) (lf 1153061708850118878) (lf 102815008776339)) (node (lf 123708011454617) (lf 663631) (lf 3211601) (lf 123708011454617))) (node (node (lf 95117487743109) (lf 1053944579064422562) (lf 140202833862875) (lf 98967321215016)) (node (lf 99516071190675) (lf 12550824083) (lf 128108608430249) (lf 125357211287616)) (node (lf 121506572181645) (lf 125907840311429) (lf 3285391) (lf 121506572181645)) (node (lf 55528894275619) (lf 14027399313) (lf 10201653272) (lf 55528894275619)))) (node (node (node (lf 1335443) (lf 125905424130181) (lf 9076770979996205891734) (lf 1105999)) (node (lf 1433735) (lf 4228243495) (lf 9445746397716005126304) (lf 117659287601196)) (node (lf 118209782161559) (lf 12953510057) (lf 140203773452463) (lf 15034081376)) (node (lf 35736342749209) (lf 8560262142083443769540) (lf 3178785) (lf 35736342749209))) (node (node (lf 7231862348606289805445) (lf 127004935774371) (lf 729113) (lf 100065759117336)) (node (lf 7674638256168252833928) (lf 35737416572945) (lf 1099005867796758692) (lf 17047126068)) (node (lf 10268893321) (lf 102816283967642) (lf 2023603) (lf 17047535718)) (node (lf 123705863954589) (lf 1679437) (lf 3227973) (lf 123705863954589))) (node (node (lf 84122371432581) (lf 468400752277356552) (lf 14967070875) (lf 12483526684)) (node (lf 15944596496389) (lf 12953460905) (lf 57731273498665) (lf 1695930)) (node (lf 981886983952621714) (lf 1728707) (lf 140204243271902) (lf 981886983952621714)) (node (lf 2617548835) (lf 1712335) (lf 3277151) (lf 2617548835))) (node (node (lf 112711552966797) (lf 216197523944275980) (lf 140202699612375) (lf 13087604776)) (node (lf 99516071190661) (lf 3557064724) (lf 15638012073) (lf 1597519)) (node (lf 990878240020267148) (lf 56630687899719) (lf 3227913) (lf 990878240020267148)) (node (lf 29139809902597) (lf 14430134419) (lf 11275395112) (lf 29139809902597)))) (node (node (node (lf 1409359877) (lf 125906229436549) (lf 5973401673) (lf 15033171975)) (node (lf 2214731789) (lf 11879702695) (lf 15772459235) (lf 17047060524)) (node (lf 7895918115861830975622) (lf 12953493657) (lf 140753462165712) (lf 15436734566)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 3309867) (lf 35736342732825))) (node (node (lf 319495) (lf 127005875364007) (lf 5973286937) (lf 109961363914776)) (node (lf 10403094675) (lf 106114751783085) (lf 57181517430822) (lf 109963377180726)) (node (lf 14563877001) (lf 1432179870104141854) (lf 1108019663920054450) (lf 14563877001)) (node (lf 88521223381137) (lf 14027432133) (lf 3342663) (lf 88521223381137))) (node (node (lf 110512261111941) (lf 163830319906859) (lf 123160135155916) (lf 10469629980)) (node (lf 1677893637) (lf 12282405043) (lf 7047258185) (lf 15436562534)) (node (lf 88521223397525) (lf 6778593349) (lf 17248821441) (lf 88521223397525)) (node (lf 11476983971) (lf 1712209) (lf 3211631) (lf 11476983971))) (node (node (lf 253969) (lf 97318390243469) (lf 1843297) (lf 117659019165736)) (node (lf 1237015) (lf 16443154581) (lf 827469) (lf 15436636262)) (node (lf 6375612447) (lf 127008023060679) (lf 3162383) (lf 6375612447)) (node (lf 55528894341157) (lf 720916) (lf 12080701492) (lf 55528894341157)))) (node (node (node (lf 4630683653) (lf 25841275035683) (lf 53332287348761) (lf 15435874311)) (node (lf 3288604689) (lf 16040452263) (lf 1876069) (lf 13087703092)) (node (lf 18143619768341) (lf 105565331554456) (lf 1153052362061512880) (lf 125358687682646)) (node (lf 35736342700049) (lf 1679555) (lf 3309873) (lf 35736342700049))) (node (node (lf 1368199) (lf 1384489) (lf 123709622395033) (lf 123155503644696)) (node (lf 7748434236364146507923) (lf 12953460911) (lf 9076870068535266394278) (lf 123157516910646)) (node (lf 102815008792731) (lf 4362584112) (lf 17114783927) (lf 102815008792731)) (node (lf 123705863938193) (lf 13758931085) (lf 3260747) (lf 123705863938193))) (node (node (lf 1155085) (lf 102816082649251) (lf 1826911) (lf 125354795368476)) (node (lf 3557007381) (lf 12550856883) (lf 128108608659657) (lf 12885549120)) (node (lf 121506572230797) (lf 11953940561512800755716) (lf 3195139) (lf 121506572230797)) (node (lf 24741763391523) (lf 15101206733) (lf 3252619) (lf 24741763391523))) (node (node (lf 385031) (lf 95119165653132) (lf 53332220182560) (lf 17047027752)) (node (lf 47832447000599) (lf 4161200166) (lf 1957999) (lf 117661166649416)) (node (lf 10805829787) (lf 1646665) (lf 3293455) (lf 10805829787)) (node (lf 125905424130211) (lf 1761367) (lf 1523847) (lf 125905424130211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc620e84350c79 0x1cce38e84210e01 0x1ccc20e84310dfd 0x1cd611484b48e67) (w 0x9941d4c3a90029 0x84c278473783aa 0x1cee1408739840e 0xac42bb85e10b35)) (q (w 0x15ac2b4473d810a 0xa8419f473f8002 0x15842ef85bc8e83 0x104a3a1c0010736) (w 0x158c2b0474587da 0x178c2bc45638002 0x1d1e00080850abe 0xd023a4c19d0681))) (q (q (w 0x7c4175474b8346 0x1d3e10984a68e9b 0xbfa3a8c35307f1 0x72404947538452) (w 0xb241a44755836a 0x1d660eb823c8eaf 0x2ba0fbc1f705d5 0x7a4175475b80d2)) (q (w 0x1d7e0ee82ea8ebb 0x15ae042856b0b01 0x1a414045818b6e 0x1d8e09f832a8ec3) (w 0x1c123b2c41907ed 0x714049470589a6 0x115422983ac8ecf 0xa0405385208ed3)))) (q (q (q (w 0x65c1a1476b8596 0x1dbe0ce847a8edb 0x15e43b8c5e30b75 0x5323b9c0850736) (w 0xc643364775830e 0x13a43554777862e 0x1b242ff80148ef3 0x82c27682528ef7)) (q (w 0xb1416786868efb 0xe541db836a8eff 0xaec04943b7872e 0xd2c1a683948f03) (w 0x1e1629f85488f07 0x523c3c4950949 0xcaa3c4c2e705ca 0x6ec09c478b82fe))) (q (q (w 0x1e3e12d832e8f1b 0x152a3c8c13f0125 0xcb23c9c4690a7a 0x4fc0c4479584ca) (w 0x16ee2dd839a8f2f 0x24a3ccc499094d 0x9643c8479b84b2 0x1e7e12c83288f3b)) (q (w 0x1d8e3cf87630125 0x1b923c6c43f0f19 0x147a3d0c1b90376 0x11d23d1c50b057a) (w 0xe6a3d2c187089e 0x24a2aec55d0b72 0x24a055c0ab0532 0x24a14cc2d3057e))))) (q (q (q (q (w 0x80c00a47a7857a 0x176c2d247a9842a 0x21419c857d8afa 0x1eb616f832a8f57) (w 0x92a3d7c0d905e1 0x9223d8c22909aa 0xc0a3d9c4cf0452 0x130a3dac035006e)) (q (w 0x12542a0837709be 0x1d9e0d987668f6f 0x1ee602484370251 0x16fa3ddc06f0501) (w 0x93a2b3c39b0ace 0x13bc29045bf83d6 0x1efe06c83f88f7b 0x5c23e0c06f02e1))) (q (q (w 0x12409647c38182 0x1f123e3c42d0f8b 0x16f41cd47c58332 0x1f2e06987c48f93) (w 0x93a3e6c4dd094d 0x84c17c47cf8552 0x1f4e0ce83428fa3 0xd0a3eac187029d)) (q (w 0x15e404247d78552 0x10ce21987c48af3 0x24a3e2c4ff0a39 0x12da3ecc2c7056e) (w 0x3fc18047db86de 0x3f407d87468fbb 0x1f8602e83948fbf 0x1f8e07580e50029)))) (q (q (q (w 0x4b23f2c0d90259 0xb6417c47e78182 0x1fae2e1839a8fd3 0x11d23f6c0df05d9) (w 0x1fbe207841107da 0x1fc629d85070979 0x4a22b7c5df0add 0x177c2d747f381f6)) (q (w 0x17842ad80008b5f 0x1a40db81708ab7 0x3040a0816a8feb 0x7f410482ef002a) (w 0x96c0ed47f783ba 0x7f412d82788ff3 0x1fee279826483fb 0x24a3fec0d905d9))) (q (q (w 0x12543f847ff8bfe 0x11741d084589003 0x117627484a488b3 0x147427483b907d5) (w 0x200e049850b0a32 0x18fc18d875d0cf1 0x115a402c7fd0dca 0xe9c22b48078756)) (q (w 0x14942544809873e 0x7dc37344af895e 0x13e418d867a9017 0x7dc320480d8eba) (w 0x202e3fe880b101a 0x179c31d82cf1005 0x6f40d681b90c52 0xd22401c55308b2)))))) (q (q (q (q (q (w 0x154c314880d859e 0xf541e7851e901f 0x170c27d839a9023 0x42b485ab0b87) (w 0xbac07080cd03ca 0x17b4339856985da 0xc6c40ac75d1027 0x200e3ae8803101e)) (q (w 0x203e0ee8353095d 0x19b427582eb07ea 0x109c3ae880b1006 0x151a401c7fd100a) (w 0x145c25384810a46 0x77437384eb092e 0x14142a882eb03ee 0x1b6c22a8453075a))) (q (q (w 0x1942402c8030dc2 0x2016402880b8fda 0x189c06f842b07ed 0x153428283ad08a6) (w 0x120418d86350c6e 0x15441e783e307be 0x142c3aa8348902f 0x15442a682cf0aa2)) (q (w 0x24c285851c9033 0xb3c2a8881908da 0x20640e483489033 0x18ec2f382cf0aa2) (w 0x1ff4402831b102e 0xdbc20348059006 0x1e061668780902f 0x20661ea83d30a99)))) (q (q (q (w 0x206e402875d0cd9 0x20762f784db0c15 0x207e14c846d0a99 0x19f2382c7050ce1) (w 0x1c1638284db09a2 0x208633787690c8d 0xf5428287ed0eba 0x11b414c851c9047)) (q (w 0x12062a685550902 0x15543ae86750bde 0x200c40d88051046 0xef41dc838e9007) (w 0x112c2248408900b 0x6e40e384589037 0x1d7418d867e9047 0x1ff440186eb0c8a))) (q (q (w 0x82c24a84a89007 0x2096085840c8953 0x12bc413c35307e9 0x128417548298416) (w 0x1b9a415c42707ea 0x1b94213882b1052 0xca2414c8030d0e 0x114c1d6882d84ba)) (q (w 0x1b8436d80df0ca2 0x57c3c4832e905f 0x82413f415f80da 0x20bc12e878900da) (w 0x194422a8453075a 0x1b6c41482ed01be 0x200c34386030dc2 0xc72414c4ef0d8e))))) (q (q (q (q (w 0xfd2414c82905d2 0xadc1a4482f8832 0x142c2a648318126 0x121624287551067) (w 0xc8241ac5050a39 0x13bc0e08491087e 0xb241e988110cb2 0x54422d465987c6)) (q (w 0xe741d286591023 0x20de0c583488cb3 0x1da4282881f0a39 0xf8c34685f30d12) (w 0x138c283851e903f 0x17ac3c685e69073 0x193a3c6c03d0076 0xd22364c6c90ed2))) (q (q (w 0x37c06c878d090a 0xbb42ab82c90182 0x19662ab82e90cb2 0x207c41dc7ed0c91) (w 0x196634b85570cb2 0x1ef21b5c34b06d5 0x207e2ab82c907c6 0x2bc1e0806908b5)) (q (w 0x155c4118348907b 0xba4190483f8592 0x196632c881f107e 0x1d6a40fc06902d1) (w 0xe9422b475b87ce 0x11341954841873a 0x5a428487909087 0x1e223c8c3c10a36)))) (q (q (q (w 0x1134421816900da 0x1e441be8392908b 0x115c1dc83bd0eb6 0x21044048459108a) (w 0x1e7413e47918db2 0x115c1e081690f3b 0x21044048459108a 0x1b4c41586d4908f)) (q (w 0x1d6c3c884e9108e 0x154c09a862508b2 0x208c164843d0692 0x106438e47918cb2) (w 0x3041fb4849884e 0xbbc0ee82809097 0x1e3a426c0c102ce 0x57407580150f12))) (q (q (w 0x202422c884701ca 0x1e3e2a986d882bb 0x21460ae884f8692 0x208c16484590eb6) (w 0xf4426813890a7 0x1164164879110a6 0x1a5a3c8c6591046 0x1e52426c3490aa6)) (q (w 0x1cc22b80070756 0x30409f81690782 0xfdc1698299057e 0x1a442138685109a) (w 0x210422c87910be6 0x21423c8c8230cb2 0xec02c88230592 0xca23cac6590f22))))))) (q (q (q (q (q (q (w 0x504049801504be 0x21040998169027e 0x115c1e080591046 0x202401d87891086) (w 0x1e5422c868500aa 0x18fa3c8c6590f22 0x1d6a3cac427085e 0xcb2426c2c9037a)) (q (w 0x6b4049885184b2 0x1164420884702b6 0x215606c83f690a7 0x212c42988578c62) (w 0x77417748598f2a 0x179c129885b81b2 0xb242778859007e 0xba41908459109a))) (q (q (w 0x18aa426c6590f22 0x217e3ca885d90aa 0x2162430c05b0641 0x213401d88610592) (w 0xba432c879110be 0xcdc2be80848cb3 0x9cc3f181688afb 0x1e4609f832d04b6)) (q (w 0x116a3f1c0430271 0x10421cec39d074a 0x10421d2c54106ee 0x20ba205c40b0a5a) (w 0x1fb4313441186a6 0x1964414484d885e 0x1e6c13e46599006 0x5960b281b70356)))) (q (q (q (w 0x1ea23cdc20b095d 0x20a60b482810282 0x180c404884700d2 0x20ac373816508b2) (w 0x1b1c30188411096 0x59622c86e50856 0xae404981ab0f21 0x210440481650596)) (q (w 0x59622c86c70c06 0x20ae2bb85e10b1d 0x10ac0b288550c65 0x9f20b2c6590dba) (w 0x20f4027801504b6 0x115c0b483b90282 0x20240ae884500d2 0x57622c884b1046))) (q (q (w 0x1124421852f0825 0x8840e8444b8896 0x7740008255108f 0xf043dd856104fa) (w 0x112c2de84570bbe 0x38406683550736 0x4e422083f707ea 0xec020860b0bde)) (q (w 0xc6c0ae803d0c1e 0x208c22c884b0f6a 0x10ac21387008897 0x57422585fa8ac3) (w 0x5760b286590ac2 0x7f43dd82090029 0x5a419084570282 0x214c0de8069108a))))) (q (q (q (q (w 0x1164425880905d2 0x7f442a85e683fb 0x19642b0816502ba 0x185422f840a82bb) (w 0x594164815c83fb 0x574411884e82bb 0x20ac042444b82ca 0x158422588568b7b)) (q (w 0x594164815d0cb2 0x154c283851882bb 0x6f40b1885282cb 0x112e401869682c7) (w 0x208c415c5530691 0x1522422c8030d0e 0xcac29782e50ff6 0x154c14c813f065a))) (q (q (w 0x112c422884f857e 0x1a1c34285f31082 0x2172225c4591006 0x200c0ae844b0ac2) (w 0xd5c1fa415d8cb2 0x5043d486e70897 0x77417780c102d2 0x9fc21586030db6)) (q (w 0x6ec363825d02be 0x1b743f686510ed2 0x196436d86e10c06 0x155c1a4415f82ba) (w 0x5723d4c2c90cb3 0x18ca0afc15f107e 0x21160af883f8ffa 0x189a42cc1c10f51)))) (q (q (q (w 0x216442687ed10aa 0x57e0af815d108a 0xd22422c7ed0cc5 0x1414240484d909e) (w 0x17cc34385570d2e 0x57c34686890ed2 0x57c41d815d1006 0x8c41e415d9006)) (q (w 0xa0400a83b902bf 0x96c0ad814108ae 0xcac42182cb00d2 0x202416f87630652) (w 0x180c0ae86c71082 0x57e0af82808903 0x86a41dc25b0029 0x2024429882902be))) (q (q (w 0x9f43dd81d50772 0x57e0b184570782 0x57c0b1c0c105dd 0xba43dd81dd061e) (w 0xb2416f884308ae 0x1eec42d85e682bf 0x115c0af82c90622 0x19120afc2df1086)) (q (w 0xc442a9821b8ffa 0x142c2a448098692 0x14fc41ec5531053 0x6f40d6821b0126) (w 0x120442088091046 0x57c2ff82c902ba 0x15220afc48102ba 0xb7c416421b8a0a)))))) (q (q (q (q (q (w 0x1b6c3b486c70903 0x1da60ae815f0dc2 0x102a3ffc6cf0ffd 0x21643b44823821e) (w 0x1da6405815f82be 0xfc312853f060d 0x15544224841807a 0x96442087550692)) (q (w 0x210c22d83c104fa 0xe761ce845905be 0xe761ce87ed0c9d 0xe7222cc3c104f9) (w 0x10bc31e439d8592 0xe743b4445b8832 0x18aa0afc15d02be 0x1a1c1cec3110ffa))) (q (q (w 0x576401815d02be 0x2fa0afc0590eb5 0x4fc072810707e2 0x1e240498015075a) (w 0x1b412c825b04ba 0x1a4140827b0f76 0x1b6c3af83f18502 0xca23adc6030dc2)) (q (w 0x3ac41d47698f12 0x1a43fa827d01ca 0x1e763ce816c9007 0x1e7403682750ed1) (w 0xca21f8c3f11006 0x1d6c363476984b6 0xb2c15c80928eb7 0x1d6c36d87910f3b)))) (q (q (q (w 0x1e723c8c6e10c06 0x180c3ad87910356 0x1e46363875b8dc2 0x1e24401c1410655) (w 0xa0412d806d002a 0x10e4245478984f6 0x20fa41dc46907c6 0x13f23c8c80b0f22)) (q (w 0xe6c2dc85e10baa 0x16e624c81da89fb 0xe1a2eac2df0ec5 0x1be41f8476386ae) (w 0x13fc25a43f182ba 0xd242a983f09017 0xd242a986d90f22 0x8a412543f18f22))) (q (q (w 0x210e2a9871a907f 0xfc41e783d50a3a 0x1fdc3c443f18f22 0x1e2442a86348f13) (w 0x215c17483210f2a 0xfc61f8815d0f2a 0xfc61f886590f21 0x17322afc55f0001)) (q (w 0x12b232cc39b0ee2 0x1e423b8c52b0a46 0x153a1f8c3f11012 0x10bc1fb47898a7e) (w 0xfc441588448fef 0xddc3f043f18f22 0x1f8607f84048f23 0x20262a083770979))))) (q (q (q (q (w 0x1fea3d2c3d30f49 0xf408c47fb853a 0xdee1a6837a8233 0xdf21bcc34d06f1) (w 0xf4c239437d869a 0xfce1a783f288e7 0x8f223ac3d308e9 0xfc11c423d807e)) (q (w 0x8ee01f823a8473 0x46a3acc29b0eb1 0xf408a411b807a 0x45e01e8116822b) (w 0xda21f5c3cf07d5 0xf5405543698696 0x1d3e29c874e8157 0xdc2082c0350209))) (q (q (w 0xe41b943718072 0xdd601c837486e7 0x132025c0330095 0xf2c231404d8066) (w 0x11961e5846488c7 0x14021edc3c707b5 0xdc1154501879a 0x40e01a81028457)) (q (w 0x1b22422c2df0f3d 0x138425446c98d9e 0x208633a88208953 0x1f92415c2c91055) (w 0x106c3f047e5885e 0xede3c183b68fc3 0x12123c1c4250f95 0xd43ef44858aae)))) (q (q (q (w 0x1f7e415884c8f97 0x212000c5650001 0x15dc04245658af6 0x2162bf80848aef) (w 0x15da1cdc5c10735 0x178c2af45778bc2 0x15ee2f185ba8abf 0x160a2bfc5df0b69)) (q (w 0x176c00045838bbe 0x16d62e885c88003 0xe6a042c5d10109 0x16ac2b8439b8ba2) (w 0x15d62d585748ae3 0x16322c5c5ab0b15 0x16ac2cc458d8b56 0x16a62d585a88b33))) (q (q (w 0x521a8c3510029 0xe7c00a434b8696 0xd3e1a78014873f 0x521a6c34d0029) (w 0x181400a43a7874e 0x16ee37780148b57 0x522e0c6ed0029 0x19bc00a45c98d12)) (q (w 0x176e37c80148ba3 0x522efc6f50029 0x1bdc00a45e18ca6 0x181637880148bc7) (w 0x52329c69f0029 0x1ad400a466f8db6 0x18d631a80148d13 0xeb200ac6f30029)))))))) (q (q (q (q (q (q (q (w 0x241d640118022 0x4e00983ac8013 0xdc21d6c6070759 0xf241b943718792) (w 0xdd61e4837486e7 0xde21bdc3d106f5 0xf441be437987a2 0x181e01f875886fb)) (q (w 0x16aa1a6c0410699 0x183c2dd45ab8062 0xeb630883ac8b77 0x17222e0c60b0b81) (w 0x17bc2e845c98be6 0x176e31285da8ba3 0x17822efc61d0bbd 0x18842f145e18bd6))) (q (q (w 0x17ae30a86048bc7 0x19ba302c5f70ca5 0x17ec34446118c06 0x18d62f386348ca7) (w 0x1f7a00ac6190029 0x44308466f8aa6 0x24370825b04ba 0x7ea344c6e104ba)) (q (w 0x158c2c987c909ee 0xa403841fb8ab6 0x52e0a583a68ab7 0x1306260852b0989) (w 0x1316049813f0659 0x13122c9c52f0655 0xca2262c2b7058e 0x52c195469f85be)))) (q (q (q (w 0x1641f380ae8297 0xb9c17283a68d6b 0x10d421886368db7 0x1bf4218870e8ddb) (w 0xb9c41680108ddf 0x143424d84f48de3 0x3dc12881388de7 0x1482128c21d0606)) (q (w 0x19e237ac3e90aa2 0x12f237bc72509b2 0x92a37cc53b0a1a 0xff23acc22103be) (w 0x8843e547df86b2 0x1f8422f854a9057 0x20ae112882a909b 0x213e00980110ef5))) (q (q (w 0x1022429c2a9067d 0x215e1bb84bd0a62 0x5c40b680e9029d 0x21660788170829f) (w 0x4c00880090c21 0x44004860490b7 0x3ec05a485d8026 0x213e004884e816b)) (q (w 0x217e11484cf096d 0x21862b2857f06e5 0xfda431c3570945 0x219e214886581a6) (w 0x4c00480110ca5 0x65c32e48698d76 0x1a9442e486b8346 0xf6c2ae85c490bb))))) (q (q (q (q (w 0xd4019812890db 0x216e370885a90df 0x11722b9c55d0ae5 0x442e8445d86c2) (w 0x21c633a80090026 0x11f2439c3b507f9 0x92243ac3c70796 0xd4429b48778942)) (q (w 0xec41fe4879869e 0xbe416b832290f7 0x21fe1ed847e90fb 0x220601a80330255) (w 0x220e34882130e49 0x221607480f10c69 0x221e023819f0259 0x1dea444c17b024d))) (q (q (w 0xd0a445c0e901e2 0xf8c247488d8346 0x11c0ca812c911f 0x224e1ef848e9123) (w 0x10bc06380f9024d 0x22560cc812681f3 0x225e1ad835710fd 0x226612781cf0499)) (q (w 0x53a44dc06d005d 0x11b4233809300d2 0xda424c84ac913b 0x22861b884b6913f) (w 0x228e17f882b0601 0x22960ef82210491 0x22942b180450b7d 0x12b406087508b7f)))) (q (q (q (w 0x21bc3b9475190fa 0x22963da85f890df 0x11e2453c1210495 0xe2a454c3c70796) (w 0x49444c48ab8092 0x3a407880149133 0x3f409548ad8cba 0x154439648af8322)) (q (w 0x67c1a148b18e4a 0x1dca45ac2af1167 0x188c3b948b78c2e 0x14e4109887c9173) (w 0xd740f984a29177 0x1dec0a1884e83e7 0x5c40b5806d00de 0x5c20a1c6cf1116))) (q (q (w 0x22f6445877b00da 0x225a07cc18f01f1 0x15ec36985c70346 0x13dc1fa86d90aa2) (w 0x171e21788b50d9a 0x13f436982a91119 0xfd436c83b50aa2 0x18c421786cd0b8e)) (q (w 0xb6c45e45c78d8e 0x34c17c864f05ba 0x93245fc2130182 0x1e3c2e348c185fa) (w 0x1e3e16483f08b8f 0x2272461c7fd0d35 0x231624788350572 0x152c2a4850b1139)))))) (q (q (q (q (q (w 0x1dca463c87d0a46 0xa2c12448c98bd2 0x8cc18348cb8522 0x11a4236889d022e) (w 0xb6c00786cf0bfe 0x8ce29f854b0a7e 0x80429c84990ea1 0x8cc10d81428ea3)) (q (w 0x1bcc39c42338a7e 0x9dc13a83e30a32 0x5c446388c50a0a 0x1b3c2ff888b0286) (w 0x3e409d80b48287 0x1cfc0f986d4816b 0x30405a81cd0ea2 0x1ac40a18201118e))) (q (q (w 0x1b3c2ff85c70466 0x1b1c318842f0bfa 0x22fa05ac58d0c9e 0xed436a83fd0a72) (w 0x1243ac40f989ee 0x1fac2d6873f06be 0x63c44b413b8aba 0xa0c05a87730da6)) (q (w 0x22f436a813d0ffe 0x1b1c45a88bb00d2 0x5c42ae85c50db2 0x304069864f02d6) (w 0x1fac063873f039a 0xfd400f86cd076a 0x17f4318842f07ee 0xaa444c8342816b)))) (q (q (q (w 0x1fac39f80b50d0a 0xfdc1da801f018e 0x10bc36685fd07ea 0x20c205ac6c70c62) (w 0x73403488bd027a 0x193c39f817102d6 0x30406980c70fd6 0xfd41fb80f9003e)) (q (w 0x1b342fe86cf0bfe 0x31c09d40f9885e 0x1ac41fa83f7003e 0x1a1427c84fb0612) (w 0x10bc36685fd01f2 0x230c31885c7016a 0x12543a740b58c62 0x1c041bb871c81f3))) (q (q (w 0xf8c21c8492827b 0x50e39487070e46 0x1532119c70d116d 0xe3428b427788be) (w 0x16361df8170871b 0x1b4441783530949 0x14e424a87f106ee 0x20ba2e2c6cb0db2)) (q (w 0xddc36882ef101e 0x36436c84950fe2 0x1b2c36b85c50d36 0x136c26986310daa) (w 0x2d605a84c909b2 0xbe22e2c41b07ed 0x3c432945c781d2 0x85c2e445ff8c9a))))) (q (q (q (q (w 0x1ce624c874e8de7 0x8e23a8c213095d 0xaac3e5480f853e 0x1d64181824d03d6) (w 0x12426a82290f62 0x20c6114824c8f63 0x86e2a8853f0435 0xf8616583e10a39)) (q (w 0x33e02280cf0259 0x12cc113858106e1 0xd4c1c84581896a 0xb4616887a69117) (w 0x200a3d3c1d704c9 0xb943b4480385ce 0x1e9e14d87a68ed3 0x41244bc29f0a91))) (q (q (w 0xbfc000817b0b12 0x64c1a040018606 0x1cfc2d84589866a 0x22661b784b28b63) (w 0x2276252802d06d1 0xb842a18235060d 0x22ee0cc847a916f 0xd0a45ec4610ee5)) (q (w 0x1dca45fc2af034a 0xd0c2c48333034a 0xec43b948c3867e 0x2306460812a918b) (w 0x4a406380d70abd 0x231e0f187428253 0x68c466c42908f5 0xb6c16e877a919f)))) (q (q (q (w 0x3fc211881691a3 0x89411087468847 0x234e2e68462902f 0x23562b385cf08c9) (w 0x166c3b984fb0561 0x235e19983350aee 0x142c28e84890a99 0x14ec2a448d98eaa)) (q (w 0x13ec46148db8a0e 0x11a42a8854691bb 0x200626e880091bf 0x238601483bf06d1) (w 0x12a610584a90502 0x12543db880f1011 0x5a41e08072901f 0x6b404948e382d6))) (q (q (w 0x140c24d880891cb 0x23960de88e491cf 0x158a07cc4dd01f1 0x32417648e983ce) (w 0xa2c14384b491d7 0x28c0be856491db 0x23be144847f08f6 0x1f22287c50f0a91)) (q (w 0xbb4064856309ee 0x1b3417581e703f2 0x14ec28748f18bfa 0x23ce06882ec8a1f) (w 0x79c0fc80c903f5 0x10ec08a41fb85da 0x11a429e84130812 0x4c1a7834d0bd6))))))) (q (q (q (q (q (q (w 0x1d1208ac3ad0022 0x17ac1a6803d0a7a 0xb6419548f5874e 0x96012836a91ef) (w 0x45a47cc4670a95 0xf5c23c4117830a 0xe561bb8394830b 0x23ee2ef80e90cbd)) (q (w 0x45a47ec0f10c21 0x3c447d40bb8176 0x13343ed41178cbe 0x23fe0a0816e91f7) (w 0xf661ec81a508fd 0x129a1bcc04106f1 0x52a480c52b0a46 0x52e173800f000a))) (q (q (w 0x2bc1e1815b0299 0xb401182710656 0x176a481c067000a 0x241638d80130022) (w 0x174e2b585d308c5 0x107e07f841f1129 0x218a44ac25d065d 0x75c11d44cd899a)) (q (w 0x1c6c0048904920f 0x1b40a085da920b 0xdea484c17102d6 0x1041be437b8082) (w 0x156e1df855a86fb 0x213a468c2d911a1 0x126c37c46cf8d9e 0x213e07688848df3)))) (q (q (q (w 0x1012442c4e311cd 0xb742e348e78832 0x1f3624a87cc8b8f 0x203a46fc53d11bd) (w 0x195c464480f89be 0x22e638c88b89193 0x22f240bc037102d 0x155c46c48bd8796)) (q (w 0x23be43a88ee91b3 0x12a20a5c00b0295 0x51422844a9858a 0x97428184f488a3) (w 0x225e44b830689eb 0x6a2485c2290605 0x143c11c45bd8b7a 0x130425e849d0f0a))) (q (q (w 0x7842b144bd8a76 0xfbc412450f83de 0x24360328170904b 0x20f42a6853d08e5) (w 0x24460a2832a921f 0xca2489c33b02b9 0x2142ee426184c2 0x2456023812a810b)) (q (w 0x1b414049178342 0x154c282854c9233 0x247610282f89237 0x1aec358866f0d89) (w 0x142c487491f8bf6 0x1aec47281450d8a 0xd1c0d681c10bf6 0x20f43624347923e))))) (q (q (q (q (w 0x247c47283470b26 0xd1e35885fb0d76 0x201a487c0c707ed 0x80c13f48078746) (w 0x1cac0f886ac923f 0x248e3ce827c9243 0xc8a492c0fb0605 0x1dca099c2f90266)) (q (w 0x2cc1814927855a 0xf543c4871a9253 0x154c40c492b87a6 0x24b616c83289033) (w 0x1c6a497c5530a99 0x246240cc6e11032 0x8a418249198412 0x1dcc47688c29263))) (q (q (w 0x18341e283d909ee 0x1bbc49586bb0b12 0x13bc38987170dfa 0x11dc26484eb09ca) (w 0x200427b87128ddf 0x69415387170ee6 0xf141a0833f0ea6 0x24ce2c4860d07a2)) (q (w 0x15aa49ac1a50ad5 0x230c3f58333055e 0x109c1fa83b51266 0x18341e286bb0b12) (w 0x206438d86ef0cea 0x15442a646ef9256 0x206638d83d307aa 0x24ce29c82130fd1)))) (q (q (q (w 0x1bbe37788190e1d 0xf4e1e983d50a9d 0xbac38981dd1201 0x1bf2389c3d30e9a) (w 0x4d407783b706de 0x77417c8133096e 0x1c2c11484d30492 0x14ec29e874f0e2e)) (q (w 0xf44295852f0a46 0xb2416286750542 0x1c4c35283d30d76 0xb2416285590cea) (w 0xf5428d85171256 0x2372099c6ef079e 0x1c3c150860d078a 0x210c37041358d1a))) (q (q (w 0x1aec0998135076f 0x1bbc28b851b1256 0x1c6a099c3d5079e 0x1bbc28b81330aa2) (w 0x2232099c3d5079e 0x206438783b70542 0xf3c37785170a36 0x4ce099863b07aa)) (q (w 0x1f2209ac56f0095 0x14e43e843b78a1e 0x73e0e78746878b 0xa021e7c36f0805) (w 0xe0425943d18ab6 0xf4e24d84f48703 0x9e422c802b02e1 0x1e9420643d580de)))))) (q (q (q (q (q (w 0x15c1b18394881b 0x24e099809286c7 0x1d521cac1330ba9 0x4cc3b344f58266) (w 0xa6609982988ab3 0x1e722adc1330fdd 0x4cc33745d58266 0x121609984848c1b)) (q (w 0x1312009c1330025 0x4cc3ec44c58266 0x19be09986f08c77 0x22008c1330021) (w 0x4cc16840098266 0x19d609988e485a3 0x452346c13311b1 0x4cc3c041158266))) (q (q (w 0x4ce09989228d4b 0x1f3a35dc507097d 0x74c11c46e183d2 0x1bbe0bd812a83a7) (w 0x11c4378c50b0125 0x170237ec54b0a92 0x138c3f845c18026 0x1c3e28388de8e17)) (q (w 0xddc28384e30979 0x141c3c244bd8aa6 0x86600482188e27 0x2400880130bd5) (w 0x1c6e21c84908e2f 0xc1a3a3c5070e55 0x126c263475585be 0x394308449b8a1a)))) (q (q (q (w 0x1d9e02c80928a1b 0x130a13bc4ff04ed 0x2b428c4235846a 0x6dc0af40ad8a2e) (w 0x2408a415f8596 0x4400985de822b 0x6dc04947818012 0x1e7600886348f0b)) (q (w 0x24a3e7c0eb1135 0x115a0d8c1c30362 0xb4c29041c3877a 0x57e0af83948fa3) (w 0x1e723ecc3d7070d 0x19323cec0090026 0x50405f4347868e 0x8d624e82348fdf))) (q (q (w 0xfbc088840d017d 0x7c425142e385c6 0xd5427e440d86ae 0x69414787aa893b) (w 0x1f5c19f82490326 0x101c30947f183d2 0x218240cc0350072 0xedc17548438792)) (q (w 0xbb41fa80cd076a 0x105431187190cfe 0x143c17543b78d5e 0x226e075860490c3) (w 0x15aa1dbc313076d 0x1f5c3f5818d0336 0x81410b861091b3 0xede18683b691bb))))) (q (q (q (q (w 0xc1c194829b0475 0xc1c0eb832891cb 0x50440f809283af 0xec3b343078016) (w 0x207e0eb88e48ecf 0x64c0d282270f55 0x214c0f487d70492 0x16f2113c4d30552)) (q (w 0x6ac0b448e58132 0xa6e14d89069247 0x52483c5d50501 0x1e12495c217040a) (w 0xdbc1c447858356 0x161c111855e926f 0x207e16f881e8b0f 0x1f5c127818b0fc5))) (q (q (w 0x207a3f1c2a903d2 0x28c23e49398a8a 0x218647588609277 0x248a49ec30d0d51) (w 0x5ec2024923827e 0x1f3e10a87ce927f 0x394171494186ca 0x43c49c86d885c7)) (q (w 0x40c2c384b69273 0x161e06682ec8207 0x118441783590206 0x134c1b78403080e) (w 0x1b62081c623084e 0x1fb4331862502be 0x1c64113815f8d2e 0x40c38386eb0c46)))) (q (q (q (w 0xbec33f872f0e46 0x40e3948939023a 0x1f3a113c3950db1 0x22dc2ed4359904e) (w 0x109c34b8359104f 0x1f8a1acc72d021e 0x89a0b1c1e902c6 0xd644138625009e)) (q (w 0x136c20681630d2e 0x43c375867f0e0e 0x154075813882c7 0x156c0d588b70bb6) (w 0x43c171816306ee 0x8d2087c5430e52 0x130a0b1c54309ba 0x6dc049823709ba))) (q (q (w 0x176c08481390356 0x3041a987cf02c6 0x189434b8765105e 0x89e39684950a86) (w 0x103411382a90fe1 0xbec383837909b6 0x1fb433187190c46 0x1d740af42278e46)) (q (w 0x18941ca415f844e 0x13c18385da844f 0x89c0458089036e 0x58c1fb80c10db2) (w 0x1cb43f686630d2e 0x1b8426d8427081a 0x1bac383837909b6 0x89c36c404f8086))))))))) (q (q (q (q (q (q (q (q (w 0x1643f686630d2e 0x43c0af804f0eba 0xedc3f686630206 0x13e37587290cfe) (w 0xc4c027830d0d5d 0x1661f787ee809f 0x40e29c88dd05f1 0x1a2a087c2170ca5)) (q (w 0x70a0afc69306ae 0x5c40b4802f089a 0x27c49d402f80da 0x70e0ee84a282c7) (w 0x162113c0a10b79 0x143202cc2e70216 0x814087423781d6 0xd401b8304821f))) (q (q (w 0xc1e0c9893485c7 0x1621acc22911f5 0x1544a0405981ca 0x103614882fe876f) (w 0x113610282170bc5 0x12d2261c21105f1 0x42286c22909a6 0x156e1738141112a)) (q (w 0xbb2345c0cd07ed 0x79417546e18182 0x1f8e06683f88f9f 0x73a3f7c0a308fd) (w 0xd0417f809f050e 0x1fbc2bc41cf867e 0x15ec4618333067a 0x162407083b5039e)))) (q (q (q (w 0x161c17682eb07ea 0x1bac21387190c46 0x230c15388b881c3 0xfd445f8589076a) (w 0x1c6431183190cfe 0x1b1407086af084e 0x13e39486eb009e 0x7418080b3039d)) (q (w 0x162449388c281c3 0x1fc646182a5039f 0x13f2022c0450259 0x172a413c1f103d2) (w 0xe0c1ed804d0ae2 0x11fc096809d10f6 0x12d2026c42907fa 0x1b6c195409d851e))) (q (q (w 0x6c0264383828a 0x3c42e8401b825a 0x191c332876901d2 0x12426d824e87b7) (w 0x15c610a89068853 0x1d3a022c0d70089 0xa022e5c3c50a66 0x8143cc416182c2)) (q (w 0x21ee0cf85788f33 0x249a44ac5390e49 0x105c1e748b7854a 0x105e072889a879f) (w 0x5c242bc54110ad 0x2376004889b88aa 0x19342e385ff0fd1 0x114c22a855a91f7))))) (q (q (q (q (w 0x24d6024824c924f 0x24e601980370499 0x249c47f806f0ab5 0x23ec10882f50ca6) (w 0x244432686830ed2 0x3cc17c48fb85b2 0x4400485c091ff 0x21ee0c7887a8b83)) (q (w 0x2392228c45308a1 0x14e443e48e58066 0x1f0622a87c0924f 0x21a6434806d1135) (w 0x24a49dc19b0685 0x8d2089c03d0226 0x14ec24d42358a86 0x150e29f87548937))) (q (q (w 0x1e624a0c23f0e09 0x11dc3ca47998a72 0x105e07684169287 0xd8a421c0391085) (w 0x10f43c8436389ce 0x133e26787348f23 0x2d22b8c0030ae1 0x1da448440b5847e)) (q (w 0x1096212844a8e6b 0x75a37ec53f0df9 0xf1c11341d785c2 0x242621383f6844f) (w 0x1e42481c0891205 0x23ec32644e789ce 0xe861d089028f23 0x178a47dc7670721)))) (q (q (q (w 0x4c43c49039006 0xdc25b49458012 0x115400449478072 0xb6016834a9293) (w 0x13743e684a5046a 0xabc49d4235892a 0x252e24b84a69277 0x1a543b4855b0bc5)) (q (w 0x2c0018634929b 0x25461b084ae929f 0xbc23e7c7cf0ac5 0x1da42f141f583ea) (w 0x227644e84a692a7 0xc0368211120d 0x255e036827e92ab 0x128a4acc09b0e79))) (q (q (w 0x8b40ed48c7918e 0x8b602d80ae83b7 0x7424adc1e90f5d 0xbf41fa84fd0942) (w 0x166439f833904ae 0x31c2bd87eb0b42 0xed403a842f01ae 0x26c095842f07ea)) (q (w 0xc8a03ac42f0686 0x1eac17d873d047e 0xcec08e83431102 0x1e4a03ac075085e) (w 0x1a4434785998aa2 0xfd24aec6970e7f 0x1e4c392495f86b6 0xf1438f872d1162)))))) (q (q (q (q (q (w 0x7424b0c2d912ba 0x258415884a10486 0xca42cf856304aa 0xb641fa839b0f92) (w 0xd6c4b042b18182 0x4ac46682b107ea 0x31c060834311ce 0x5ec0be842f01ae)) (q (w 0x1d603a807d00ee 0xac61fa83b50acd 0x4b24b1c1d10e85 0x10bc1a1888112b2) (w 0xbec191412d80ea 0x4b411f833b023a 0xd601a812692b3 0x221c01a89590f55))) (q (q (w 0x22242178075025a 0x1dca01ac075085e 0xa241a1407589ee 0x169201ac035025b) (w 0x21922d2c3390562 0xed445b4887885e 0x10bc19a888107ea 0xce42bd85a09103)) (q (w 0x152429f86bc9113 0xe0246fc55111be 0xd7c1158501070a 0x258c2ca85dd0b5e) (w 0x243c1cd87c9002e 0x1f40bd812b024e 0x9b4135888907ea 0x220421784fb09f2)))) (q (q (q (w 0x4b41a180350552 0x1f8432c8462806b 0x13cc3d3412d866a 0x1fec0ec85368457) (w 0x200c2a4832907e6 0x1bc42c426b9222 0x200c48285db08aa 0x198c3b4825d1222)) (q (w 0x1f0a136c7290d2e 0x1154049886f00d6 0x1fec08a800d075e 0x11a42a7829d09e6) (w 0x184c3b943818a7a 0xca409f8380870b 0x22e41c289110656 0xccc27d82331192))) (q (q (w 0x65c0c582d905f6 0xd40d1819f031e 0x24321c0c269085e 0x9944568015100e) (w 0x3043dc8700875f 0x75c493845d01ee 0x75413181d90026 0x14e41858679075e)) (q (w 0xa0c04984f90e4a 0x186430b86bf0f56 0x9a408e853d0b32 0x4fc40189110652) (w 0x5c21f9c2d90656 0x19607880650906 0x24c241c7890a92 0x75c14187fb0bd6))))) (q (q (q (q (w 0x2ec420853f0f56 0xfcc35e86130e3a 0x9a408e8803027e 0xfce16c83290656) (w 0x13ce43585990cb5 0x65c0c5833b07e6 0xd40d1819f031e 0x85c17c43f38702)) (q (w 0x196629c80f10b2b 0x117406087b90e0d 0x75c009892701ee 0x176c39b826303b2) (w 0x14e4185867f0cb2 0x151414184f90e5a 0x1c8c3d589111006 0x188c31286c50cc6))) (q (q (w 0xcec08e832907e6 0x67c0c7819705b2 0x7661c08269006a 0x43c1a9877104d5) (w 0x1b041fc85510a72 0x118c47384f9023e 0x9a416c857b0b9a 0xe0621784fb07fe)) (q (w 0x1e242a480650751 0x75c04987fb04ca 0x62c1c088410a7e 0xffc05d832904d2) (w 0xcac09f8803023a 0x75c1d7406585b2 0x186435f80930a7e 0x62c401813f00ca)))) (q (q (q (w 0xcac05d832904d2 0x19608e83ff05b2 0x14fc0eb821b04c9 0x65c032886b0c9a) (w 0xca413481a3031e 0xffc16c832b0176 0x1dc440f4065823a 0x196411a83530e6e)) (q (w 0x1cb41fc85390616 0x100c27c811f06da 0x200c2e6846311ce 0x189436286630af6) (w 0xcac19480bb00ca 0x63c0cb82d9023a 0x13ec1ff82690346 0x4b43d58283085e))) (q (q (w 0x7641ff881909f6 0xd40d1819f031e 0x16642f54065885e 0x1154037817101e2) (w 0x1d44b0412d822a 0x1da40968617115a 0x200c488832904ba 0x13cc16c832b027e)) (q (w 0x68c0cf818f12ba 0x174a096c18b032e 0x4b41ff87e11032 0x67c0c782fb0666) (w 0x19421780350346 0x1a407888dc825b 0xe5448888030b56 0x17e430b876904ba))))))) (q (q (q (q (q (q (w 0xca401885f10bd2 0x17fc3e041d985b2 0x226a08ac6bf022a 0x86e2f5871701e2) (w 0x3c408b853910f1 0x1a42cc821a822f 0x97408a8841072a 0xcac09f87690652)) (q (w 0x86e16c89111006 0x84401780a90ec1 0xe5410d88ad002a 0x1da412e81151082) (w 0x2444401813f12ba 0x13cc16c83290656 0x2a60c581970346 0x24c11584830b91))) (q (q (w 0x210429f854303ae 0x200c19486910d06 0x45616c832b027e 0x1afc2ff88690ca5) (w 0x3c417b887883af 0x1e0426c88768437 0x19e2115c4551042 0x8ac39286f710ee)) (q (w 0x86c1e2817107ea 0x14fc1ca80690616 0x1da412e81d71082 0xca44888803022a) (w 0x15442a4411585b2 0x150c185829b0a0e 0x454435864d0a7e 0xa3c05483ff0176)))) (q (q (q (w 0x4b40ec87ab0506 0xcf40cf818f023a 0x194194832b085e 0xd40c581970346) (w 0x194194826d05b2 0xd40c581970346 0x117c467403585b2 0x2a607884c280cb)) (q (w 0x1c2208ac44f0ee9 0xf2c21784030b32 0x21d2096c7190792 0x10bc096870d0346) (w 0xb441164035806a 0x6bc0df87fe83af 0x1b2421186cb111e 0x14ec28585050dae))) (q (q (w 0x117c2a8854b0a9a 0x1b44432864f0fc2 0x10bc2cc80350d62 0x22dc459877283b3) (w 0xfd405188c48437 0x68c217847f111a 0x1b4c19983350457 0xd42fe86cd0d62)) (q (w 0x11b437841d983b2 0x8b62a8854b0a92 0x239c04980f7112d 0x14fc2a5845f08da) (w 0x1eac04a822c846b 0x14fc16b884105f6 0xd436685fd03b2 0x239c2cc86d084db))))) (q (q (q (q (w 0xa0e01a817b02fa 0x1b2c05a81d70cd5 0x193c1b7806b0316 0x1b5c36486cf0686) (w 0x141c282876d0806 0x2241f486d108be 0x1e4c2a5854911f2 0x10bc08e8551045a)) (q (w 0xa2429f82d71082 0x76401a828304da 0xa0e21785a484db 0xa24141817d1199) (w 0x1b4c141c1a3111a 0xbec01a86cd04da 0x100c38441d983b2 0xc2c323426d8792))) (q (q (w 0x220c0b083c485ef 0xabc05a80750e4a 0xb5c150830b0cf2 0x1a4432e86170e1a) (w 0xe06185867882c3 0xd601a81d90db1 0x1a8c2fa80750d55 0xe16384838483b3)) (q (w 0x173a1d7c7fd0d31 0x239c1f9c4630562 0x15443c986a701fe 0xd419a87fd0d46) (w 0xd41d78477085e 0x17d411586a887f3 0xccc19a87fd0d46 0x8ae01a83f9075e)))) (q (q (q (w 0xa240ec84e90de9 0xc920ecc0950542 0x62c325806b03ae 0x1a840ec83430eda) (w 0x1ab442e817b06de 0x141c282840311ce 0x2241f486a708be 0x23e43c9854b0a92)) (q (w 0xcec08e8551045a 0xd42fb822b0a7e 0xf2c13641d7885e 0x75e3fe81d683b3) (w 0x1a8c11582fb0505 0x1ff401a81d70d52 0x8ae3fe86ae83af 0x251201ac1d7006a))) (q (q (w 0x2a443c41d78022 0x75e1d681d684db 0x22da141c45f08f5 0xfe619f83af89f6) (w 0x13ec119812d0435 0x68c171895d054a 0xd0419f818f033e 0x166400a412d806a)) (q (w 0x2a42f583410346 0x200c01a812d0ed2 0x19435f412d85b2 0x19629e87930a96) (w 0x1d2c03285510d7d 0x19601a812d0d7a 0x196c1a0859910d5 0x224a032c065006a)))))) (q (q (q (q (q (w 0x151c28281d708aa 0xf0421c873a825b 0xf7c290848f0922 0x8ce01a874a8437) (w 0x1b4411985990da5 0xd41a0406580ca 0x223c222848c85c7 0xebc3c886b08783)) (q (w 0x68c3ee86b90d7e 0x20641a0833f031e 0x19420d83ff006a 0x1154035814e80cb) (w 0x9ac12d826c80d7 0xb5c29f869f1006 0x6fc0358716829f 0x53c2a4822d0a0a))) (q (q (w 0xb5c420846908da 0x14fc2a5853f11f2 0x9b618585ee84d7 0x99a135c55104d5) (w 0x20d400781110a86 0x1c405380f30116 0x9ec14080270536 0x3e410983c50436)) (q (w 0x191c15380750cbe 0xebc32485510616 0x62c0c7819f0542 0x195c2348341067e) (w 0x474135865b0bd2 0x1bf2013c2d7006a 0x1d4441828100d2 0x63c15082a70d22)))) (q (q (q (w 0xd0419f88b510a6 0x197430b870d006a 0x96c0b040718c32 0xa0413d88ad02ce) (w 0x1d44588883078a 0x63c15082a70d22 0xd0419f88b510a6 0x185c32e838100e2)) (q (w 0x474013871d0e1a 0x9e11982d7006a 0x1ac282830b10e1 0xb5c11a85490112) (w 0x14fc136814f11f2 0xd41a0818b07fe 0x1dca035c2f70aa2 0x206441783b50d9a))) (q (q (w 0x1544389407187fe 0x1c419580bb103e 0x474035823f054e 0xcfc1ff82d70a7e) (w 0x10bc1a0819f031e 0x200c43c406b806a 0x1a4403880a90ed2 0x18641c083af054e)) (q (w 0x67c035870d0cba 0x20641a0833f031e 0x10bc119802707fe 0x19416b853f006a) (w 0x67c1d7873c804f 0xd41a0833f031e 0x1ae0a088f680cb 0x1a62038c7fd0d4d))))) (q (q (q (q (w 0x1c420d87dd10aa 0x1aa2038c599006a 0x1c4045c2330ffa 0xc9205dc02700e3) (w 0xcec08e8065047e 0xcfc47685f50d46 0xd435086ad09a2 0x11a438d40658ffa)) (q (w 0x2ba079c55107c6 0x200c302806900a2 0x192c34d8769072a 0xa841d786810bee) (w 0xd0419f818b031e 0x14601a86a30bea 0x142088c5511075 0x14603283e30ffa))) (q (q (w 0x20043558357105d 0x1a8438783790d4e 0xf8c3a0883880cb 0x1ff42a8803500ca) (w 0x22c05d802700a2 0x1f7438e4027804e 0x1960cb82e280a3 0x78c0e84027804e)) (q (w 0x53e06985c48177 0xcfa028c0510d7d 0x63c0cf8075054e 0x23b403a416185c6) (w 0xb8c0c7819f067e 0x1c2a0b3c0350996 0x1c9c2258701027a 0x1c3430b872502ce)))) (q (q (q (w 0x14942cc842f0466 0x746013853907fe 0x22e0e885990115 0x236a0e8c8290125) (w 0x59c390821b8aa2 0x1b0a11ac08b0e3e 0x1f7436081670436 0x14e40ec8819046a)) (q (w 0x10bc013803500e2 0xd402840718116 0x14604580710466 0x14417d850711bd) (w 0x59c39082330e3a 0x1c7c04587090c26 0x22c01386a70a72 0x1cac29c86ac804f))) (q (q (w 0x239c08f876480a3 0xb8c0c7823307e6 0x22c217802703b2 0x171c2ed40278ffa) (w 0x1a5c10387690152 0x63c16c833f075e 0x188c01a82e30db2 0x9c03286630e32)) (q (w 0xb8c0c783f880e3 0x9c38c8623006a 0x9c038822a8117 0xcec08e832280e3) (w 0x227c2ed416780e2 0xf1410980e90f76 0x1a5c03a80a90e5a 0x214c0c782a1054e)))))))) (q (q (q (q (q (q (q (w 0x188c1a0833f116a 0x19fc03286630e32 0xb5c013803500e2 0x171c1a5421b82ce) (w 0x2a410987510e72 0x1894274808b0d2e 0xb5c01380650cc6 0x582032c21b02ce)) (q (w 0x9c38c8623006a 0x1cb4032822a8117 0x9c038867f0116 0xc2c18286c480cb) (w 0x47c03a833f050e 0xb8c3fb818f033e 0x14e4396808b0cfe 0x19438c8623006a))) (q (q (w 0x9e013822b004e 0xff201ac1c305f1 0x114c1d6401b8036 0x104c30a406588aa) (w 0x1c629385230082 0x176a045c46708a1 0x23a2054c0f101d2 0x14c43fc416183f2)) (q (w 0xa9419f41678a6a 0x214280418f8666 0x5d43774085879a 0xdbc26884b6833f) (w 0x85c102834e8387 0x14ec28384c683f3 0x8ce27585208437 0xca211ac53b0d75)))) (q (q (q (w 0x214433a426384c6 0x974262827c84d7 0xa6e488866e84db 0x246a152c5290f3d) (w 0x5d447242e388da 0xe0605b832a85ef 0x7442a581870655 0x141c26786e883a3)) (q (w 0x135449a439589fe 0x35e06b87de875f 0xdcc02381290b65 0x8a4112817d1086) (w 0x1f8418187dd0442 0x412094c0ff080e 0x41618182ff02f6 0x42e1f7810b081d))) (q (q (w 0x5f601483bf06d5 0x1d0a1b5c44f0fa9 0x1f221b9c1df03d6 0xfce3e783bf89f6) (w 0xfe630086df0ad1 0x18420fdc4f903f5 0x1da42ad868912ae 0xbe416c86c68837)) (q (w 0x1b40a0861088a3 0x11763b4817102d6 0x1b1c27c875b0d0d 0x118c3d7863288c7) (w 0x8dc22e446383e2 0x106420142378ed2 0x1a1c11b86c68907 0x57431984770f42))))) (q (q (q (q (w 0x130e2c38742846f 0x8de17581e9046d 0xbaa279c0c505d9 0x1d7c257453183c2) (w 0x15141a987be8a8b 0x118c373842f09d2 0x1bc14d4545846e 0x1666173814102da)) (q (w 0x8540b6813f120d 0x1da42cc861100da 0x256c34345998c06 0x1b743e3818b0b32) (w 0x8dc06c86c70a8a 0x8de23186e702ba 0x18422a2c75d0d0d 0x16663b482151006))) (q (q (w 0x51420d83670785 0x200c308806d02de 0x11740c5847f07ae 0x5742cc884b0ed2) (w 0x1b9423186e70d8e 0x1b942138545046e 0x304484416f846e 0x18440e68742846f)) (q (w 0x180436f80e901e2 0x11fc051824e839b 0x1d0a20dc1a1008e 0x87e4878249043e) (w 0x11fc092876511a9 0x258a22ec42708f2 0x243c10f8285050e 0x64443f421f884e)))) (q (q (q (w 0x166c2cf85770b6a 0x11fc0c8845c850b 0xacc127886d084e 0x128420d821f050a) (w 0x109c26c890f118e 0x171c3cc88fc843f 0x14e410984e910fa 0x1b7c319821f0dce)) (q (w 0x1a74134823f0c02 0x172a10fc6dd02de 0x6ac017428589d2 0x3b402a821112aa) (w 0x1563b486c6805f 0x69c12581350b21 0x11fc0bb809f102e 0xe5428d83d708f2))) (q (q (w 0x1d0a04fc2a10dbe 0x1acc04f82490442 0x2c446384a1061a 0x180436f80550c22) (w 0xbc08e86eb02a2 0xa1437384d908ee 0x5bc34e86dd01da 0x4d42ec402f884e)) (q (w 0x232c12585010136 0xfd202ac2290f66 0x133c02a809f8942 0x1acc01784e30dd2) (w 0xa1437384d9061a 0x109c10f811d01da 0xbe36e816f0d3a 0x24043cc82f3022d)))))) (q (q (q (q (q (w 0x84c27482850b8e 0x54430186e70a72 0x45e26c81f280ab 0x15408b84f7005d) (w 0xbe36e816f0d3a 0x15611f884b124d 0x84c02a80ed08a1 0x5bc34e84270a72)) (q (w 0x15421286e680ab 0x200c081402f805e 0x4ec35986c705ae 0x243c06b81cd07ea) (w 0x1a7430086df0c66 0x1b9c27d842702de 0x136c017868709f2 0x40c05880e280ab))) (q (q (w 0xac400f82d90b0a 0x1b7c1fb83f50d8e 0x1a74076811d02a2 0x1a1c27c86e7084e) (w 0x1560b78055005e 0x16b41fb801f06bd 0x154213855d07ea 0xbc34384f909f6)) (q (w 0x5e40a9402f8dbe 0x7cc14480630ee6 0x15d449d83430682 0x1c5430f84f70fd6) (w 0x156395826909b2 0xccc356830d0d85 0x13dc3e4833f10c2 0x1c5430f8075054e)))) (q (q (q (w 0x65c0cd818d0c86 0x1a5202ac72b00aa 0x156395805509f2 0x93c0ba828f11c9) (w 0x5b203ac33f0492 0x8042f140d784d6 0x9c32141178422 0x38209dc0ed026b)) (q (w 0xc3432141538b12 0x1caa0b7c6e9004e 0x45c34a84f9089a 0x5e62a98548822f) (w 0x4420b7c30902dd 0x2452088c0f3090a 0x75447f4195832a 0x51c2918265000e))) (q (q (w 0xb4c14c81d105c6 0x188427a83490f52 0xcac19483170aae 0x1e36b82d90e5e) (w 0x1c15f868d0691 0x1cbc2ab862102a2 0x19840e0860c800f 0x188439786d7000e)) (q (w 0x30c40b8302800f 0x3fc20f8461032a 0x1c542a5853d0e42 0x1cbc22f8199019e) (w 0xc5433e86611176 0x190c0038727086a 0x30e0b786c3062e 0xf5c28a883708f9))))) (q (q (q (q (w 0xa74141854c819f 0x1834194818b0cea 0x117c067419585b2 0x1cbc0ca86d6819f) (w 0x1c9c21a86210186 0x1e18b8643000e 0x146428e80cf0a99 0x30e1a486750a16)) (q (w 0x1cba011c023015d 0x1dca003c0070aa6 0x22fc1da88c3054e 0xfd418c867d0b12) (w 0x187c01384270c86 0x1ba40b786c30e2a 0x1e4c39040cf800e 0x1c9c39785510832))) (q (q (w 0xc643214195819e 0x65e00386e9004e 0x13ec0d3c18f11b1 0x1b0c38a861f039b) (w 0x1b5c499869502de 0x1ba40cb867d00aa 0x6541fb4055800e 0x1ba202ac0550182)) (q (w 0x45a09ac007026a 0x1b5c02a86611006 0x20d44a485e2822f 0x1da403587f50596) (w 0x22c1f484f90d2a 0x148c293805103a2 0x1cbc2a8811705f2 0x1c9c16c82e90c42)))) (q (q (q (w 0x1c374813b019e 0x4d436b80550cc2 0x1bc1c1894c800f 0x14634a862100da) (w 0x128426181e509f9 0xfd4175801d076a 0x1ab438a861f07ee 0x30a02ac427000e)) (q (w 0x7d2035c5530592 0x56413e408b81aa 0x30e33a826b04b2 0x33e07280eb12a5) (w 0x1f22072c15704d5 0x1da4481411782c2 0x1c3fe86ac826b 0x1fb4356413b8c86))) (q (q (w 0x1d7433e4157800e 0x65608a832a82df 0x4520cbc00f05ca 0x1fec194832d05ce) (w 0x4562a4854b032e 0xbaa0abc1570cc1 0x1d41a1419783f6 0x796208838e83a3)) (q (w 0xf8c079837d0e42 0x7442648941087e 0x6ec0a8811d0e2a 0x154393813b02ae) (w 0x1c35681e90552 0x248c2b8813483eb 0x7d434a8051019e 0x1ab20fac1570276))))))) (q (q (q (q (q (q (w 0x7d4003892105d6 0x246409a41f58cfa 0x55c27c8695058a 0x248c483413583ea) (w 0x1a5402880cf0416 0x1462028c13b0c42 0x154416886f50de2 0xcc41078736819f)) (q (w 0x6242978901020e 0x224236813f045a 0x14413480cf0122 0x7d409a872b09d6) (w 0x4ec0ab81bb0c42 0x1b5c39780550e4e 0x33e2c383f280a3 0x1e3c34a831b02dd))) (q (q (w 0x4ec37481c70c42 0x1c35680550e4e 0x150c312400780a2 0x234043808f0ffe) (w 0x1462fd803d007e 0x189202ac7ed0bc1 0x1864047c40b08d2 0xf420c84270c2a)) (q (w 0x17ca083c4150082 0x20bc30a41358fae 0xf5c1c8840b06a6 0x11ec23f860b08be) (w 0x10401d803d084a 0x23441e2413b820e 0x105c001813b0c3a 0x17bc09a800d05d2)))) (q (q (q (w 0x21c0c581cb0632 0x2c00a8611011a 0x1852043c00d0006 0x1dbc22f87650816) (w 0x4e406084170bc2 0xec01e8611010e 0xc00a81070082 0x21e174800d0016)) (q (w 0xf43b281fd08f5 0x21a09ac1070082 0x1fc42f94087862e 0xd5c30e84eb0f36) (w 0xd4c1d883910c16 0x1854308831d105e 0xf5c2f0840b0372 0x11ec23f80df08be))) (q (q (w 0xc401e818b026a 0xbec020803b0c1e 0xc04385f7002a 0x41c028800d0016) (w 0x30408383f6810f 0xf40438139026b 0x149c20740878076 0x154c2a541398a46)) (q (w 0x2c2a985da8277 0x9c301800d0006 0xc5411485ee82af 0xc0c426853b000e) (w 0x9c30180ff02ae 0x176c2e280d90bee 0x34001800b00a2 0x55e0068087129e))))) (q (q (q (q (w 0x5aa0b7c4dd0c39 0x7d63d284750892 0xe4440b881d0495 0xd4c00f81250bde) (w 0xfd41fb831503ba 0x14d4293890f05f2 0x183c0fa853d081e 0x6840c5808d0076)) (q (w 0x180c23c83d70322 0x11ec0cc85e10346 0x10401e840b08be 0x21c4a78051020e) (w 0xc005800d002a 0x23442a85f6811b 0x21c4a781570c2a 0x21e09a8107001a))) (q (q (w 0x23604383ff0885 0xc414781a30af9 0x253c0c8860f0342 0x34001800b002a) (w 0x49602883010606 0x253c092811f05d9 0x1edc310411f801a 0x1edc30e41358c3a)) (q (w 0x8a4415862103e6 0x14401f860f0496 0x1364269813482af 0x16dc4504135807e) (w 0x8a412682890ad6 0x14430780310ea6 0x1f2c144824c83eb 0x7cc0f188171146)))) (q (q (q (w 0x7d431087b70c3a 0xc542f7813502ae 0x185401f860f06fe 0x180c0c881a1011a) (w 0xc00580150346 0x494091805101f6 0x47c2fb800d129e 0x20fa08fc087088e)) (q (w 0x14f420941238092 0x2c23d845f0bb6 0x1040068003007a 0x14b409d4125820e) (w 0x2334092845f0bb6 0x180c00680030016 0x47c0468615004e 0xc0058015129e))) (q (q (w 0x5141d6408d801a 0x47e0b8816b00de 0x26e124809b0495 0xbaa092c3170bed) (w 0x183c01882ed02a6 0x3400580030c22 0xac42c2413580a2 0x47430780b301c6)) (q (w 0x41c1fa415387ee 0x54c00f83f682af 0x23409a830102ae 0xc0058015020e) (w 0x1fba09ac051001a 0xed44618773067a 0x4d4199833502ae 0x14430780310c22)))))) (q (q (q (w 0xc0058015020e 0x143c2f74135801a 0xbac1da87c90636 0x1a2c307803107ea) (w 0x41c0468135024a 0x14d41e2861c826b 0x14f4305841306ae 0x54e020803d087a)) (q (w 0xec4307893b10d9 0x54c220837f08fe 0xc642f787d70b92 0x117c1fb80c1033a) (w 0x1fb42fb81070ede 0x13c00a81350c22 0x34005800302ae 0x232043c087011a))) (w 0x17da043c087062e 0x21e09a80870fda 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212942310889210793618405638148),(3,1884262),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,3579064689059241861140),(17,62870636617056572025176197),(18,125358017388681),(19,532505),(22,887299847174111366),(23,864777446627999785),(26,73751153519569167027314756),(34,396339309344661509),(37,9740205143287027277828),(38,3578848511878611763204),(39,139653010686105),(40,1105974),(42,729668911339962421),(44,968376734759198867),(50,1053966022695166087),(53,77076142222854117965701208),(56,1103503964563890262),(58,17281911249664149852270349782383558680),(66,499924849418960902),(67,1835143),(69,29140078239749),(71,8302007728899599024263),(73,95668115996806),(77,468396903785332753),(78,495453140528128047),(79,6778716197),(84,1144013822027341973),(85,1076457628526428294),(86,140753462165649),(90,990894183341555753),(93,454886654860378147),(97,58337570671418078030700678),(103,351309911012982788),(107,544751954856225219438200324230),(112,193138293460732044070820683782),(114,58337570657900681810321542),(121,1148541614467653792),(124,127008962420909),(129,69218087537911223741988928),(130,10256777044789584658450),(131,1106009),(133,9076770979995400216723),(135,8449428540408032542774),(136,9408852905719020134534),(137,968374536876777616),(138,9445881518896750887068),(139,30528254979647596572852230),(140,963870386017198226),(141,963870386419859607),(143,579422436205498267531773902983),(145,31435871668052554829561881),(146,106113140842548),(148,26599578089280079797624838),(150,42540468488706491214318272253363749021),(153,779216204627804294),(156,1103500670391599254),(157,140204243140801),(158,8523404677778193956936),(161,77380624392205597028302920),(165,14698373267),(167,5838708761),(174,14831583285),(175,1026930677746540588),(176,14647169687227289714694),(177,436900846807425041),(178,1148545463832027312),(179,7785368267354646282403),(183,128108607889508),(188,140204243271873),(190,15302434957),(194,114905475432536),(199,35737819275309),(202,1004405533187473554),(203,3726593612800007053318),(207,396351403905458184),(211,193141618117416453142093209606),(216,869290396399902854),(225,56630687899686),(230,23576451806937572417183750),(231,240183944479044122018624937990),(232,2109608306843768292513470432378904),(233,819750800968704165),(235,9076897091231669649586),(236,14362017871),(237,68310876637340193592213667),(242,8560262142083443769431),(249,57181382975493),(251,6778429485),(252,8449559144797226287238),(268,579421832369809290518511001762),(269,1148544913740710054),(275,237708969987889299084955287558),(277,17047126041),(281,1153047412648313001),(282,1148545463832297638),(283,1220705),(284,819750800968704162),(285,1035923583082487970),(286,1035927981531652258),(296,65288230010875998232543287),(304,129205167079599),(305,129205167079587),(309,58337570657900681810362502),(310,71031513187840164512235654),(315,140754602025055),(332,106114751643782),(333,7527113853071961333907),(338,134702725193901),(360,97318121750662),(379,237708063920772435063622270985),(387,123616244075262640916799494),(419,106115086336028),(421,887298196832829572),(422,109412279795844),(423,950348591616016516),(424,1022406185653944452),(428,3800484190580187258921),(433,69823436044571310682349701),(436,112163609419908),(437,122608030015634),(440,179226167279687),(441,23576857590268998461833222),(442,179227241136199),(444,14362935495),(445,15436677319),(446,15436792007),(448,102816283795603),(450,7895593814900171063312),(454,9445804950007443939525),(461,27179728972),(462,869295344939606060),(463,923326993851793540),(464,4219248809499504341184646279733381),(466,8523395679932774949014),(467,986377388634980484),(468,1058434982672908420),(471,3800358068347996520473),(475,8449514104402369257605),(479,26575749165),(480,77379554490089514397335704),(482,1031423832416952468),(487,56631157776457),(488,7268809893694743478416),(489,129208119943341),(490,61963942288379895728021637),(492,436897547266039825),(493,56523960545025250742829084),(496,1153052360249286801),(501,1008921229187940496),(504,6494033124651220598837),(508,105557411668013),(517,999917878962077846),(518,61027056541743),(520,1613911),(525,31435650374669967808471057),(529,463918595274367001),(530,6778789961),(532,328789163828871193),(537,3578997135614385790996),(549,6778716233),(556,995408229403304106),(557,14362542169),(562,192420910907422),(569,1008928926708973726),(576,129205167120557),(577,6308945990),(589,1148547113099509926),(590,450402848590045228),(596,1040457421427155113),(599,127558718357668),(606,9408879927316784357544),(608,1071984270166769830),(610,58337570675921678262050950),(614,56631627423780),(615,495452590638030889),(627,8523364146487770816665),(633,3556974611),(638,54980816502828),(640,24562753582),(646,60480052191273),(647,14646953507848106164230),(664,3557105699),(684,1013405584475758726),(685,8043699253277296402579),(686,26105987148),(687,1769933346462285828),(688,15034024025),(689,1787947744971767812),(690,14610172612439680614406),(691,26911293516),(692,42884510621702),(693,15089787958356128956422),(695,3252489),(697,18052923468),(698,3350797),(700,14462598659850004201478),(701,26374422604),(702,23576414949478771034554374),(703,3252551),(704,18278994567683015902077845963326750726),(705,3252501),(707,434195),(708,53330676473887),(709,3350807),(710,8117490738668447703188),(713,16577421466),(714,9003042531802677936261),(724,3350847),(725,89070240825351),(727,3252549),(728,1463688571801092100),(732,8449410519962276364451),(733,89070240825423),(734,1947304454500553425822304321011718),(735,8052374120802385627220989945462790),(736,1053962173263970376),(737,27381055533),(740,774708206148550700),(744,756693807639068712),(746,97318390186118),(749,139648849559684),(751,1026909785281298532),(752,729668911339962396),(770,810737003167514676),(771,126456052408487),(774,9408708775135029731462),(776,864780198695960640),(794,729666712316706840),(797,869292046472691846),(809,819744202422255670),(812,1031423832416821381),(823,981896881503576211),(826,869290396399935622),(837,5906014227),(847,12550856874),(850,869292046204256390),(858,7416383839136856023180),(877,986391134744920196),(880,1220661),(886,109961364119641),(889,69217681669002059599462444),(891,1026943871617933408),(892,1148547113166889158),(898,126457260343401),(903,140203236532439),(920,117657945514073),(921,123159665246297),(922,76774906955189633609343124),(927,1148512469422620716),(929,2878034367763275890692),(930,9076798003793328914582),(931,1148549311920652388),(932,53330676531229),(934,6778429481),(935,1044961022799421613),(936,1044961020786155693),(937,56629010030633),(938,1107988324952621206),(939,140750441783456),(940,3837170490052855488520),(942,3557138473),(943,1351733),(945,3837377679277832085574),(946,712724),(947,905319193217540233),(948,12550774947),(949,1153049059566846097),(953,2878034374361151045638),(955,99516070494248),(956,1049449226176331828),(957,102265454215300),(958,69218419556783805007446152),(959,97318120980524),(960,1053967671761666148),(961,436889298781052953),(962,783714856385847430),(963,1099005867931246788),(965,102816283893919),(966,8301940138067320078360),(967,7121222423157345353781),(970,15033630809),(971,8191196629828961018006),(972,127558718234787),(973,1044961020786090153),(974,1053962173263577112),(977,9445881511201578803369),(979,128654404575399),(980,123708011552928),(981,23576378015458226969116678),(982,12550856858),(983,3557064729),(984,255039224839743179931013947417),(985,3800484172986323378212),(986,450567),(987,1040457422434017446),(989,923334692245373085),(990,1153035867306459305),(991,48383075459097),(994,140751448440943),(995,328785314934104084),(996,26575749196),(997,193135270555792614949463916548),(998,134155922612388),(999,14646953510045854253060),(1000,1153049061915893905),(1001,53330676416541),(1003,35737148137504),(1004,7711207445555250249796),(1005,468430991934431270),(1008,51682885427225),(1009,48383075459091),(1010,29139205824520),(1011,671084725137514504),(1012,1098981125563646100),(1013,27381055564),(1014,434205),(1015,436897545655156753),(1016,29319329160039565676093446),(1017,3246874668697624141832),(1021,131403183644834),(1022,434201),(1024,140203236565190),(1025,12550643859),(1026,8560284664479895593158),(1028,8781695141208057897161),(1029,131398619684902),(1030,140750441750688),(1031,69823915659915026832359586),(1032,121510666272797),(1033,92362533871656),(1034,11274723373),(1037,9076793500193768792262),(1038,109962438172777),(1039,9076834014996014104726),(1041,8191327264457341984921),(1042,9076798002144061104275),(1043,351322555933859877),(1046,129205167079597),(1047,712772),(1048,3837386668332997222408),(1049,140754602934447),(1051,140750441807905),(1054,140204242903215),(1058,102816619552941),(1059,247721072001318947),(1060,15034138713),(1063,815240603533221912),(1065,35738289020969),(1067,71939646596774211337511113),(1069,1053962173263904832),(1070,1053962173263806516),(1071,463926291654434857),(1073,57181383237668),(1074,5905817625),(1075,6509797401),(1078,364834455871356944),(1080,1053962173263708200),(1081,5906210836),(1085,118477608307068424572575750),(1090,129208120172745),(1091,237593),(1093,7969930299079226622021),(1096,3246811620502199762961),(1098,1103505066155606112),(1100,495453140528324681),(1102,9003056068993060798664),(1104,12027745567050494967846),(1106,1490951),(1107,31433584114150981452881941),(1108,6510280783),(1109,31435318297265438485454873),(1110,8264956585624875040796),(1111,3579064697305511960584),(1115,23576857680345389592723462),(1116,1143956089881214992),(1117,436900846807261209),(1118,29319956398883714411659270),(1119,53330676359185),(1120,2109588495269298967992738181750792),(1121,29319329160039565676118022),(1123,2109620686244567064757832373026820),(1125,499956736397221924),(1126,53332622442521),(1128,12148170884),(1129,215510722273310),(1131,193138293497625538815980601350),(1132,193141618117375920745446875142),(1133,17181958375),(1136,13423386765),(1137,51989713908682455394680964),(1139,6308945942),(1141,3557007379),(1143,119687235206549993062400006),(1144,102261359812637),(1145,3557007385),(1146,77077212341178725563400278),(1147,12550840474),(1149,534852968530387177594783252633),(1152,135805257162916),(1154,139653681987788),(1155,779212906092920966),(1157,56628540153878),(1159,5905784851),(1160,120409074057373),(1161,14832640053),(1163,3579064689608527888401),(1164,792728653515694213),(1166,9003042531802678059156),(1167,1031419433833488524),(1169,6899798442230055862412),(1170,30239120105491),(1172,30239120072723),(1173,8449617691592382103648),(1174,12550840490),(1175,140203706269889),(1176,463904850170945558),(1177,1031427131153162388),(1179,31435871735624143573909512),(1180,57177826205703),(1181,35736879603729),(1182,1008906932113375284),(1183,423386749323436063),(1185,10201342041),(1187,6980165639),(1189,1099007517265797284),(1191,89070643503128),(1192,1044961021390299300),(1194,815246650914349189),(1199,6778716237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481023,get4 s2481023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2360a783170bcd 0xe4a09ac5030981 0x54e020803b07c6 0x182c21181350c41) (w 0x144020803f02a6 0xd5c0b78620826b 0x4a20a9c0510846 0x17ba0abc0510062)) (q (w 0x54c305815709de 0x1944178353026a 0x2c2f08125129e 0xba4046800d0006) (w 0x21a09ac107010e 0x1f8422f83ff0782 0x155c028800d129e 0xba409281350382))) (q (q (w 0x2c006808d0bc2 0x222a046c0870006 0xec21f83f507c6 0xee01385e70082) (w 0x13f418c81a70bdd 0xc41fa835706aa 0x182c01385e70c1e 0x41c04380510076)) (q (w 0x8a413b84b8824b 0x2004003836f079e 0x182c02880410aa2 0xc642f781070076) (w 0x184401385e7010e 0x34001800b0bb6 0x23442928034826b 0xd5c1ac86210436)))) (q (q (q (w 0x10401f81350c3a 0x17bc083803b0c16 0x178442780870632 0x9c2f38051024a) (w 0x2c2ed808d0c22 0xc6440e800d0006 0x179c08380870076 0xc0468611004e)) (q (w 0x4e201ac00d0016 0x253a01dc041007a 0x41c006831710ca 0xd2416485c8811b) (w 0xec30e848709f2 0x185401e853900e2 0x178404381c1006a 0xc005800d011a))) (q (q (w 0x104c29a812c8077 0x11a429e855511ea 0x10401e803b0bb6 0x21c0e080350c2a) (w 0x2c006808d0bc2 0x23a01dc6030006 0xec01385e70876 0x10401e80350c2a)) (q (w 0xc3bd4035810e 0xd0201dc00d0016 0x1ea42e4407182e6 0x179c18d85ef0eba) (w 0x37c2f081c10ffa 0x34001800b05da 0x180c01a85f7010e 0xd241608320811b))))) (q (q (q (q (w 0xc0058054811f 0xe01a85f7001a 0x134420382fd0fb5 0x1e34305836f0017) (w 0x23404383410ffa 0xbb4060800302a2 0x14401a85f7020e 0xbdc113838a801b)) (q (w 0x13440bb80e10666 0x1e3430583cf06de 0x11dc30780310ffa 0xc0a8808d010e) (w 0x41c17680c105d6 0x3402880350bee 0x10401f849b000e 0x1ff421d85e6801b))) (q (q (w 0x3430a84690816 0x17dc0438041007a 0xc7a006c625006a 0xc19d82fb0376) (w 0x14401a808d010e 0x183c01880ce807b 0x7401e811f0be6 0x19417682eb0182)) (q (w 0x17dc01d8003001a 0x8ca001c087006a 0x1374003400d859e 0xd6258837a8063) (w 0x1a01dc4b106f9 0x141c003403d892a 0x10625f8006807f 0x1a028c4c1000d)))) (q (q (q (w 0x12c411e4055898e 0x21e258823a80cb 0x1a046c4b10c0d 0x137c00340cf89c6) (w 0x47e25884f0820f 0x1a092c4e1000d 0x1504003412d89ca 0x4e629d8006826b)) (q (w 0x1a0a9c231000d 0xddc00341578a12 0x646117800682df 0x1c120d3c7b7000d) (w 0x1be400341f58962 0x5960b2800683f7 0x1a09ec13d000d 0x236c00341fd9002))) (q (q (w 0x86e3e680068403 0x1a10fc885000d 0x20240034227901e 0x8be2548006845b) (w 0x1a07cc0f9000d 0xe94003423187a6 0x8f61b180068477 0x1a13bc4e7000d)) (q (w 0x12f400342838e1e 0xa263c38006850b 0x1a14ec4b1103d 0x8d400342b190ae) (w 0x8d60138634800f 0x24a15fc3470d65 0xa0412c83270742 0x4fc0ad863b07aa)))))) (q (q (q (q (q (w 0x56e00183b900da 0xb8e0f9890f0e85 0x1562049c0030125 0xc14c42f38006) (w 0x2ae00180aa8533 0x183217ec0030ba9 0xc1f843278006 0xcf6001839e8663)) (q (w 0xd3a1aac0030989 0xc1d4434f8006 0xd8e00183a686b3 0xd2a1a8c00306a1) (w 0xc31d434b8006 0xdee00186da86ef 0x19d2168c00305a1 0xc352437d8006))) (q (q (w 0x4ce00181328707 0x241a0d8c0030361 0xc016438b8006 0xe560018784805b) (w 0x7e2135c00304d5 0xc13641f98006 0x35e00180d684db 0x1aa088c0030221)) (q (w 0xc061406b8006 0x39600180e48187 0x76a001c0030f1d 0x3820edc2e504be) (w 0x64400a407180e2 0x9dc0d3810b06ca 0x1064424813d026a 0x151a070c701082a)))) (q (q (q (w 0x3bc2ca413d807e 0xe7e0b7810a84ef 0xddc139813f01ad 0xf400343a186aa) (w 0x12641a843a58062 0x1c3430b8568874f 0x3843ca43a98d22 0xa4c28040e18856)) (q (w 0xf0601386e4875b 0x24f2193c37d064d 0xc5c35443d38752 0x225417c43d58752) (w 0x95413781dd03da 0xcd42de8329012e 0xb6442987d7031e 0xf5437282a90da6))) (q (q (w 0x1a44386861702a2 0xf4c35f8679023a 0x73204bc3a90d52 0x19e4348870d0c2e) (w 0x1b920e6c3d30d7e 0x19740e6c1cd062e 0x25e1d486a9012e 0x594253829703a5)) (q (w 0x74e01883a5007a 0xea43548319012d 0x7b627c8690812f 0x197425384eb0399) (w 0x1264495853901da 0x39c00a81ed0e4a 0xea4354809701de 0x39e18a86a8812f))))) (q (q (q (q (w 0x13e439240ef8752 0x1ca434881d3039b 0xea4354830901de 0x20f4193811483a7) (w 0x11c2b241158aa6 0x1b4a0f6c5bf049a 0xa5e394853d022a 0x12d427f892f0e51)) (q (w 0xa5c38e87e108be 0x1afc0e984d30452 0x1aa407786790612 0x3be04b863f0752) (w 0x1a4407785390399 0x802077c3a90d52 0x3bc1e041cd8aa6 0x5204bc0970c7e))) (q (q (w 0x19743b488031232 0x8fc3868617032e 0x1c9404b82c50da6 0xbb4038830081df) (w 0x1ccc49b407185d6 0x65e38084d10e3a 0x103c0858167069d 0x4dc0978035032e)) (q (w 0x94c021805300ba 0x13c16286d3074a 0xd4c19d80270c7e 0x82c2758901095e) (w 0x25a085c09701de 0x3843ec412f84f6 0xfc0fe851b06da 0xb14189812f011a)))) (q (q (q (w 0xcec013863f009e 0x42c27584af06a6 0x1c0404b80ef0416 0x1da44018014809f) (w 0x3861b287ed0cba 0x13ac25786d3009e 0x13e04b80ef0416 0x25c38084d1045d)) (q (w 0x13ac257804f01c2 0x25c36980ef0416 0x13c18c86a8809f 0x25a027c0270c7e) (w 0xb0419880e18186 0xc5435480970dca 0x3be02786e50da6 0x39c07787ed0cb9))) (q (q (w 0x24a027c04f0dca 0x202a073c2c3056a 0xed417185190446 0x1c9437b816507fa) (w 0x13c33c870d0c2e 0x1ca42a980970592 0xf42077c0270dca 0x3bc10987510ed6)) (q (w 0x1ca42a980970592 0x3be01386e5085e 0x17c085c83702a9 0x25c16482130502) (w 0x9c37287290aa6 0xb24085412f81a6 0x42e3948553012e 0x42c448857300c5))))))) (q (q (q (q (q (q (w 0x1c34251835b06ba 0x13c33c809704d2 0x132421780270dca 0x1c94069815101de) (w 0x17c1404063825e 0x9c37282c90216 0x18c0ee80d3012e 0xfd41ab849c80bf)) (q (w 0x9a438687010ac2 0xc3435f4063812e 0x24ec025824b0442 0x12842b683170dca) (w 0x13f42bd87430dee 0x32c36983b51266 0xfdc1fa80c101ba 0x25c134870d0c2e))) (q (q (w 0x18c1bf804f0cf2 0xac2077c05f0c7e 0x33c01f839f032a 0x134c2c0410b8a7a) (w 0x1d4c19a8333010a 0x24ec085830d0d7e 0x1b4c16c83170dca 0x3bc20a88490832)) (q (w 0x13c33c870d0c2e 0x18fc031837f02a2 0x1ca43f686a900be 0x8440a08014809f) (w 0x1da403787bb02d2 0xa6c00a405f812e 0x18e04b876900da 0x5a40b8814508ad)))) (q (q (q (w 0xb64456805f00c6 0x1da407080030d52 0x13c37282c90cba 0x1b4c31f8027012e) (w 0x1b4491838a80bf 0x7743b48803002a 0xbb417586d30182 0x17c027865d012e)) (q (w 0x5409f895480bf 0x25c3b4880311ee 0x197402f86a90da6 0x9c41aa4015809e) (w 0x17e08b84fc809f 0x18e1e483cd0965 0x22aa04bc4271151 0x134c03140e1886e))) (q (q (w 0x1e8c17980f281df 0xec38c83e30aa2 0x10fc02e83e3072e 0x1d7c12940f389d6) (w 0x4340c4410b80ba 0x109c0ec813f08e2 0x1f4c32b83950d9a 0x42c15082bd05a2)) (q (w 0x42e275831b0dbe 0x10d408bc8a90029 0x1c6400a810b0c72 0x76408886de8217) (w 0x3cc31c8027085e 0x87437d87190216 0xf2403184bb09a2 0x3be0778673079a))))) (q (q (q (q (w 0x3bc38884cb00c5 0x18e401386de80c7 0x3ce213847881df 0x1c62070c4db01c1) (w 0x76408b80630506 0x242dd410b8856 0x52088c0130022 0x155400a41178382)) (q (w 0x4de2ab8014825f 0x520aac1bf0029 0x154400a41678376 0x65622a80148313) (w 0x520cbc3df0029 0x119c00a41bb88d2 0x7062368014837f 0x520e9c46b0029))) (q (q (w 0xf9400a422f87c6 0xa0e244801484e3 0x5214bc3e90029 0x10e400a429b887e) (w 0xad621d80148563 0x520e3c1c70029 0x6d400a42e388a6 0x6ce0d98014836b)) (q (w 0x520d7c1af0029 0x71400a41c98392 0xbce2498014838b 0x52193c48b0029) (w 0x123c00a4355891a 0x562488014872b 0xfaa1cfc47708e5 0x11dc22b43a988ee)))) (q (q (q (w 0x72e23b81ca8783 0x20ca1e8c4eb0f35 0x135409143d38aa6 0xe19d80028247) (w 0xf5614d81c705e5 0x24c14c81570a3d 0xf2c1e4848282af 0xf8e26b876287bf)) (q (w 0xf9621583c9078e 0x3be184830d01dd 0x16ea1f4c22f0a41 0xf1c07043eb840a) (w 0xa6429043f18792 0x25c0c4871887e7 0xe5c07982708817 0x8ec08680930ece))) (q (q (w 0x10f40b783cb078e 0x1d9c138839681e7 0x25c21e81d30126 0xf4116829f01e6) (w 0x3ce083816f034e 0xf2407984830e11 0xa1436f40f38796 0xf7c1c2823f004e)) (q (w 0x2041cc80f30c72 0x3ce38c807b0106 0xfbc1a7823d0221 0x7ec0dd840907da) (w 0x64404b82b10e32 0xe1409a816f034e 0x20c040807b07be 0x3cc33981070732)))))) (q (q (q (q (q (w 0x49410684a681e7 0x42c3518539007a 0xfaa083c0f30df6 0xc4255410d842e) (w 0x6ec1a98825021a 0x4e40ec8387056a 0xfc404b87190c72 0x10ac01e83c9078e)) (q (w 0x136c08586a30a72 0x3cc37d81070ce6 0x3be07786a2812f 0x5bc158822f071d) (w 0x5bc158838e81e7 0x109c0798384820f 0x20c040807b0832 0x1c62079c0cf0732))) (q (q (w 0x42e2058517007e 0x42c06783e50df5 0x8ba085c0970e22 0x1bea085c10b1152) (w 0xf241e3810b07c6 0x2aa085c0970e22 0xbcc28b852103a6 0xe5c01283bd064e)) (q (w 0x5bc067822f01e6 0x109c21583850df6 0x1ec08584150832 0x102c1cc80830102) (w 0x18c077407b812e 0xc54351408180f6 0x12e2041c07b00c6 0xf2404bc4d30452)))) (q (q (q (w 0x19ca055c07b079a 0x20435c80ab0106 0x18e418c86728107 0x1ec03186a3004e) (w 0x1ae404b80830dbe 0x1ec1e683c90102 0x18ac013868680c7 0x18d43b4863080f7)) (q (w 0x3b401380f101d2 0x862040c0ed00f6 0x18c3d540838026 0x2ae03187ca812f) (w 0x1f22077c0630ac9 0x18c2bc40f380c6 0x436031856a8217 0x15ea088c0630fd5))) (q (q (w 0x18c2b3412580c6 0x646031855c826b 0x13f20ecc0630735 0x18c3b941fb80c6) (w 0x86603187b0842f 0x235a11dc0630af9 0x18c461423d80c6 0xa7e0318306850b)) (q (w 0x73a183c06311b1 0x18c41341cf80c6 0xd3e03187f0864f 0x21ea1c2c063116d) (w 0x18c3a1438780c6 0xe6e03185c28733 0xdca1e3c063118d 0x18c436437380c6))))) (q (q (q (q (w 0xbde03182f68793 0x7421dfc063077d 0x18c03a41d180c6 0xf2e031856880eb) (w 0x1c20f6c06303d9 0x18c02f407180c6 0x18e2d780f280bf 0x226044818111c5)) (q (w 0xa2209ec1390279 0x14e41fa83530062 0x7240da81568303 0x20140124157826e) (w 0x55c08382f3072e 0x8bc06782b102de 0x16e02d8252804b 0x55e29e81bb0a95))) (q (q (w 0xd221e6c4ef07d1 0xaac05543df822e 0xebc3ac81eb0546 0xf8e11480490246) (w 0x24a1cbc22f072d 0x14720e4c1b50392 0xb143de43e585fa 0xd541dc801487d3)) (q (w 0x6d40e9801487d7 0xc41c68288836b 0x4f20e9c03f03fa 0x21425a413d837e) (w 0x63c12683350132 0x134c114834310a6 0x554049438d8552 0xfbe268889887db)))) (q (q (q (w 0xed417583cb00bd 0x188c1f8c58707ea 0x16602c85da8813 0x1022205c6230795) (w 0xc54375440f884e 0x104e18c8645004e 0x191220bc20d1295 0x574357441f804e)) (q (w 0x1bac0b480d70152 0x23ac02f40a98ed2 0x13e431184f705d6 0x59c14d82f2886f) (w 0x176a21dc22f0873 0x1da4140806d1006 0x5040ad85da887b 0xcec054443f8ed2))) (q (q (w 0x2412027c04f0186 0x13a054c145087e 0x13e054832d04ea 0x13e02782c90879) (w 0xdf40ac82590265 0x13c39a826b02fe 0x176c01582808153 0x1da4037816d0282)) (q (w 0x1b41bd832a8057 0xac482814501ae 0x13c1d080a901ca 0x176c036826c8057) (w 0xac1d183ab0ab6 0x19c140402b8ed2 0x78c423404f858e 0xa3417f40a98ac6)))))))) (q (q (q (q (q (q (q (w 0x165c054822104ae 0x13dc0ec80f30732 0xcac0a380928153 0x8842af40c385ce) (w 0x35e18082ff01f6 0x3f4077857f1141 0x35417740e581fe 0x65c1b440fb83de)) (q (w 0x51e15788308267 0x28623d80a108f1 0x1ddc31983150c51 0x2e605c838082ff) (w 0x145a017c02f0ca1 0x5241964257845e 0x9ae09b880c8293 0x1112136c22f05e5))) (q (q (w 0x9d61ca8355045e 0xfc21b4c25104a5 0x6cc049437b884e 0xa6c1cb41b3838a) (w 0x49446941c580ba 0x71627781c48703 0x17a1cbc45f0029 0xe5c1e7405f89ee)) (q (w 0xe86186807a872f 0x1a021d1c1890401 0x6240ab43a18742 0x10fe10286f2887b) (w 0x1a5c21384190e7d 0xe861d085f107e2 0xd22220c1370799 0xe7434044438532)))) (q (q (q (w 0x9321cec3a10612 0x7043cb43a18542 0xc5418c807a888f 0xed405481fa80f7) (w 0x17c406e80cb07ea 0x11361ce868307ee 0x80408688bf0311 0xc0c19983350452)) (q (w 0x44405480b30602 0x17c41fa83b5003e 0x1a5c1ce868307ee 0xc0603d86650d0e) (w 0xb6417c8803087d 0x1a1429c86490182 0x199422683010d26 0x12b2180c3f700f6))) (q (q (w 0x92c0ee82f90a66 0x1a0c11480c10242 0xc0c29c84d3073a 0xfd41a983170c56) (w 0x1994114830107ee 0x1a4c1ce868300f6 0x10fe18b862a8243 0x5e00b801d0495)) (q (w 0xf1a00ec4a10241 0x4942ce43c789ee 0x1ecc04d88cb0566 0x133c1e3835b003a) (w 0x134c49480170242 0x19941fb85f10452 0xcec1ce868300f6 0x59434b40178602))))) (q (q (q (q (w 0x136418082490542 0x57c067807b0cca 0xe6200ec017093e 0xe7434182210be2) (w 0x10fa03dc07b0cca 0xc0400e807b018e 0xfd41ad83f7003e 0x2f40fc401d813e)) (q (w 0xb6447b853705f2 0x14e434b86850272 0x5c00e8693007a 0xfc200bc3f70182) (w 0x5e00b86810be2 0x153a00ec06306bd 0x109c00b4063807e 0x27e199840c80f7))) (q (q (w 0x5e3478419002d 0x5c03d843d0d2d 0x1ee05183c8802f 0x2f62278187073d) (w 0x78c181809b01c9 0x16cc06b855f0526 0x133c42f892506e2 0x98a06bc4d90452)) (q (w 0x8bc099412185ca 0x57e0d783ec8267 0x42a04ec2930139 0x18b2085c193034a) (w 0x33c08341658626 0x106c1e44107845e 0x7e61648016834b 0x112a131c0270c59)))) (q (q (q (w 0x7c07142b3885a 0x1a82164c765105e 0x9c31681c507de 0xec1c684ff0cce) (w 0x62435382010a92 0xc0629185f50376 0x63c0e7c4fb039d 0x152a1cfc5f5073b)) (q (w 0xe7c35781890a46 0x1a741cf86af0602 0xe7e0d980148603 0x1a9a1e3c1890a95) (w 0x17d40e786af087a 0xe120e7c69d031e 0xfb61a08343066a 0xec1c681c50ccd))) (q (q (w 0x6241c381d30c5a 0x13ec355812507da 0xc040c786af09f2 0x17d40e7839d07fe) (w 0x108400541d38d3a 0x1abc0c4820106de 0x73c1ce81d30d42 0xe6a005c5f50d3a)) (q (w 0xcfc1568201821a 0x5dc0b98404855b 0x63c0058341055a 0x73c0e986a10842) (w 0x24fa005c5f50d3a 0xd8c1e0417388c2 0x82c00b4177867a 0x74e013863c839f)))))) (q (q (q (q (q (w 0x1c8c39681a70e0d 0x5bc01f8050834f 0x13241d287030e3e 0x1d3c00b416f89b6) (w 0xc0601386408417 0x4c00480110699 0x80e1018016870f 0x146a1c6c22f07a9)) (q (w 0x5bc0d343a585a6 0x87411484db09b2 0x14e4208828882df 0x5bc12082eb0d5e) (w 0xf410e84c9000e 0x117c03140078452 0x4e40b784190806 0x8a401f805106da))) (q (q (w 0x1c396821d0992 0x8bc1cf400789b2 0xed400f801c80a3 0x5a00ec3f507ee) (w 0x33c11640638426 0x6240dd854c82df 0x84e1f08016834f 0x2472116c42b0c6d)) (q (w 0x24a4000424185b6 0x194421d86dc8003 0x13a429042db82ba 0x7bc000439f845e) (w 0x629882eb05da 0x196a1eac3170dd5 0xddc1ef862701fe 0x4bc2a681bb0382)))) (q (q (q (w 0x11c0b188c087c3 0xfb6217862c82c7 0xbfa13cc279002d 0x5a148c2910526) (w 0x111c1c1425984b2 0x1f9400c804c8807 0x3ca00cc0d905de 0x112a026c4fb0f9e)) (q (w 0x31c3f944058856 0x158c0cf80ee818f 0x7ac49882ab0546 0x48c1f183af0eb2) (w 0x7b20cfc2290092 0xc0c07e80ab0556 0x8a449281eb0526 0x3fc1b841ed83be))) (q (q (w 0x16cc0f68305096e 0x24940f581df0abe 0x39418141df8452 0x67c0ef809b1196) (w 0x134c492850d085e 0xa9c12740e58452 0x15bc23f810b0096 0xf24250835d024a)) (q (w 0x10941fa88bf01e6 0x32c054419f92be 0x2120efc1f307ee 0x14343a9809f066a) (w 0x7ae1638016813f 0x5a0f6c207002d 0xb0c00b4207858a 0x85610a8016849f))))) (q (q (q (q (w 0x5a108c211002d 0xa0400b42098412 0x9ee13d80168503 0x5a037c06f002d) (w 0x9fc00b427d84fa 0x996134826484ff 0x1ca161c26905a9 0xb0400b407384d2)) (q (w 0x96e12d80168583 0x5a036c06d002d 0xadc00b425d84ba 0xae615c8016856f) (w 0x5a162c2cb002d 0x19c00b427384e6 0x1a6034801680cf 0x5a163c77d002d))) (q (q (w 0x120400b42cb908a 0xbf617e801685ab 0x5a182c2690ff5 0x116400b43318662) (w 0xdde1bb801686bb 0x5a1f1c66f002d 0x9a43d3440d8eae 0x106e48f80168823)) (q (w 0x5a210c769002d 0xf1400b442d8e6a 0x10ee4998016878b 0x5a1c5c38b002d) (w 0xf4400b43b7876e 0xa96152801687a3 0x5a035c06b002d 0x23c00b415b82b6)))) (q (q (q (w 0x3e607c8016811f 0x5a001c003002d 0x20b400b42318462 0x20e1348082887b) (w 0x452073c0e7002d 0x13c00b411584d2 0xfa61f48016809f 0x2221f2c3e5002d)) (q (w 0xac00b408984d2 0x5e1f080168057 0x8d2134c3010dcd 0x18ba180c0110012) (w 0xfda1f0c6b3004e 0xb6421e443f8196 0xc060098300887b 0x17942fc83130bd9))) (q (q (w 0x112e0138636888f 0x11f21cdc29f0735 0x9ea226c8bd0792 0xac36c444f84b2) (w 0x114e17881e908a3 0x35436c804d0055 0x23cc331862308a6 0x394206445389e6)) (q (w 0x115601386eb0c46 0x654171821f1209 0x1c1c09481430e46 0x45c22a842f0c46) (w 0x4a601386eb026e 0x3841c483b101e5 0x158c2af85b306ea 0x12426d842f0c46))))))) (q (q (q (q (q (q (w 0x10320a1c4130cfe 0x31c07f81430eb2 0x4a426d80490256 0xc2408b86c508aa) (w 0x4dc02288870cc6 0x19fc013842f0dd6 0x31e3fe86af0826 0x3f445782430605)) (q (w 0x10d415582a31172 0x1c8c10282268257 0x304383844d0fd2 0x143409380490db2) (w 0x43428080fd115e 0x10d4209867f0c46 0x177408886c50a72 0x3fc181404983b2))) (q (q (w 0x10a41e4847e81fb 0x124112892506e6 0x10d4209867f0c46 0x119446640498d8a) (w 0x12403b891701fe 0x4ac21a81350b9e 0x1f5c37583090d8a 0x1cb427d84130cfe)) (q (w 0x31c3fe86af09f2 0xacc0f181a48093 0xe640fd843509b2 0x188c022847f121e) (w 0x10d402484130cfe 0x1163fe86af018e 0x31c21a83b308fd 0x115410d4045808a)))) (q (q (q (w 0x10a40ee83090d8a 0x19fc29c81370316 0xa8448986af0826 0x12602280270dd6) (w 0x19fc18481290d89 0xac40da40778826 0x1dc331814f0e46 0xa640248707045e)) (q (w 0x1bac48986af026e 0xe7c3834049804e 0x12401386eb026e 0x1154018889c8093) (w 0xc2448286c5092e 0x221c331819505c6 0x14e433f804906fe 0x4dc48986af0826))) (q (q (w 0x1140c580270dd6 0x227417a858c8093 0xc429c821b0512 0x19fc3628455007a) (w 0x1140c584130612 0x9c37581370092 0x126331837f0456 0x198c02480770455)) (q (w 0x12644380270dd6 0x92063c4130455 0x53c362872301ae 0x1c1c03b86630612) (w 0x136431181f30566 0x9c37581370e5a 0x1de02480c70cfe 0x34436c802b0cc5))))) (q (q (q (q (w 0x1abc0f882f109f2 0x19fc01386eb00ee 0xae024872d018e 0x66433184f908a1) (w 0xac02281a30dd6 0x188c07281808093 0x1cb418486c5086a 0x19fc22986af0092)) (q (w 0xac0d186eb018e 0x1bac3318451008a 0x11401581a30332 0x29c27483a88057) (w 0x147428c82810776 0xc8c031855303f2 0x47407c850d09fe 0x47419082fb047e))) (q (q (w 0x11617d823f0056 0x8ec0c5845f02c5 0x5ec14983490a9a 0x8a419d87530606) (w 0x217c30d404989fe 0x154c02440398072 0x134c28681f90056 0x233201cc4350072)) (q (w 0x1534206845f0316 0xac01c803f0aa6 0x1bc0b84039808a 0x40808336808b) (w 0x8a448587530522 0x143c2d140018a1a 0xc44326800105d6 0x191c19d85e90c4e)))) (q (q (q (w 0x618d85870ffa 0x600087fd0c4d 0x12600083170c95 0x1be00083090c95) (w 0x193407283150c8d 0x17a4024862700de 0x196a024c0010c96 0x117c0dd801711ce)) (q (w 0x72432683d30a16 0xc5c0fc83490612 0x4bc000864b0092 0x189c0728038802f) (w 0xc2418b86470c9a 0x432585e9062a 0xe32000c663002e 0xc343254017826e))) (q (q (w 0x1be18c86468093 0x193405983030452 0x7c024858501c6 0xfd41fb83b5026a) (w 0x1944013862705d2 0xfc432540018002 0xf1a000c5e90002 0x198c29e84270376)) (q (w 0x600084190cb6 0x12628683ad0ea5 0x198a03bc2070799 0x17a4053c37b0746) (w 0x106400e40b38002 0xfc32a816f0cb6 0x1932063c0010cc6 0xde418681a7073a)))))) (q (q (q (q (q (w 0xfc0fe80c706fe 0x127c01e80f90cc6 0x9c31380010bd2 0x9c213819e818f) (w 0x17a41d180d189b2 0x31c32f80010cc6 0x2ce32880b30c96 0x31e33180010399)) (q (w 0x62c19840b38166 0x2cc03740198032 0x31c32880270c4e 0x1bc053864a80df) (w 0x132000c0010bd2 0x1032037c4f30116 0x29e09b808b8392 0xcec18d87770ccd))) (q (q (w 0xae01586448167 0x342063c4f90e59 0x35e209867f0c46 0x654171843d1209) (w 0xcec0408167085a 0x41a040c0270c8a 0x15fc1a9837110be 0x32c079872307f6)) (q (w 0x7cc05484f70832 0x35c040800103be 0xdfc26c86230db2 0x191418686c50cfe) (w 0x1cb40638413004e 0x2a608b80008103 0x1bac063c3170055 0x10ac1fa40818102)))) (q (q (q (w 0x3fe202870681af 0xe6a040c72d0102 0x10ea080c7d7031e 0x1b1436c8101046e) (w 0x19fc0408623061a 0xac1ea841f0826 0x49e29c8240820f 0x1d2094c30d0055)) (q (w 0x77417b8247000e 0x1f5c429818f0552 0x14e436c843b0fd2 0x3b408e81070102) (w 0x4a436280010056 0xac1ea84130cfe 0x63c27d8306800f 0x188c49d809f01f2))) (q (q (w 0x1bac209867f0102 0x1b12003c007018e 0x1aba003c0070252 0x1aba03ac0070fda) (w 0x1c8a040c0070816 0x1b6420c842100b2 0x1c35783b70812 0x1abc215840880b3)) (q (w 0x16438380c7800e 0x1d3439640598002 0x20400386af00b2 0x1b1203ac02b00ea) (w 0xac03a867f0626 0x1c20786ae80eb 0x30410383688103 0xbac17681f703ba))))) (q (q (q (q (w 0x59c02e829b09de 0x1c35784370002 0x3e607f808100ea 0x81c128805d058d) (w 0x31c1e584150e0e 0x1cb431181670812 0xbb4060808101f2 0x17600386af00ea)) (q (w 0x1abc02e87ed0001 0x1fb402c405d800e 0x19fc3a6872d0eba 0x1e00386af00ba) (w 0x88417788a70605 0x1c015405983c2 0x4fc14a8092800f 0xae297832b0652))) (q (q (w 0x1a02ec1670001 0x6341564075827a 0x1a040c18f0682 0x13ec1c240c78746) (w 0x20604083350686 0x19aa07cc0270c51 0x56c02240ff822a 0xdf41ed88710ba2)) (q (w 0xb640a889111006 0x96412d825d11ee 0x117c09d4045925a 0x10d402280011176) (w 0x19b407f866b0c52 0x504335404581f2 0x2fc044811a81ff 0xf1409385d101fe)))) (q (q (q (w 0x19b41848659046e 0x13e4035408981f2 0x19b4044867b086a 0x2035c62901f2) (w 0x14f433b806b029e 0x18a4022852f0a5a 0x1ae013866c808b 0x19b2022c045000d)) (q (w 0x2c34c402f805e 0x39c10482788017 0x2fe0ae869c8113 0x992073c61b0795) (w 0xfe434e40f9852a 0x41e2f283ca81ff 0x71208ac44b0db9 0x441808871069a))) (q (q (w 0x170208dc0130012 0x1fb434c41298856 0x132c269867a8257 0x4642018320826b) (w 0x4660ab83df1006 0x4ee35e814f0c5d 0x1f4209ec3e70749 0x4dc012414387ce)) (q (w 0x56e0b88000804b 0x19020b1c9110001 0x2641264167862e 0x8a409a8085810a) (w 0x8fc30d83a30a1a 0x1f5c19f818f066a 0x186c08080070552 0x40626983a28133))))))))) (q (q (q (q (q (q (q (q (w 0xe8c1a182f7028d 0x33428780ef055e 0xbac19a833301be 0x1c080807105da) (w 0x186c373802706f6 0xf7c138802a80e3 0x1c0c08b81190872 0x117c3f683cf0002)) (q (w 0x15240ab854d0e3e 0xcec0ae82e9025e 0xc3f680a88057 0xbec0158006819b) (w 0x143427f80710daa 0x168c287809a8057 0xa4c34583370476 0x109c485875302f6))) (q (q (w 0x143411481350056 0x1c419d823f0c36 0x1d1c0bc80068057 0x1c401580070272) (w 0x1c60dd80068057 0xce01980370495 0xbe201bc189000d 0x26e0ee82450fce)) (q (w 0x9e201fc03f000d 0xa1c085408d811a 0x1a6206fc7b505fe 0xa9c1bd866702ca) (w 0x111a077c0270216 0x3bc2fa82eb064e 0xd0419f812501be 0x109c01383f5076a)))) (q (q (q (w 0xaa406881fa81bf 0x3be21383f5076a 0x12d40ee8031095d 0x740fd84db04de) (w 0x1841a980d10d56 0x15d41fb801f033a 0xa3414788bf0222 0x3bc1a1810b0526)) (q (w 0xfd41da81250bea 0xc4c33380df084e 0x43200ec0270c5a 0xccc142829f0fde) (w 0x17d400e86990b12 0xfd41da811101be 0x1ed419c401d884e 0x741bd807d00fe))) (q (q (w 0xed406f81250b42 0xe6200ec42707ea 0x1a030c0db0192 0x57c000407d837e) (w 0x37e274895080ff 0x9da080c2070465 0x13ac20b410b8a72 0x4461678440821b)) (q (w 0x14208bc31303e9 0x14fc00340518536 0x4be29e80068233 0x1a09ac139000d) (w 0x141400341398aa6 0x55e2858006828f 0x1a0afc471000d 0x704003416588de))))) (q (q (q (q (w 0x5c62a6800682df 0x1a0bcc549000d 0x151c00341818a96 0x1e2a780068313) (w 0x20a0c1410001 0x4fc000415982b2 0x5160a28000827f 0x2076c0ed0001)) (q (w 0x6e400040e981d2 0x68e0db8000833f 0x20d2c1bd0001 0x3ac00040f181e2) (w 0x1b6036800081d7 0x2034c0690001 0x6ac00041a7835a 0x6b617180008357))) (q (q (w 0x20cac1950001 0x6bc000415582aa 0x5ae0b58000835f 0x20b6c16d0001) (w 0x5440a6400182d2 0x5460a881ca829b 0xfa0b4c1410655 0x5e20dbc4ff07de)) (q (w 0x6b41ca41b982ae 0x65442d41bb82aa 0x1c41e786e2837b 0x3a430841bf88be) (w 0x1a405741c181e2 0x72e0a08610838b 0x5e20e6c42b07e1 0xcb20f1c135007e)))) (q (q (q (w 0x7de09f816d04e6 0x7f6300837b018d 0x95a102c1f10f5d 0x6bc17e4209819e) (w 0x56a10dc521072a 0x5b210fc1c100d2 0x6c4190416d80d2 0x9940a441b18692)) (q (w 0x5e20a4c3ab0122 0x88601f8139026a 0x622112c1190301 0xc0442d42278232) (w 0x89e01b82268457 0x5fe0bf850d0c5d 0x152116c42f0459 0xe1c009801106a2))) (q (q (w 0x4640bc40098012 0x1c409781888023 0x1b0404c86e68027 0x26616f86c080ab) (w 0x56a119c2590651 0x13a120c06d01d6 0x8c140404f842a 0x1812011c0670772)) (q (w 0x602033c2e705ca 0x162c082424380e2 0x8a449488a10b6e 0x4dc00a410589a6) (w 0x84c0494245838e 0x4fc19542478f02 0xed4077828484a3 0x91a077c42707ea)))))) (q (q (q (q (q (w 0x13fc0b8816f00fa 0x3bc01b80c70a1a 0x1b0430d832904ba 0x91e36a82d90466) (w 0x9a412383190cf5 0xcec134830d0676 0x91c1868054848f 0x9a418c867b0676)) (q (w 0x63410040558676 0x206040818f0336 0x1f12100c1a50125 0x940da850d0532) (w 0x24a012c22f0562 0x177a123c32b027e 0x4bc05e425780da 0x8ca05ec17102f2))) (q (q (w 0x2a4221426585b2 0x39409a4269827e 0x186c0e4815702f2 0x9be02a86e70272) (w 0x9c627f850d007d 0x2f40b7826f0885 0x4e4195827102e2 0x19ec02a86e705b2)) (q (w 0x1b9c18486c1062a 0x1b02137c6d500aa 0xc5433d8309004a 0x9602a86e7026e) (w 0x9438180d30f8d 0x2a40c583150cf6 0x1c7a012c0550dce 0xd240548025029e)))) (q (q (q (w 0x1b9c13781f9026e 0x19ec137803900aa 0x1b9c18486c1062a 0x154373816700aa) (w 0x91c0158098804b 0xb040f582b70cf6 0x1b9c01286ab0692 0x9400186aa80ab)) (q (w 0x26637380a90dce 0xcb4036813f0111 0x1e041f1825d0bbe 0x95a044c1ad032a) (w 0x59e0b5815b0282 0x2e605c80eb0bbd 0x19ec16a802b0d81 0x6b40ca80890f02))) (q (q (w 0x1aac21080b902ce 0x9c320805d004a 0x9ea015c6d50132 0x24c3d7825903ba) (w 0x6940d3864106ee 0x943558055033e 0x1b9c09c86d50dce 0x8c12d817680ab)) (q (w 0x5140a083c106ba 0x8e034815b0002 0x154012801d0055 0xae01286ab01ce) (w 0x208a02ac0a904d5 0x1fb4015408980e2 0x142012c0250d56 0xae417e802b82de))))) (q (q (q (q (w 0x2e60b783948133 0x1b740f884cd03f9 0xb6a073c0250cda 0x39e01b80e706fe) (w 0x1b72075c30d0d65 0x9c41f24167880a 0xc3400a86b302de 0xdc0b3829b045e)) (q (w 0x17401280e70d3a 0x13e401240e78cda 0x91a073c0e702cf 0x218c350417784ca) (w 0x1a8212bc4d905d6 0x95c0f884a101ae 0x2212bc02503e3 0x5dc11c80750426))) (q (q (w 0x99421080110462 0xfc09a803705b2 0x5dc08f80ac8013 0x1d601b82d90012) (w 0x1b2c056c4d910c5 0x1d6012827100ea 0x47c14b82c50a41 0xdc16c800902ee)) (q (w 0x47e18686b68013 0x95c0128075015a 0x2406b86ca80eb 0x9412b80750942) (w 0x1d9c0e2809280eb 0x5bc17e83e502ae 0x1d414d822f002a 0x58203ac05d006e)))) (q (q (q (w 0x17b433382eb0fc6 0x2b4004866a815b 0xd5c215895f01e6 0x2603a80250ce2) (w 0x65408d814707c9 0x54179816f00fa 0x2414d8037045e 0x13e4073805d00ea)) (q (w 0x87c0bb4009804a 0x1d605a82d90842 0x92056c15707c9 0x35e0048633040a) (w 0x8bc1f2816f02e1 0xfd41ab86dd01cf 0x6b40ca822b028e 0x46e319842f006e))) (q (q (w 0x6bc0aa80ad0125 0x716159863282c3 0x1b74117816100e9 0x1a7401b811b038a) (w 0x1d6004802501ae 0x112a06bc0f10469 0x116c1fa835701ce 0x65418081470026)) (q (w 0x8d2073c037035a 0x2bc0ad80b70042 0xbf4034829702da 0xb64210825102ee) (w 0x9943184021816a 0x840d781550126 0x9c073874d0c5a 0x13e4004802500ea))))))) (q (q (q (q (q (q (w 0x1ac3144021804a 0x26004802100eb 0x1a72010c29b04d9 0x9c40b840af8e9a) (w 0x9405780eb00e2 0xae048802a815f 0x55c01f803b11f5 0xa6c117802b07ca)) (q (w 0xd4c1ab84f90dba 0x2bc371841907ea 0x18ca048c037004a 0x2404880af910e) (w 0xac05680508123 0x55c0b840b5845e 0x23ea028c051016f 0xf94241815706da))) (q (q (w 0x2d4117802b08be 0x1a9c41786a106a6 0x7c2073c74d080a 0x13e4073411b8536) (w 0x2d2073c0250236 0x1d3420286a109f2 0xdc0738071004a 0x13e40ef811e81cf)) (q (w 0x136420286090832 0x47c13881888237 0x46c37f812f00e2 0xfc104411b880a) (w 0xe440be86b4823f 0x12cc3b3809306da 0xf9427f81570366 0xac08f84f905fa)))) (q (q (q (w 0x136408d829b045e 0xdc07380250012 0x44111803e81cf 0x24ec025813b0496) (w 0x3cc1cc856f03be 0x32c06e835b0942 0x74c22d8765105e 0x136420280270bca)) (q (w 0x32e09782428097 0x13e402540dd806e 0x94073803701ba 0x1a62004c0910012) (w 0xef4010404b8e9a 0xec43881b311f6 0x1c403e814702ae 0x47c17e80b50a3a))) (q (q (w 0x19c414d822f0056 0x24601b8025080a 0xbac0f3806105d9 0x24048406189ee) (w 0x9427c800900ea 0x17e02f82ea8013 0x5da03ac0770db9 0x1a4363809185b2)) (q (w 0x1d205ac1ed0502 0xdc0048025080a 0x161c02f407582ce 0x8cc049405f914a) (w 0xf3435040e784a2 0xc64103840500be 0x1a4140405f8626 0x112a08dc6310122))))) (q (q (q (q (w 0xdc02f840500ee 0x59c012800900ea 0xb64134832a8013 0x994053405f826e) (w 0x1de054840c80eb 0xd22053c7ed0c59 0x53c353411f8152 0x72414180ac829f)) (q (w 0x4dc0b783770692 0x5c40ab808a815b 0x13e40048137015a 0x23c434d4009804a) (w 0x2b60db86a68117 0x5360a6800f0609 0x740aac7ed005d 0x7434e41618012))) (q (q (w 0x18d20b0c00902c2 0x8c07480f101da 0x5b60488421058a 0x3be35885fd01dd) (w 0x11fc20288bf0791 0x257c077816d033a 0x85a077c42709f2 0xd0c2c483330146)) (q (w 0x257c0ce874908fe 0xe74213866b02da 0x1a72051c5ed0cd2 0x5de00e816d82aa) (w 0x24c1f380cf0a35 0x61c47b40cf85fa 0x99409a80cf000e 0x158c12a80ba800f)))) (q (q (q (w 0x1d4c1d685d90652 0x1b74003850d0452 0xb6421f81f306ae 0x9c427c86c707ea) (w 0x19b4359842709b2 0x940048601005e 0x2ee2fe80d0800f 0x28c01280ef0011)) (q (w 0x58400380250012 0x24186816c8147 0xc3400e40cf8c66 0x3bc2f280d081df) (w 0x3460678009004a 0x3bc31441618146 0x28c067800902c2 0x24003816c8147))) (q (q (w 0x25420283c8800f 0x2443c58150819f 0x33c05d809185b2 0x109c23f895f09f2) (w 0x94004801d0316 0x39a003c0070146 0x34400340bb8346 0x33e00e866c800f)) (q (w 0x2543a4823d0685 0x19ac16c80910176 0x62c33480cf073a 0x24633680090bda) (w 0x244186801d0011 0x28c003866d0c52 0x257c44883c8800f 0x66423f80d30f06)))))) (q (q (q (q (q (w 0x240178091886a 0x1c0138025000e 0x35a003c00700d6 0x18041bd406b81d2) (w 0x18cc18c80958d3a 0x6405a869c8147 0x6a05ac23f0efe 0x2d40cc80d3086a)) (q (w 0x28c0048007047e 0x11fa00dc0070012 0x109c0ce87d300f6 0x1ec18c811a80f7) (w 0x13dc0f68207084a 0xb7c329407b803a 0xa04034806d01ce 0x1ec01240698842))) (q (q (w 0x9c00d80070012 0xc4c00540078036 0x1e0b380068037 0x80203dc15f0301) (w 0x6e41a481810306 0x97c18240a38272 0x69419480bd048e 0x28c1a4852f0b26)) (q (w 0x2ee16780b58272 0x33e19d8309057d 0x67c068c1390819 0x35e297817881a7) (w 0x3be0b380d3000d 0x23c29781a501cd 0xc3c31881390146 0x59c07786290582)))) (q (q (q (w 0x55c28c408f800e 0x2cc2f680608147 0x1794030411b8636 0x1c012811b0c5a) (w 0x14bc119408f811e 0x7e413881b102f2 0x22c08dc23f0272 0x1c18880ef0096)) (q (w 0x12e047802502ce 0x39c0f581a50661 0xc84030863105be 0xcec025862d0bca) (w 0x9411f8167000e 0x4e428e404b811e 0x69c049815703f2 0x117c23e83d7034a))) (q (q (w 0x694049815702e2 0x4e4068818b034e 0xcb2045c43500c3 0x22c003408f82b2) (w 0x22e004804b02ce 0xfa2068c04b11e6 0x4741f6847f07ae 0x12c045819901a2)) (q (w 0x1c09c81670012 0x5c409780ac81df 0x1a8445d845f0302 0x12c08e83ed01de) (w 0x4e4004808b01a2 0x2b60688667000e 0x4e401c82250d31 0x22c05688bb08be))))) (q (q (q (q (w 0x12c08e80d107da 0x12e0b380070012 0xc2405e84ff02fd 0x23dc19d813903c6) (w 0x12c00483170c62 0xc54022408b800e 0x12c004811d008b 0x602056c08b000e)) (q (w 0xe2068c12f02ca 0x24056800702ce 0x1c02580cf0116 0x2404580ad0122) (w 0x4fc14c4007804a 0x961a480098656 0x56c0b5806d0395 0x84407882f88097))) (q (q (w 0x964047827c80db 0x23e0fb83768117 0x24629482a5048d 0x6941bb808b0125) (w 0x127c003408b834e 0x3be2768006815b 0x1a09fc361000d 0x83400341518a72)) (q (w 0x56e275800682b3 0x1a0b0c20b000d 0x12640034165892e 0x5ae257800682cf) (w 0x1a0b6c4ad000d 0x12940034171894e 0x5fe1b3800682fb 0x1a0c1c0ad06bd)))) (q (q (q (w 0x13a4003418786ca 0x66610780068313 0x1de20cec1ff000d 0x2b40fd41a5815a) (w 0x69e4808006815b 0x1a0d7c43b000d 0x40c003410f821e 0x6ce3cc80068207)) (q (w 0x1a0dbc3d1000d 0x16e400341018202 0xc601880068373 0x1a01ec03d000d) (w 0x434003410b8216 0x7161018006821b 0x1a0e4c41b000d 0x18c00341cb873e))) (q (q (w 0x74e1e2800680c7 0x1a0e7c1cf000d 0x49c00341df842a 0x360068006824f) (w 0x1a06fc0df000d 0xe9c003404f809e 0x5ac4708280800f 0x79e45283ca83c7)) (q (w 0x5aa0f5c5af0305 0xc40be41ed827e 0xf40f8c3f506a6 0xc7a0f9c42702a2) (w 0x39c12783310346 0x1fb40b885290d8e 0x5541e5812d039e 0x7434e8601007a)))))))) (q (q (q (q (q (q (q (w 0xc4020412d8442 0xc609a803d007e 0x41a01fc1f30259 0x98c34e40418ffa) (w 0x8bc0fc8520825b 0x23c1984135826e 0x6bc318408f82ba 0xb7407481d282ab)) (q (w 0x1ae03581c082bb 0x58a01fc03f018d 0x77c0b541a385be 0x54c01841c1830e) (w 0x88401f801d005e 0x88409687ed018e 0xc4188803e8063 0x54e00e80c68063))) (q (q (w 0x54c0fe41f38d3a 0x7c2018c03103e6 0xc40a8803d1286 0xc401f830d018e) (w 0x8c02780f48063 0x944123814106ee 0x8e16f82cb0f5a 0xf6299816503ad)) (q (w 0x18a406280d50099 0xfe3ae82ed0bda 0x932027c06500b5 0x158c02381a111de) (w 0x242c49282910156 0x164114850d0ea6 0x11e01884d301f6 0x1660e780ef03d9)))) (q (q (q (w 0x3bc152804f0121 0x13e01881cf0582 0x14ac29981630079 0x13a01ec0ef02e2) (w 0x73c02c803d0842 0x22c011404f8642 0x10441974023809e 0xb9412382cd00b6)) (q (w 0xeac077816703b6 0x1044196404f828a 0xd8c1c1805704a6 0xeac077804f0292) (w 0xd8a027c1450296 0x52c027819d0332 0x19402d8246809f 0x217401e852904c2))) (q (q (w 0x91a01ec03101de 0xaec16681710a52 0x3bc42e803d02ca 0x217201ec04f01be) (w 0x79c01e81ed0242 0x4f201ec04f01de 0x19c0b4404f860a 0x6640ce81e70c0a)) (q (w 0x394333403d807a 0xc434c85f50c5a 0x8c01e803f00af 0x18140c3816a807b) (w 0x21743d681210282 0x91a02cc1a301be 0x484130869f009e 0x3e428d404f85be))))) (q (q (q (q (w 0xf7434f81d5060a 0x69402c804f0106 0xf418781a3007e 0x6431840238046) (w 0xb0411f833b0d36 0x18c4023866a8033 0x109c34d88a50d62 0x1a6a00cc0230032)) (q (w 0x8c00c88a50796 0x7842d881828033 0x1ebc1fe887303de 0x18c433585fd01b2) (w 0xc3c1bf869b0d16 0x6600c8023084e 0x6cc0b581c10695 0xd42011c0630312))) (q (q (w 0x544299816700da 0x574011403d82ba 0x3a40788006808f 0x1e0a882f902e2) (w 0x114269803301c9 0x62415f800703ba 0xb6401880470676 0x17f4072866a8067)) (q (w 0xc5402380330d62 0xa8405a40338062 0x62400381dd0492 0x8a401882d909a6) (w 0xcc31786290c62 0xc240188047062a 0x11e1a280248067 0x24a004c0090169)))) (q (q (q (w 0x62027c2990146 0x23c33540198066 0x1a6a019c33b0cce 0xcec00182bf0236) (w 0xe0cf831b0066 0x6400183110031 0xc6c40986668007 0x4e406b80088067)) (q (w 0x1a6c28684ff00b3 0xc4019875d068e 0xe00c80030622 0xb940b8802d02f9) (w 0xb4c06185330a52 0x16405a800902ae 0x6418b80028013 0x6607781348007))) (q (q (w 0xb600181110ccd 0x6602080190641 0x204a019c1890269 0xb400c8033061e) (w 0x79435340198006 0x92016c0310076 0x4dc02b869b05be 0x64019823f0152)) (q (w 0x1ebc08340578006 0x64019805703d2 0x4fc1e140198006 0xc5402f866a8067) (w 0x143427f851680af 0x8bc09b8189057e 0xc2402b80310676 0xfca00cc0030032)))))) (q (q (q (q (q (w 0x4dc11781890056 0x18b2001c0030032 0x6600187ed110e 0x4141fb402b862a) (w 0x250c443862f0c52 0x53202bc03107fe 0x24b419580d102be 0x4bc16c818102f2)) (q (w 0xdfc015805680b7 0xae00c83090006 0xac05388f3029d 0x46414e40578006) (w 0xc5402b40658062 0xcac09c80bc80cf 0x18a4317850d09fe 0x1b6018863105b2))) (q (q (w 0xca419583050179 0x2194001408385b2 0x1b2047c7310117 0xac033808f0612) (w 0x1fb4333402b80ae 0x50c03d804e80af 0x13e09c8189025e 0xdc419b85a90b6d)) (q (w 0xc0c25b809d02f6 0x4ac01882290ea6 0xaa033c03109a6 0x15e00180570636) (w 0x12dc11d84010141 0xc0c20e829302e6 0x134c03388a50ea6 0xcec01882290a1a)))) (q (q (q (w 0xc1bf80570256 0xac18b802b0622 0x15e14c81ca8057 0x15a033c1370195) (w 0xac0884057836a 0x13c22d808a80db 0x13ec0f583be80f7 0x8a41d0851e8117)) (q (w 0x23e01884d304e2 0x10c04783090c5d 0x18a41fa83530726 0xac117813700f6) (w 0xec036845b0312 0x6600c8031009e 0xa6c117813700ad 0x112440840438056))) (q (q (w 0x8bc0c48805048a 0xac14d8003002e 0x6401880430076 0x73c0ad81e28007) (w 0xc8400182c1002f 0xae47986288033 0x4e445d845f0301 0x1843f680438c5a)) (q (w 0xc37680190232 0xc8405d869a8033 0x10600c80410032 0x4bc027c4230d4d) (w 0x1a8431686990086 0x13202bc0310006 0x229447582ed01b6 0x1bb40208057009b))))) (q (q (q (q (w 0x11a020c0190006 0x1a6c09c80b505be 0xfa023c0410032 0x10400c8047061e) (w 0x3422f8184807f 0x4e43ae802b044a 0x10408c803f0086 0x3600186ed0032)) (q (w 0xc350843100c1 0x1a6c13880588033 0x1a6400c831b0cce 0x2d428880088033) (w 0x1d74335400980b2 0x64069831b0012 0x1a6408d80b28013 0xc6c02486668033))) (q (q (w 0x6427d81250bae 0x6601886990d36 0x1402015c44f0361 0x143c28685d90522) (w 0xac358866b0062 0x229406482eb03ba 0x4e418d81f905da 0x13400680190012)) (q (w 0xc4400680090032 0x19c0274009801a 0xc3c34c80030d42 0x2431680310cce) (w 0x343f68054801b 0x1ff431440198012 0x53a006c00d0032 0x11141cb40198196)))) (q (q (q (w 0x1a9c1b780e107ae 0x2409b80a900ce 0xc431680030d42 0x3409b862d0032) (w 0x1d7403b40198012 0x64004800d026e 0x2ca006c0190fda 0x70c0184019847e)) (q (w 0xac00986a68057 0x64333822904e2 0x1a6400186a1026e 0x14bc0c040198062) (w 0x47c14c802502de 0x1d740e3866b026e 0x6418d80cd0fda 0x341888009001a))) (q (q (w 0xfac40d88108013 0x1c409782b506aa 0x6618a8008801b 0x22012c0030ce2) (w 0x108c33b403f808a 0x19ac03a805f00b6 0x18a401881390012 0x9601f80250032)) (q (w 0x4e416c80bd0655 0xfe00480030d96 0xebc01c828b0431 0xe601882290a1a) (w 0x10631e812f02f1 0xfc09c802b0072 0x9428684ff0452 0x3f437f40398062))))))) (q (q (q (q (q (w 0xc03a805f00b6 0x18dc36581370012 0xfe01880030452 0x54416c88370135) (w 0x1b42021c2a10012 0x48c1d7804300ce 0x10401881370452 0x8b409b850d09fe)) (q (w 0xfc01580310006 0xc401282290072 0x9400c8668804b 0x6bc09380828033) (w 0x1adc21986b10182 0x2409c80cf0006 0x1d402d813a8007 0xc0048139019e))) (q (q (w 0x1ac4012862f0032 0xe0048317004a 0xa00cc1a70301 0x1a72001c0090612) (w 0x26001860100de 0x722012c03d02c1 0x5b447086c704b6 0x74c01e802300d6)) (q (w 0x18c191815d05ae 0x1a7201cc00302a2 0x6dc01283530f7e 0xc319842f02b6) (w 0x86c0b782fc807f 0xdc0c4822f0396 0x62c06582748083 0x10408a87c7037e)))) (q (q (q (w 0xdc34e80bf01b2 0xfc336802f0072 0x2bc00180310c66 0x1fc05c40398006) (w 0x1a01fc2bd05a2 0x5440ac81710a66 0xc017815b0012 0xc01c863310ce)) (q (w 0x148401b803e800f 0x1a72004c037045e 0xbe00186330ffa 0x2406f81ad0455) (w 0x56400c40098006 0x5640048115037e 0x56c0178151021a 0xc0188007006e))) (q (q (w 0x6603e81ba8013 0x6442d81950065 0x51c0ab82c3014a 0x62401b81cb0a2e) (w 0x89a00cc003045e 0x6b40de402f828e 0x1d1411540338006 0x9d414b81970226)) (q (w 0x1fc0178033072a 0x45401a81bf016e 0x39435981190032 0xe430080090cda) (w 0xc00380370c66 0x18cc21788650062 0x51c3ce40078006 0x62428b81ad032a))))) (q (q (q (w 0x2601b822f0082 0x241928207002d 0x74013812d020e 0x4b43f68003000e) (w 0x27404b40098006 0x214c0c980178062 0xf6418586290fae 0xe7404583e109a2)) (q (w 0xfdc060801f035e 0x1794004863107ea 0xc0188007004e 0xfdc06081548033) (w 0xbe00380270012 0xfd40ad835302d5 0xce2004c00902b2 0x6a41d680790a1a))) (q (w 0x169c0c8858f0032 0x5d427d81d90bba 0x18a401787d710a6 0xc400380270012) (w 0x33 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,720660612707876892),(1,193),(3,1245248),(4,11342643288),(5,864791196093284397),(6,77379185447088659706413085),(8,17181819063),(9,140753462026336),(10,9445732883617782431840),(11,3837206523796938424326),(12,10201268252),(13,7084360465156395139117),(14,12080390209),(16,9445723868168969199712),(17,110513066491948),(18,127555495886876),(19,532505),(21,5839069222),(22,70125667494973017616187444),(23,10201268268),(24,102),(26,13423403111),(27,2105440),(29,14362927207),(30,124806716817436),(36,201217540546601),(37,4462605538301712612015060893925404),(40,1153043563887665248),(46,88520954478620),(49,12148056108),(50,102816619495574),(52,56523776059568466541510684),(56,14967038048),(57,918813498284212269),(64,292764215368982534),(66,2251604972042313896654132943765510),(67,783718705347706983),(68,7969961822626344280160),(70,55012618798570880331735084),(74,105565196656704),(76,9445638286581439397932),(79,3800322043399268073478),(86,622636),(91,17181687983),(95,121508921245760),(110,1761376),(115,842270996517191708),(117,864790644525629494),(118,99516071190556),(121,3244108),(127,105565196386349),(128,140751448383532),(129,7084364973703490060352),(133,99517748945029),(135,819754649057902646),(139,900820541056557159),(140,2023607),(147,12148039828),(148,1053962173263970393),(153,114912186630240),(160,102814740275228),(168,2007221),(173,1908905),(174,99515667677212),(180,102816283779100),(181,15570862244),(182,134155586797732),(187,105565197238369),(191,13758931077),(196,1908937),(199,35737819275309),(202,121509792972828),(213,88521357598748),(215,102816485113900),(219,13154721836),(220,801734203301724323),(224,127556838793260),(226,11074297900),(229,140750978678880),(230,4899381254),(231,11342749740),(232,257520544789322773185970798616),(236,3317836),(239,11074052140),(243,12214247469),(250,109962437927015),(259,11879653420),(279,14027399264),(283,1220705),(288,8117288052494147354652),(301,102815814148140),(319,93469495361580),(320,96768030244908),(333,119310501748832),(346,119311441272928),(354,11879456812),(356,10182994570444435292178),(386,131403116462125),(408,792721499642830892),(414,112710814679172),(421,108312768168068),(423,3579010659609152430086),(428,129203489095812),(433,120407396073604),(437,122608030015634),(448,52782934097950),(453,90170557825068),(479,3244077),(480,121510666272865),(487,56631157776457),(504,5906014214),(508,105557411668013),(557,14362542169),(646,60480052191273),(705,3252501),(725,89070240825351),(744,756693807639068712),(770,810737003167514676),(880,1220661),(938,1107988324952621206),(942,3557138473),(943,1351733),(1003,35737148137504),(1014,434205),(1034,11274723373),(1065,35738289020969),(1106,1490951),(1136,13423386765),(1180,57177826205703),(1181,35736879603729),(1185,10201342041),(1187,6980165639)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481023 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x6449d809f002d 0x134c3eb885302ea 0x179401780090c52 0x1e0188007004e) (w 0x1c4a180dd08b5 0x199a004c11d000f 0x6600180070036 0xc200dc319000d)) (q (w 0x7642ee80eb0092 0xc36381af09f6 0x8a40154027800e 0x63c042402b8062) (w 0x5d449c850d0452 0xc415484d3067e 0xc00e8094805f 0xa404682528067))) (q (q (w 0x1c01881cf00a6 0x4cc01b81008053 0x81c0db80330052 0xc0bb402982b6) (w 0x1b1c02e804a8067 0xcc05f869d0fda 0x70201cc0070006 0xc18e403f8312)) (q (w 0xc4c00340298052 0x62409483f08083 0xcf42d5836302d6 0x18143af834b06b2) (w 0x1a416280e68087 0x222022c2fb05be 0x1a6a023c007056a 0x3dc05b80870eaa)))) (q (q (q (w 0xf3c1b7840708be 0xdc350842b0d4e 0xc401a80470232 0x12e0e686ca8093) (w 0x45c3f68045128e 0x124022c0070062 0xcc02181df007e 0x12d201fc0290082)) (q (w 0x440dc84ff043a 0xc417081c504b6 0xdc33384d30d36 0x72a008c0310066) (w 0x10e00380370132 0xfc0e28011008a 0x4601480410066 0x44005c1e70015))) (q (q (w 0x3fc00840338006 0x1c4016403f8006 0x8bc14d818900a2 0x1a9a016c007006e) (w 0xd43508047079e 0x13ec0ba8381005a 0x64154834310a6 0x10440a8031003a)) (q (w 0x44019803f0033 0xc370869c8023 0xce0018094805b 0x81c19887ed00b9) (w 0xc34e83f9000e 0xb401c40338066 0x1d740198011001e 0xc019866d0d3a))))) (q (q (q (q (w 0x6dc0998100805b 0xc00580288067 0x251c032804a8017 0x1401b80330212) (w 0x1c0188043022e 0xdc02180330092 0x74008800f000a 0x2c00c800b005a)) (q (w 0xc36e4005805a 0x3e26980308017 0x1aca008c30d000d 0xc33640198006) (w 0xa600186c6803b 0x1b8a016c0350061 0x2407140338006 0xe60988006806b))) (q (q (w 0x40a01fc1f50061 0xec01840038006 0x10608580068077 0xb22022c29b000d) (w 0x143401840478012 0x12602e80068063 0x1a025c1ab000d 0x240e8404d81da)) (q (w 0x8601080068013 0x1a027c241000d 0x10541fa4007801a 0xeac1b583c1002a) (w 0x1454133804f0002 0x5fc14a804b0a26 0xd2c13f838b0502 0x940b688e106a6)))) (q (q (q (w 0x57409381af0046 0x18c0268151007a 0x6c002400d800a 0xfd41da80ac802b) (w 0x6bc01c80068037 0x10c01686cb0dfe 0x1064213842b006e 0x1e00680050036)) (q (w 0x13416c81690005 0x62001c029000a 0x2c401a400d8022 0x22941a78583021e) (w 0x13ec1fb801f01e6 0x14174842707ea 0x2940394019800e 0x5040ca85210002))) (q (q (w 0xfc2e8822f0042 0x10400384c9001e 0x14026812705b2 0x4c33b40018092) (w 0x160c1978047060a 0x17441df80b10282 0xb64020800705d2 0x6e002804d024e)) (q (w 0x400d82a90011 0x540038019006e 0x54417c81dd0006 0x600282d9009a) (w 0x1ac2004c0150cd5 0x400487d7005e 0x140088003000e 0x1411b80268003)))))) (q (q (w 0xe3a001c015003a 0xd4c0c4822f008a 0x106401583f50016 0x13fc009803b0066) (w 0xc00680370062 0xe00a8005003a 0x17b43348081000d 0x2600a80010006)) (q (w 0xbc4298939002d 0xaa43eb818d0336 0xc0008007001e 0x400880088003) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h33 h42 h46 h56 h58 h60 h62 h64 h92 h94 h95 h106 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R (R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u54 := (R (R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u53 := (R u61 (R u54 (R u37 Z2708 37) 54) 61)
  have u118 := (R u54 Z2753 54)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have good : Claims4 f s2481023 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z895,Z2188,Z3909⟩,⟨(R u7 Z315 7),(R (R Z1128 u94 94) u118 118),Z2463,Z3999⟩,⟨Z512,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R Z2830 u53 53) u56 56) u63 63),Z4107⟩,⟨(R u71 Z736 71),Z1822,Z3390,(R u71 Z736 71)⟩⟩,⟨⟨(R u65 Z63 65),Z919,(R u60 Z2231 60),Z3930⟩,⟨(R u7 Z343 7),Z1182,(R u54 Z2560 54),Z4022⟩,⟨Z548,(R (R u92 Z1444 92) u124 124),(R u120 (R Z2911 u118 118) 120),Z4142⟩,⟨Z776,(R u101 Z1891 101),Z3608,Z776⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z974,(R (R Z2270 u106 106) u124 124),Z3954⟩,⟨Z440,Z1219,Z2643,Z4044⟩,⟨Z631,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z3039 121),Z631⟩,⟨Z800,(R u101 Z1940 101),Z3668,Z800⟩⟩,⟨⟨(R Z269 u5 5),Z1064,Z2389,Z3975⟩,⟨(R u42 Z460 42),(R u121 Z1276 121),Z2677,Z4069⟩,⟨Z689,Z1750,Z3321,Z689⟩,⟨Z866,(R u120 Z2053 120),Z3866,Z866⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z902,Z2217,Z3915⟩,⟨(R u71 Z320 71),(R u7 Z1137 7),Z2470,Z4004⟩,⟨Z522,(R u92 Z1421 92),(R u120 Z2839 120),Z4116⟩,⟨(R Z754 u95 95),(R Z1842 u164 164),Z3427,(R Z754 u95 95)⟩⟩,⟨⟨(R u65 Z68 65),Z926,(R u42 Z2236 42),Z3940⟩,⟨(R u71 Z366 71),Z1193,(R Z2590 u118 118),Z4027⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u121 Z2934 121),(R Z4152 u63 63)⟩,⟨Z780,(R u101 Z1899 101),Z3612,Z780⟩⟩,⟨⟨Z161,(R (R Z992 u28 28) u148 148),(R u101 Z2304 101),Z3961⟩,⟨Z446,(R u120 Z1223 120),Z2647,(R Z4052 u29 29)⟩,⟨Z641,(R (R Z1656 u94 94) u95 95),(R (R Z3259 u95 95) u125 125),Z641⟩,⟨Z804,(R u37 (R u7 Z1971 7) 37),Z3694,Z804⟩⟩,⟨⟨Z287,Z1076,Z2414,Z3982⟩,⟨Z472,Z1288,(R u120 Z2685 120),Z4074⟩,⟨(R Z699 u94 94),(R Z1760 u106 106),Z3327,(R Z699 u94 94)⟩,⟨Z875,(R u120 Z2057 120),Z3897,Z875⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z907,Z2221,Z3920⟩,⟨(R u71 Z330 71),(R u7 Z1148 7),Z2486,Z4010⟩,⟨Z535,(R u92 Z1426 92),(R u120 Z2892 120),Z4120⟩,⟨Z765,Z1866,Z3471,Z765⟩⟩,⟨⟨Z88,Z952,(R u60 Z2240 60),(R Z3944 u29 29)⟩,⟨Z387,(R Z1205 u56 56),Z2594,(R Z4034 u29 29)⟩,⟨(R u92 Z584 92),(R (R Z1499 u95 95) u125 125),(R u121 Z2942 121),(R u92 Z584 92)⟩,⟨Z790,(R u37 Z1906 37),Z3641,Z790⟩⟩,⟨⟨Z180,(R u92 Z1004 92),(R Z2325 u125 125),Z3965⟩,⟨Z452,(R u120 Z1227 120),(R u60 Z2655 60),(R Z4057 u29 29)⟩,⟨Z652,(R u101 (R u65 Z1704 65) 101),(R u120 Z3298 120),Z652⟩,⟨(R (R (R Z833 u25 25) u49 49) u145 145),(R u101 (R u71 Z1997 71) 101),Z3756,(R (R (R Z833 u25 25) u49 49) u145 145)⟩⟩,⟨⟨(R Z295 u69 69),Z1103,Z2427,Z3987⟩,⟨Z483,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2697 u124 124),Z4088⟩,⟨(R Z704 u94 94),(R Z1787 u33 33),Z3359,(R Z704 u94 94)⟩,⟨Z879,(R u121 Z2109 121),Z3901,Z879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z911,(R u60 (R u42 Z2226 42) 60),Z3926⟩,⟨(R u7 Z339 7),(R u71 Z1165 71),(R u121 Z2523 121),Z4017⟩,⟨Z543,(R u92 Z1434 92),(R u120 (R Z2907 u118 118) 120),(R Z4130 u63 63)⟩,⟨Z771,(R u37 Z1873 37),Z3525,Z771⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z964,Z2254,Z3949⟩,⟨(R u65 Z421 65),(R u120 Z1212 120),(R (R Z2619 u59 59) u179 179),Z4039⟩,⟨Z594,(R (R Z1579 u29 29) u63 63),(R u121 Z2981 121),Z594⟩,⟨Z796,(R u101 Z1933 101),Z3661,Z796⟩⟩,⟨⟨Z185,Z1051,(R (R Z2378 u106 106) u126 126),Z3970⟩,⟨(R u42 Z456 42),(R u121 Z1268 121),(R u60 Z2662 60),(R (R Z4064 u29 29) u63 63)⟩,⟨Z680,(R u42 Z1727 42),(R (R Z3313 u124 124) u126 126),Z680⟩,⟨(R u65 Z856 65),Z2029,Z3821,(R u65 Z856 65)⟩⟩,⟨⟨(R u7 Z305 7),(R Z1123 u94 94),(R (R (R Z2456 u46 46) u64 64) u176 176),Z3992⟩,⟨Z494,(R Z1339 u94 94),(R u62 (R u54 Z2771 54) 62),(R Z4102 u63 63)⟩,⟨(R u7 Z719 7),Z1813,Z3384,(R u7 Z719 7)⟩,⟨Z884,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z3905,Z884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z897,(R (R (R Z2191 u41 41) u59 59) u171 171),Z3910⟩,⟨(R u7 Z316 7),Z1129,Z2464,Z4000⟩,⟨Z514,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R u120 Z2833 120),Z4108⟩,⟨(R u71 Z740 71),Z1831,Z3415,(R u71 Z740 71)⟩⟩,⟨⟨(R u65 Z64 65),Z921,Z2232,(R Z3937 u63 63)⟩,⟨(R u7 Z344 7),Z1183,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4023⟩,⟨Z551,(R (R u92 Z1445 92) u124 124),(R u121 Z2930 121),(R Z4146 u63 63)⟩,⟨Z777,(R u101 Z1892 101),Z3609,Z777⟩⟩,⟨⟨Z141,Z976,(R (R Z2272 u106 106) u124 124),Z3955⟩,⟨Z441,Z1220,Z2644,Z4045⟩,⟨Z632,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z3040 121),Z632⟩,⟨Z801,(R Z1957 u118 118),Z3670,Z801⟩⟩,⟨⟨(R Z270 u5 5),Z1067,(R (R Z2406 u45 45) u63 63),(R Z3979 u63 63)⟩,⟨Z461,(R u121 Z1277 121),(R u120 Z2679 120),Z4071⟩,⟨Z691,Z1751,Z3322,Z691⟩,⟨Z868,(R u120 Z2054 120),Z3868,Z868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z903,Z2218,Z3916⟩,⟨(R u71 Z321 71),(R u7 Z1139 7),Z2482,Z4005⟩,⟨Z523,(R u92 Z1422 92),(R u120 Z2841 120),Z4117⟩,⟨Z758,(R Z1843 u164 164),Z3430,Z758⟩⟩,⟨⟨(R u65 Z69 65),Z942,(R u60 (R u42 Z2237 42) 60),Z3941⟩,⟨(R u71 Z368 71),Z1194,Z2591,Z4028⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u121 Z2936 121),Z4153⟩,⟨Z785,(R u101 Z1901 101),Z3613,Z785⟩⟩,⟨⟨Z163,(R (R Z994 u28 28) u148 148),(R u101 Z2307 101),Z3962⟩,⟨(R u42 Z447 42),(R u120 Z1224 120),(R u60 Z2649 60),(R Z4053 u29 29)⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),(R (R Z3260 u95 95) u125 125),Z644⟩,⟨Z808,(R u37 (R u7 Z1973 7) 37),Z3696,Z808⟩⟩,⟨⟨Z288,(R u54 Z1080 54),Z2415,(R Z3983 u29 29)⟩,⟨Z477,(R (R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58) u154 154),(R u120 Z2686 120),(R Z4078 u63 63)⟩,⟨(R Z701 u94 94),(R Z1763 u106 106),Z3328,(R Z701 u94 94)⟩,⟨Z876,Z2059,Z3898,Z876⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z908,Z2222,Z3923⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1149 7),Z2487,Z4011⟩,⟨Z538,(R u92 Z1428 92),(R u120 Z2903 120),Z4121⟩,⟨Z768,Z1867,Z3488,Z768⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z954,Z2241,Z3945⟩,⟨(R u1 Z389 1),(R Z1206 u56 56),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4035⟩,⟨(R u92 Z586 92),Z1558,(R u121 Z2943 121),(R u92 Z586 92)⟩,⟨Z791,(R u54 (R u37 Z1908 37) 54),Z3644,Z791⟩⟩,⟨⟨Z181,Z1019,Z2359,Z3967⟩,⟨(R u42 Z453 42),(R u120 Z1228 120),(R u60 Z2656 60),(R Z4058 u29 29)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z1712,(R u120 Z3299 120),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z3757,(R u65 Z840 65)⟩⟩,⟨⟨(R Z296 u69 69),Z1105,Z2430,Z3988⟩,⟨(R Z488 u106 106),(R u92 Z1317 92),(R u101 Z2742 101),Z4090⟩,⟨(R u7 Z710 7),(R Z1788 u33 33),Z3372,(R u7 Z710 7)⟩,⟨Z880,(R Z2112 u106 106),Z3902,Z880⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z914,(R u42 Z2227 42),Z3927⟩,⟨(R u7 Z340 7),(R u71 Z1167 71),(R u121 Z2525 121),(R Z4018 u29 29)⟩,⟨Z544,(R u92 Z1437 92),(R u120 (R Z2908 u118 118) 120),(R Z4131 u63 63)⟩,⟨Z772,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),Z3545,Z772⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z966,Z2256,Z3950⟩,⟨(R u65 Z424 65),Z1213,(R (R (R Z2620 u49 49) u59 59) u179 179),Z4040⟩,⟨(R (R (R Z623 u5 5) u29 29) u45 45),Z1606,(R u121 Z3036 121),(R (R (R Z623 u5 5) u29 29) u45 45)⟩,⟨Z797,(R u101 Z1935 101),Z3663,Z797⟩⟩,⟨⟨Z186,Z1054,(R (R Z2380 u106 106) u126 126),Z3972⟩,⟨Z457,(R u121 Z1270 121),(R u60 Z2667 60),Z4066⟩,⟨Z682,(R u42 Z1729 42),Z3317,Z682⟩,⟨Z859,(R Z2034 u56 56),Z3823,Z859⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1124 u94 94) u118 118),(R (R (R Z2458 u46 46) u64 64) u176 176),Z3993⟩,⟨Z496,Z1341,(R u62 (R u54 Z2773 54) 62),Z4103⟩,⟨(R u7 Z722 7),Z1814,Z3385,(R u7 Z722 7)⟩,⟨Z887,(R (R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58) u170 170),Z3906,Z887⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z899,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3912⟩,⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1132 7),Z2465,(R Z4001 u29 29)⟩,⟨Z515,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2834 120),Z4109⟩,⟨(R u71 Z742 71),Z1834,Z3417,(R u71 Z742 71)⟩⟩,⟨⟨(R u65 Z65 65),Z922,(R u42 Z2234 42),(R Z3938 u63 63)⟩,⟨(R u71 Z363 71),Z1184,(R Z2588 u118 118),Z4024⟩,⟨Z557,(R (R u92 Z1446 92) u124 124),(R u121 Z2932 121),Z4147⟩,⟨Z778,(R u101 Z1895 101),Z3610,Z778⟩⟩,⟨⟨Z155,Z982,(R (R Z2273 u106 106) u124 124),(R Z3959 u63 63)⟩,⟨Z443,(R u120 Z1221 120),Z2645,(R Z4049 u63 63)⟩,⟨Z635,(R u92 Z1649 92),(R u121 Z3041 121),Z635⟩,⟨Z802,Z1958,Z3689,Z802⟩⟩,⟨⟨Z284,(R Z1072 u69 69),(R (R Z2408 u45 45) u63 63),Z3980⟩,⟨Z467,(R u121 Z1279 121),(R u120 Z2680 120),Z4072⟩,⟨Z693,Z1754,Z3323,Z693⟩,⟨Z869,Z2055,Z3895,Z869⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z905,Z2219,Z3918⟩,⟨(R u71 Z327 71),(R u7 Z1143 7),Z2484,Z4007⟩,⟨Z526,(R u92 Z1423 92),Z2843,Z4118⟩,⟨Z761,Z1845,Z3449,Z761⟩⟩,⟨⟨(R u65 Z71 65),Z944,(R u42 Z2238 42),Z3942⟩,⟨(R u71 Z370 71),Z1196,(R Z2592 u118 118),Z4029⟩,⟨(R (R Z572 u28 28) u140 140),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u121 Z2937 121),(R Z4157 u63 63)⟩,⟨Z787,(R u101 (R Z1904 u69 69) 101),Z3632,Z787⟩⟩,⟨⟨Z164,(R (R Z995 u28 28) u148 148),(R u101 Z2311 101),Z3963⟩,⟨(R u42 Z450 42),Z1225,Z2650,(R Z4054 u29 29)⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z3261 u95 95) u125 125),(R Z647 u69 69)⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z3752,Z811⟩⟩,⟨⟨Z290,(R u54 Z1089 54),Z2418,Z3984⟩,⟨Z478,(R (R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58) u154 154),Z2689,Z4080⟩,⟨(R Z702 u94 94),Z1765,Z3352,(R Z702 u94 94)⟩,⟨Z877,(R u121 Z2102 121),Z3899,Z877⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z909,Z2223,Z3924⟩,⟨Z334,(R u71 Z1158 71),(R u121 Z2516 121),Z4012⟩,⟨Z540,(R u92 Z1431 92),(R u120 Z2904 120),Z4122⟩,⟨Z769,Z1868,Z3505,Z769⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z958,(R u60 Z2242 60),Z3947⟩,⟨(R (R (R Z410 u25 25) u41 41) u137 137),Z1209,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4037⟩,⟨(R u92 Z588 92),Z1559,(R u121 Z2944 121),(R u92 Z588 92)⟩,⟨Z794,(R u54 (R u37 Z1911 37) 54),Z3645,Z794⟩⟩,⟨⟨Z182,Z1023,Z2370,Z3968⟩,⟨Z454,Z1229,Z2657,(R Z4059 u29 29)⟩,⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R u42 Z1723 42),Z3300,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),Z3810,(R u65 Z843 65)⟩⟩,⟨⟨(R u7 Z303 7),Z1108,Z2432,Z3989⟩,⟨(R Z490 u106 106),(R u92 Z1328 92),(R (R Z2748 u118 118) u125 125),Z4092⟩,⟨(R u7 Z713 7),(R Z1791 u33 33),Z3380,(R u7 Z713 7)⟩,⟨Z881,(R (R (R (R u42 (R Z2138 u41 41) 42) u46 46) u58 58) u170 170),Z3903,Z881⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z917,(R u60 Z2229 60),Z3928⟩,⟨(R u7 Z341 7),(R u71 Z1171 71),(R u121 Z2529 121),Z4019⟩,⟨Z546,(R (R u92 Z1442 92) u124 124),(R u120 (R Z2909 u118 118) 120),Z4140⟩,⟨Z774,(R u101 Z1889 101),Z3546,Z774⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z969,Z2258,Z3952⟩,⟨(R u65 Z431 65),(R u120 Z1215 120),Z2641,Z4042⟩,⟨Z626,Z1614,(R u121 Z3037 121),Z626⟩,⟨Z798,(R u101 Z1936 101),Z3665,Z798⟩⟩,⟨⟨Z187,Z1058,(R (R Z2381 u106 106) u126 126),Z3973⟩,⟨(R u42 Z458 42),(R u121 Z1271 121),(R u120 Z2674 120),Z4067⟩,⟨Z685,(R u42 Z1732 42),Z3318,Z685⟩,⟨Z864,(R u120 Z2049 120),Z3824,Z864⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z1126 u94 94) u118 118),(R (R Z2460 u64 64) u176 176),Z3994⟩,⟨Z499,Z1358,(R (R u54 (R Z2776 u53 53) 54) u56 56),Z4104⟩,⟨(R u7 Z725 7),Z1817,Z3386,(R u7 Z725 7)⟩,⟨Z891,(R (R (R (R u42 Z2143 42) u46 46) u58 58) u170 170),(R Z3907 u29 29),Z891⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z901,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3914⟩,⟨(R u71 Z319 71),(R u7 Z1135 7),Z2467,Z4002⟩,⟨Z520,(R Z1393 u95 95),(R u120 Z2837 120),(R Z4113 u63 63)⟩,⟨(R u71 Z746 71),(R Z1839 u164 164),Z3424,(R u71 Z746 71)⟩⟩,⟨⟨(R u65 Z66 65),Z924,(R u60 (R u42 Z2235 42) 60),Z3939⟩,⟨(R u71 Z364 71),Z1187,(R Z2589 u118 118),Z4026⟩,⟨(R (R Z569 u28 28) u140 140),Z1490,(R u121 Z2933 121),Z4148⟩,⟨Z779,(R u101 Z1898 101),Z3611,Z779⟩⟩,⟨⟨Z158,(R (R Z991 u28 28) u148 148),(R (R Z2275 u106 106) u124 124),Z3960⟩,⟨(R u42 Z444 42),Z1222,Z2646,(R Z4050 u29 29)⟩,⟨Z637,(R u92 Z1651 92),(R Z3258 u125 125),Z637⟩,⟨Z803,(R u37 (R u7 Z1962 7) 37),Z3690,Z803⟩⟩,⟨⟨Z285,(R Z1075 u69 69),Z2411,Z3981⟩,⟨Z469,(R u121 Z1280 121),Z2683,Z4073⟩,⟨Z696,Z1757,Z3324,Z696⟩,⟨Z873,(R u120 Z2056 120),Z3896,Z873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z906,Z2220,Z3919⟩,⟨(R u71 Z328 71),(R u7 Z1146 7),Z2485,Z4009⟩,⟨Z529,(R u92 Z1425 92),Z2850,Z4119⟩,⟨Z764,Z1865,Z3469,Z764⟩⟩,⟨⟨Z87,Z947,(R u60 (R u42 Z2239 42) 60),Z3943⟩,⟨Z386,Z1199,(R Z2593 u118 118),(R Z4033 u63 63)⟩,⟨(R u92 Z580 92),(R (R Z1498 u94 94) u125 125),(R u121 Z2938 121),(R Z4161 u63 63)⟩,⟨Z788,Z1905,Z3635,Z788⟩⟩,⟨⟨Z178,(R (R Z996 u28 28) u148 148),(R u101 Z2317 101),(R Z3964 u29 29)⟩,⟨Z451,(R u120 Z1226 120),Z2651,(R Z4055 u29 29)⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1703 65) 101),(R (R Z3263 u95 95) u125 125),(R Z651 u69 69)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z3754,(R u1 Z814 1)⟩⟩,⟨⟨Z293,(R (R Z1097 u30 30) u150 150),Z2420,Z3986⟩,⟨Z480,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R u120 Z2692 120),Z4083⟩,⟨(R Z703 u94 94),Z1773,Z3353,(R Z703 u94 94)⟩,⟨Z878,(R u121 Z2106 121),Z3900,Z878⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z910,(R u42 Z2225 42),Z3925⟩,⟨(R u7 Z336 7),(R u71 Z1161 71),(R u121 Z2519 121),(R Z4016 u63 63)⟩,⟨Z541,(R u92 Z1432 92),(R u120 (R Z2906 u118 118) 120),Z4123⟩,⟨Z770,Z1869,Z3524,Z770⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z961,(R u60 Z2243 60),Z3948⟩,⟨(R u65 Z418 65),Z1210,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4038⟩,⟨(R u92 Z592 92),(R (R Z1577 u29 29) u63 63),(R (R u121 Z2945 121) u125 125),(R u92 Z592 92)⟩,⟨Z795,(R u101 Z1932 101),Z3651,Z795⟩⟩,⟨⟨Z183,(R (R (R Z1047 u5 5) u29 29) u53 53),(R (R Z2376 u106 106) u126 126),Z3969⟩,⟨(R u42 Z455 42),(R u121 Z1265 121),(R u60 Z2661 60),(R Z4060 u29 29)⟩,⟨Z679,(R u42 Z1726 42),(R u120 Z3310 120),Z679⟩,⟨(R u65 Z849 65),Z2011,Z3820,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 Z304 7),Z1114,Z2435,Z3991⟩,⟨Z493,(R u92 Z1330 92),(R u62 (R u54 Z2770 54) 62),Z4094⟩,⟨(R u7 Z714 7),Z1799,Z3382,(R u7 Z714 7)⟩,⟨Z882,(R (R (R (R u42 (R Z2140 u41 41) 42) u46 46) u58 58) u170 170),Z3904,Z882⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z918,Z2230,Z3929⟩,⟨(R u7 Z342 7),(R u71 Z1174 71),Z2541,Z4021⟩,⟨Z547,(R (R u92 Z1443 92) u124 124),(R u120 Z2910 120),Z4141⟩,⟨Z775,(R u101 Z1890 101),Z3550,Z775⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z970,Z2267,Z3953⟩,⟨Z436,(R u120 Z1217 120),Z2642,Z4043⟩,⟨Z628,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z3038 121),Z628⟩,⟨Z799,(R u101 Z1938 101),Z3666,Z799⟩⟩,⟨⟨Z247,Z1060,Z2382,Z3974⟩,⟨(R u42 Z459 42),(R u121 Z1274 121),Z2676,Z4068⟩,⟨Z687,(R Z1735 u33 33),Z3319,Z687⟩,⟨Z865,(R u120 Z2051 120),Z3854,Z865⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z1127 u94 94) u118 118),(R (R (R Z2461 u46 46) u64 64) u176 176),(R Z3998 u63 63)⟩,⟨Z503,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2806,Z4106⟩,⟨(R u71 Z733 71),Z1818,Z3388,(R u71 Z733 71)⟩,⟨Z894,Z2170,(R Z3908 u29 29),Z894⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
