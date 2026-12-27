import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2294913 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 132506252353741) (lf 138548935098396) (lf 1161947396767268868)) (node (lf 963857191877664902) (lf 139103322218653) (lf 138552693194836) (lf 963857191877664902)) (node (lf 126455045701766) (lf 140203773485287) (lf 126455045701766) (lf 126455045701766)) (node (lf 1135012671898615964) (lf 3178833) (lf 1135012671898615964) (lf 1135012671898615964))) (node (node (lf 40133852274697) (lf 14765695124) (lf 13893058618) (lf 40133852274697)) (node (lf 414348759850500116) (lf 1843297) (lf 139653412798566) (lf 414348759850500116)) (node (lf 385063) (lf 16712007896) (lf 385063) (lf 385063)) (node (lf 106115490054320) (lf 12483354682) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 927837191354318982) (lf 123709622493385) (lf 16644571200) (lf 927837191354318982)) (node (lf 35736342732825) (lf 1892515) (lf 35736342732825) (lf 35736342732825)) (node (lf 62126769446929) (lf 2072764) (lf 62126769446929) (lf 62126769446929)) (node (lf 1646665) (lf 16107233392) (lf 1646665) (lf 1646665))) (node (node (lf 1946329107) (lf 68725987057755) (lf 15034081376) (lf 1946329107)) (node (lf 106113677893777) (lf 8389533803) (lf 106113677893777) (lf 106113677893777)) (node (lf 67074169061402) (lf 3162383) (lf 67074169061402) (lf 67074169061402)) (node (lf 1695823) (lf 126454038577176) (lf 1695823) (lf 1695823)))) (node (node (node (lf 106501) (lf 8855446076609906966672) (lf 109962706092076) (lf 106501)) (node (lf 17593863946248) (lf 139103053652125) (lf 131955757547606) (lf 17593863946248)) (node (lf 32438613270563) (lf 1974385) (lf 32438613270563) (lf 32438613270563)) (node (lf 532527) (lf 3342687) (lf 532527) (lf 532527))) (node (node (lf 83572548509830) (lf 51682885648406) (lf 126456320278586) (lf 83572548509830)) (node (lf 2214846487) (lf 53332488618016) (lf 16913465468) (lf 2214846487)) (node (lf 1071953480082866342) (lf 136904768684216) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 869298094524989600) (lf 1695751) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 3288473609) (lf 136903762026649) (lf 116561655005256) (lf 3288473609)) (node (lf 35736342700049) (lf 6912786470) (lf 35736342700049) (lf 35736342700049)) (node (lf 132504104607919) (lf 69827176546398) (lf 132504104607919) (lf 132504104607919)) (node (lf 43985364631560) (lf 16912539772) (lf 43985364631560) (lf 43985364631560))) (node (node (lf 5704458261) (lf 68725987057749) (lf 16107823216) (lf 5704458261)) (node (lf 123708011454617) (lf 1024113) (lf 123708011454617) (lf 123708011454617)) (node (lf 103366643761306) (lf 3293455) (lf 103366643761306) (lf 103366643761306)) (node (lf 909391) (lf 139648178307096) (lf 909391) (lf 909391)))) (node (node (node (lf 581639) (lf 6107619411) (lf 123156845821996) (lf 581639)) (node (lf 7969822190145161576584) (lf 105785658223678075989245982) (lf 126458870415456) (lf 7969822190145161576584)) (node (lf 1053937981860438178) (lf 132507124957392) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 483359) (lf 3252619) (lf 483359) (lf 483359))) (node (node (lf 95118293082253) (lf 122060287959190) (lf 139650460008506) (lf 95118293082253)) (node (lf 10805829783) (lf 123710025179297) (lf 10805829783) (lf 10805829783)) (node (lf 62126769446959) (lf 8389615707) (lf 62126769446959) (lf 62126769446959)) (node (lf 178126521434116) (lf 14228185172) (lf 178126521434116) (lf 178126521434116))) (node (node (lf 11879456905) (lf 136903761928345) (lf 131954818023496) (lf 11879456905)) (node (lf 87046200935750735069642768) (lf 136905372803303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 132504104607889) (lf 17114710238) (lf 132504104607889) (lf 132504104607889)) (node (lf 1044953874296258696) (lf 94568200896536) (lf 1044953874296258696) (lf 1044953874296258696))) (node (node (lf 10470228117) (lf 139103322218715) (lf 16913129596) (lf 10470228117)) (node (lf 1351842) (lf 1957999) (lf 1351842) (lf 1351842)) (node (lf 139101174472891) (lf 3309873) (lf 139101174472891) (lf 139101174472891)) (node (lf 1958095) (lf 109961632350236) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1630343) (lf 14765719765) (lf 138550008840236) (lf 1630343)) (node (lf 10404368998033204142098) (lf 140202699579551) (lf 139653010145376) (lf 10404368998033204142098)) (node (lf 846773498580123788) (lf 132506722107568) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1040415) (lf 10469212167) (lf 1040415) (lf 1040415))) (node (node (lf 1302663) (lf 123709622509769) (lf 117660629778496) (lf 1302663)) (node (lf 1318945) (lf 1013431976714698912) (lf 1318945) (lf 1318945)) (node (lf 62126769446957) (lf 8255135803) (lf 62126769446957) (lf 62126769446957)) (node (lf 12027736546106405347334) (lf 15033491552) (lf 12027736546106405347334) (lf 12027736546106405347334))) (node (node (lf 369309464572100627) (lf 14967070875) (lf 14228774996) (lf 369309464572100627)) (node (lf 106113677910169) (lf 131957033582792) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 3252619) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794253) (lf 13892780056) (lf 1794253) (lf 1794253))) (node (node (lf 2080579607) (lf 123709890928845) (lf 123159530176596) (lf 2080579607)) (node (lf 385063) (lf 140203907735787) (lf 385063) (lf 385063)) (node (lf 106115557073053) (lf 3342663) (lf 106115557073053) (lf 106115557073053)) (node (lf 12396644407632502259728) (lf 123155772080156) (lf 12396644407632502259728) (lf 12396644407632502259728))))) (node (node (node (node (lf 1335431) (lf 132506252353737) (lf 139648446742556) (lf 1335431)) (node (lf 1253401) (lf 139103053717709) (lf 139652204838996) (lf 1253401)) (node (lf 393254) (lf 140203773452463) (lf 393254) (lf 393254)) (node (lf 532539) (lf 3342673) (lf 532539) (lf 532539))) (node (node (lf 4899086345) (lf 1761367) (lf 116560715481146) (lf 4899086345)) (node (lf 414348759850450956) (lf 53332690051105) (lf 16644964464) (lf 414348759850450956)) (node (lf 909359) (lf 16712007864) (lf 909359) (lf 909359)) (node (lf 106115490054304) (lf 12886007872) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 1187857) (lf 136904298930389) (lf 138551351017536) (lf 1187857)) (node (lf 53328528777241) (lf 1892455) (lf 53328528777241) (lf 53328528777241)) (node (lf 91882494649641645491191824) (lf 16980345020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 4899528713) (lf 2031623) (lf 4899528713) (lf 4899528713))) (node (node (lf 1946361877) (lf 68725718605909) (lf 15435874383) (lf 1946361877)) (node (lf 123708011454621) (lf 1024107) (lf 123708011454621) (lf 123708011454621)) (node (lf 12617998506) (lf 3211535) (lf 12617998506) (lf 12617998506)) (node (lf 663631) (lf 131951596797976) (lf 663631) (lf 663631)))) (node (node (node (lf 73735) (lf 5839167571) (lf 13892943916) (lf 73735)) (node (lf 17593863929864) (lf 1826911) (lf 16644751446) (lf 17593863929864)) (node (lf 102816082665643) (lf 7584210993) (lf 102816082665643) (lf 102816082665643)) (node (lf 532511) (lf 3285391) (lf 532511) (lf 532511))) (node (node (lf 109960827576454) (lf 47834259308566) (lf 131953878499386) (lf 109960827576454)) (node (lf 270367) (lf 123710025212113) (lf 17047683198) (lf 270367)) (node (lf 1450033) (lf 136904768684216) (lf 1450033) (lf 1450033)) (node (lf 696393) (lf 1105999) (lf 696393) (lf 696393))) (node (node (lf 3288604689) (lf 136904298930377) (lf 117661166649416) (lf 3288604689)) (node (lf 53328528744465) (lf 60480052314150) (lf 53328528744465) (lf 53328528744465)) (node (lf 106114751766673) (lf 17114710238) (lf 106114751766673) (lf 106114751766673)) (node (lf 1044953874766045382) (lf 17046683655) (lf 1044953874766045382) (lf 1044953874766045382))) (node (node (lf 1946329093) (lf 53332555767837) (lf 2031695) (lf 1946329093)) (node (lf 123708011454609) (lf 925741) (lf 123708011454609) (lf 123708011454609)) (node (lf 12550750362) (lf 3326223) (lf 12550750362) (lf 12550750362)) (node (lf 1712335) (lf 94568469331996) (lf 1712335) (lf 1712335)))) (node (node (node (lf 1122439) (lf 6107586579) (lf 126455380754476) (lf 1122439)) (node (lf 32437673631771) (lf 140202833862875) (lf 131956428636256) (lf 32437673631771)) (node (lf 1417261) (lf 132507124957360) (lf 1417261) (lf 1417261)) (node (lf 1040443) (lf 3187075) (lf 1040443) (lf 1040443))) (node (node (lf 9961593105864873607174) (lf 118761685827734) (lf 109964048269376) (lf 9961593105864873607174)) (node (lf 14966595743) (lf 123710025113761) (lf 14966595743) (lf 14966595743)) (node (lf 4362477613) (lf 8389615675) (lf 4362477613) (lf 4362477613)) (node (lf 1630279) (lf 14362001415) (lf 1630279) (lf 1630279))) (node (node (lf 14026940553) (lf 8265118743802991411352) (lf 16644636744) (lf 14026940553)) (node (lf 87046201075363972919820304) (lf 132506789404873) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1080969475564880016) (lf 17114710238) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8560262142083443769480) (lf 102264782405656) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1237015) (lf 139103053766869) (lf 17046683727) (lf 1237015)) (node (lf 1368103) (lf 69826572574823) (lf 1368103) (lf 1368103)) (node (lf 103916399599773) (lf 3277119) (lf 103916399599773) (lf 103916399599773)) (node (lf 1712209) (lf 13892812828) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1677795333) (lf 120960776315028) (lf 139649520484396) (lf 1677795333)) (node (lf 10404369013426501148690) (lf 8265145767599913156766) (lf 131956831289446) (lf 10404369013426501148690)) (node (lf 3288719399) (lf 1007699) (lf 3288719399) (lf 3288719399)) (node (lf 11732696719620588290078) (lf 10470088732) (lf 11732696719620588290078) (lf 11732696719620588290078))) (node (node (lf 1433735) (lf 136904298930391) (lf 123158187999296) (lf 1433735)) (node (lf 18144022470681) (lf 1013431976446263456) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362477585) (lf 2072701) (lf 4362477585) (lf 4362477585)) (node (lf 963883583378350214) (lf 15435874311) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 1220629) (lf 122060556427418) (lf 14362001487) (lf 1220629)) (node (lf 123705863954585) (lf 136355080093896) (lf 123705863954585) (lf 123705863954585)) (node (lf 12886417560) (lf 3350935) (lf 12886417560) (lf 12886417560)) (node (lf 1925325) (lf 116558433779736) (lf 1925325) (lf 1925325))) (node (node (lf 47830836387863) (lf 139103322218709) (lf 126458065109076) (lf 47830836387863)) (node (lf 6912598055) (lf 140203907735783) (lf 6912598055) (lf 6912598055)) (node (lf 139101174472877) (lf 3195211) (lf 139101174472877) (lf 139101174472877)) (node (lf 12396716465226540187664) (lf 126454307012636) (lf 12396716465226540187664) (lf 12396716465226540187664))))) (node (node (node (node (lf 1327238) (lf 132506252353681) (lf 102266124582956) (lf 1327238)) (node (lf 17593863946260) (lf 121510330736797) (lf 123159664394326) (lf 17593863946260)) (node (lf 311304) (lf 8855513644349823500462) (lf 311304) (lf 311304)) (node (lf 4362559535) (lf 3211615) (lf 4362559535) (lf 4362559535))) (node (node (lf 4899151881) (lf 47834326425623) (lf 117660227125306) (lf 4899151881)) (node (lf 88521223397517) (lf 53332622934048) (lf 138554572243056) (lf 88521223397517)) (node (lf 16040468655) (lf 16711876792) (lf 16040468655) (lf 16040468655)) (node (lf 106115489988768) (lf 13422362631) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1140957193) (lf 123709622493337) (lf 139650862661696) (lf 1140957193)) (node (lf 35736342732817) (lf 7382818886) (lf 35736342732817) (lf 35736342732817)) (node (lf 106114751783085) (lf 2089087) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535120453641) (lf 2031751) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 46731190542357) (lf 51133398294557) (lf 15436734566) (lf 46731190542357)) (node (lf 106113677861009) (lf 876589) (lf 106113677861009) (lf 106113677861009)) (node (lf 12617998490) (lf 3244303) (lf 12617998490) (lf 12617998490)) (node (lf 647239) (lf 16644243480) (lf 647239) (lf 647239)))) (node (node (node (lf 188423) (lf 6107603027) (lf 116559775957036) (lf 188423)) (node (lf 88520954929301) (lf 69825498701911) (lf 138552827412566) (lf 88520954929301)) (node (lf 102815948431523) (lf 62129789599792) (lf 102815948431523) (lf 102815948431523)) (node (lf 1040449) (lf 3309935) (lf 1040449) (lf 1040449))) (node (node (lf 109961364447366) (lf 51682885550102) (lf 16644522042) (lf 109961364447366)) (node (lf 253979) (lf 123710025212065) (lf 139654889193596) (lf 253979)) (node (lf 4362477615) (lf 8523849851) (lf 4362477615) (lf 4362477615)) (node (lf 598021) (lf 1695879) (lf 598021) (lf 598021))) (node (node (lf 5436219409) (lf 123709622395033) (lf 123158724870216) (lf 5436219409)) (node (lf 53330676293657) (lf 131407277777095) (lf 53330676293657) (lf 53330676293657)) (node (lf 132504104607917) (lf 2089198) (lf 132504104607917) (lf 132504104607917)) (node (lf 972891882211819656) (lf 17046757502) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 5704491029) (lf 68725987057693) (lf 2031823) (lf 5704491029)) (node (lf 2818883619) (lf 8389533741) (lf 2818883619) (lf 2818883619)) (node (lf 106115557187757) (lf 3195163) (lf 106115557187757) (lf 106115557187757)) (node (lf 1695943) (lf 102265050841116) (lf 1695943) (lf 1695943)))) (node (node (node (lf 1237127) (lf 1744981) (lf 131952938975276) (lf 1237127)) (node (lf 32437539397651) (lf 140202833862871) (lf 16644833376) (lf 32437539397651)) (node (lf 97318390292621) (lf 132507124760752) (lf 97318390292621) (lf 97318390292621)) (node (lf 8523309103) (lf 3219847) (lf 8523309103) (lf 8523309103))) (node (node (lf 1187975) (lf 123709622509781) (lf 13893107776) (lf 1187975)) (node (lf 14966579355) (lf 1013431976714764496) (lf 14966579355) (lf 14966579355)) (node (lf 3288702993) (lf 8523833403) (lf 3288702993) (lf 3288702993)) (node (lf 56630687899719) (lf 14362402902) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 11879587985) (lf 1794139) (lf 138551887888456) (lf 11879587985)) (node (lf 106113677910173) (lf 136904835915977) (lf 106113677910173) (lf 106113677910173)) (node (lf 319511) (lf 3195139) (lf 319511) (lf 319511)) (node (lf 1044953874766045320) (lf 105563317338136) (lf 1044953874766045320) (lf 1044953874766045320))) (node (node (lf 1677910035) (lf 121510733455517) (lf 17047347326) (lf 1677910035)) (node (lf 319523) (lf 110621361578709332567638062) (lf 319523) (lf 319523)) (node (lf 139100906021037) (lf 3227973) (lf 139100906021037) (lf 139100906021037)) (node (lf 62128917192777) (lf 116558702215196) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 4899020805) (lf 120960776315028) (lf 105565599039546) (lf 4899020805)) (node (lf 102815008792731) (lf 9371954918371161129118) (lf 16644882534) (lf 102815008792731)) (node (lf 401455) (lf 999506) (lf 401455) (lf 401455)) (node (lf 1581121) (lf 11543085063) (lf 1581121) (lf 1581121))) (node (node (lf 1433759) (lf 136903762043081) (lf 126456722931776) (lf 1433759)) (node (lf 53328528793625) (lf 1013430876934635680) (lf 53328528793625) (lf 53328528793625)) (node (lf 7583834161) (lf 8389607516) (lf 7583834161) (lf 7583834161)) (node (lf 1035941177416278150) (lf 15436144742) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 1677893651) (lf 1810525) (lf 14362992726) (lf 1677893651)) (node (lf 123708011454623) (lf 876587) (lf 123708011454623) (lf 123708011454623)) (node (lf 16644513944) (lf 3227913) (lf 16644513944) (lf 16644513944)) (node (lf 128657491869900) (lf 117657945423896) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 5838675991) (lf 123709890928797) (lf 131955623329876) (lf 5838675991)) (node (lf 843815) (lf 132507192058031) (lf 843815) (lf 843815)) (node (lf 139101174472861) (lf 3244363) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709085556937) (lf 131951865233436) (lf 123709085556937) (lf 123709085556937))))) (node (node (node (node (lf 73733) (lf 8855378520966094717072) (lf 105564659515436) (lf 73733)) (node (lf 13745371906056) (lf 139103053717661) (lf 126458199326806) (lf 13745371906056)) (node (lf 393224) (lf 9372022478413690945710) (lf 393224) (lf 393224)) (node (lf 4362559519) (lf 3318163) (lf 4362559519) (lf 4362559519))) (node (node (lf 79791760533807327459983364) (lf 51682885648454) (lf 123157785346106) (lf 79791760533807327459983364)) (node (lf 8117414157133615939724) (lf 53332622835744) (lf 139654083887216) (lf 8117414157133615939724)) (node (lf 16040452267) (lf 136904768684216) (lf 16040452267) (lf 16040452267)) (node (lf 106115221553312) (lf 13422878792) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 2214731785) (lf 136903762026697) (lf 13893173320) (lf 2214731785)) (node (lf 53330676293661) (lf 7382818854) (lf 53330676293661) (lf 53330676293661)) (node (lf 132503030849709) (lf 8523833455) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436416009) (lf 16912449543) (lf 5436416009) (lf 5436416009))) (node (node (lf 1677893637) (lf 68725718605853) (lf 16107044943) (lf 1677893637)) (node (lf 123705863905425) (lf 8389484589) (lf 123705863905425) (lf 123705863905425)) (node (lf 103366643761306) (lf 3260687) (lf 103366643761306) (lf 103366643761306)) (node (lf 778319) (lf 138548666662936) (lf 778319) (lf 778319)))) (node (node (node (lf 319495) (lf 5704933395) (lf 117659287601196) (lf 319495)) (node (lf 7969822186296669536392) (lf 53332690001951) (lf 139652339056726) (lf 7969822186296669536392)) (node (lf 129205167038635) (lf 132506789224625) (lf 129205167038635) (lf 129205167038635)) (node (lf 483375) (lf 3342703) (lf 483375) (lf 483375))) (node (node (lf 1206988890464952324) (lf 122060287959238) (lf 138550948364346) (lf 1206988890464952324)) (node (lf 253975) (lf 123710025179345) (lf 253975) (lf 253975)) (node (lf 7583703087) (lf 8389615723) (lf 7583703087) (lf 7583703087)) (node (lf 696325) (lf 14227767303) (lf 696325) (lf 696325))) (node (node (lf 10805715081) (lf 136904298930329) (lf 126457259802696) (lf 10805715081)) (node (lf 53330676293649) (lf 1071984270166769830) (lf 53330676293649) (lf 53330676293649)) (node (lf 132503030833297) (lf 2089182) (lf 132503030833297) (lf 132503030833297)) (node (lf 1044949476249747592) (lf 85772107743256) (lf 1044949476249747592) (lf 1044949476249747592))) (node (node (lf 117108525703317) (lf 68725718556701) (lf 16912449615) (lf 117108525703317)) (node (lf 1400995) (lf 1024045) (lf 1400995) (lf 1400995)) (node (lf 106115557187741) (lf 3178785) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 105563585773596) (lf 1827023) (lf 1827023)))) (node (node (node (lf 1368199) (lf 50583239802900) (lf 16644407340) (lf 1368199)) (node (lf 50029725442067) (lf 140202833862815) (lf 138553498501216) (lf 50029725442067)) (node (lf 846773498580123812) (lf 1085498367650955440) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1040431) (lf 10201653272) (lf 1040431) (lf 1040431))) (node (node (lf 1302673) (lf 136903762043093) (lf 116561118134336) (lf 1302673)) (node (lf 14966579351) (lf 1013431976714764448) (lf 14966579351) (lf 14966579351)) (node (lf 7583703085) (lf 8255266875) (lf 7583703085) (lf 7583703085)) (node (lf 12027664488512367419398) (lf 15033171975) (lf 12027664488512367419398) (lf 12027664488512367419398))) (node (node (lf 7674638256168252833928) (lf 6107586587) (lf 139651399532616) (lf 7674638256168252833928)) (node (lf 123705863954589) (lf 136905372803273) (lf 123705863954589) (lf 123705863954589)) (node (lf 311318) (lf 3227907) (lf 311318) (lf 311318)) (node (lf 181426532859982) (lf 109961363914776) (lf 181426532859982) (lf 181426532859982))) (node (node (lf 47830433718291) (lf 139103053766813) (lf 117661971955796) (lf 47830433718291)) (node (lf 6912532515) (lf 110621361574202983892762670) (lf 6912532515) (lf 6912532515)) (node (lf 139100906021021) (lf 3227975) (lf 139100906021021) (lf 139100906021021)) (node (lf 53331750363153) (lf 117658213859356) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 1677860873) (lf 14497259668) (lf 109963645616186) (lf 1677860873)) (node (lf 120409073885339) (lf 9371954918370892693662) (lf 138553901154406) (lf 120409073885339)) (node (lf 7449485359) (lf 136904835801273) (lf 7449485359) (lf 7449485359)) (node (lf 4362469408) (lf 11543830572) (lf 4362469408) (lf 4362469408))) (node (node (lf 1695919) (lf 136903762043033) (lf 131954281152576) (lf 1695919)) (node (lf 18143888220177) (lf 1925351) (lf 18143888220177) (lf 18143888220177)) (node (lf 7583703057) (lf 2072796) (lf 7583703057) (lf 7583703057)) (node (lf 1035945575865442438) (lf 16107044871) (lf 1035945575865442438) (lf 1035945575865442438))) (node (node (lf 46730922074131) (lf 53332555817045) (lf 15033172047) (lf 46730922074131)) (node (lf 106113677893785) (lf 925803) (lf 106113677893785) (lf 106113677893785)) (node (lf 1531963) (lf 3195149) (lf 1531963) (lf 1531963)) (node (lf 14832771277) (lf 123155503644696) (lf 14832771277) (lf 14832771277))) (node (node (lf 86871620378758) (lf 139103322218701) (lf 16644735060) (lf 86871620378758)) (node (lf 95668720124038) (lf 140203907735727) (lf 95668720124038) (lf 95668720124038)) (node (lf 139100905906333) (lf 3342667) (lf 139100905906333) (lf 139100905906333)) (node (lf 132505178579145) (lf 16644276252) (lf 132505178579145) (lf 132505178579145))))))
set_option maxRecDepth 524288 in
private def p2294913 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x164c2638325048e107c1f68431038215742c5842b09c2094c1a682f908420cfa092c31906220494183453780c6140a1f6c4e1068a14dc1f6841d09c2109c2ae83d3019a0a9619f825d0549164e1f6815b0abb162c215855d083e139616b84e48abb162c215855d0852151412484b08abb0fb420e80fd031a1574218459180c602122c7c1f50619162e1a083ed083a04f42708427033e031c2c54583818e067a259c2470a191016297825d06850fb61a0858307a612cc270842702fa0fb4031840508560b5c281841e880b05ec17584048b07139c124842304a2160a259c3210b1e109411e82370965163e191815907a60c8403e85910846091c20f8025010e163c03184ef07d9164627080690546109a2c7c249050e0f4c03183ec8b0b01a415144e1896e108c2c28325096e108c27085828aa303f41aa44e189c20d040bd84b7084605641e980690b1e154421284e30a5d163e20282d705d610aa2c4c1370211138627084b70845138620e858909c1163616b85828b170fb4175817f080916260d5841f05ae0b5421584290b0f04f427d45858496160a270c1ab09c2107a2c1c215096512e607e81568843108425c4581818602122bfc07d011115f6066851e8af708dc117457986420b4416b81bc8a4b08ec29245778aee127c16a85748aef15dc252835f81fa0b1c1858102805f028405180ad005e0d7c1b1457785ae15d60d584548ae702c403f457180de087203bc07b00ee0d6228dc0690a3515be07e855d8aba0b1a2a0c14d0a8115b6012838a8ad710440bc83f8817704f425f4093812602ec050456388be158a2b4c2f906950dc6099855882870dc40a14567879613122b2c3bf0989158e1db84c4867304ec064c0c9033d02f605e807901110cde00d810683af0cdc19c81d688e311c40ee40bf803e02fc0454561826e04f4203455f8332065c1b140d386de034a0e5c2df06c9014e0e580530051097e106825f042d1576178834c8ab704f42acc0cd033d155e24884870457082c11542d985860b621b4c0cd01820fe2115c06504d6085a0dcc07d02ae08ac0438191031e03f4012801f060a0da40dc454b85ae152a151c07d041608a415182168aab007c065808a8213009408340ed821203b203ac20f00ea01622a9c183085d154611d83208a9f123424f84550a9b0b542a5c23d0641152616883228a8f056c19244ff804a13fa19ac33506390bde07c82f684b7096c11442f781ea0bda2a2c2d10641145e13680c7014104c609882e1098905a60b48040800b0ee400244dd879200121d8c39700090eb61d8800487570ed4002439b873600121cac3cd00090e4e1d3800487230eb40ee4387875600121bdc019000906fe0f681be837707b40dd41bd83da06f21bbc3ad000906e60f281b8836f07940db4033870e00ca1b4c39106ed0d961ca837a80030e54000435f872a0d7a1b0c39306c100ce1b4803286c30d84019430586ca00ca17bc00d0a2d0bd60ac84dc83f707a417a41e383c607ea148c1e905ed079e0f38290804f002c01341b9802206e20dbc011036d07e60f181f88057004c0154029802600a2103c1eb040d08260f5820880ff005403f4081802a020207fc1f10609005e00b80fe853707bc14d429f83de0a7a183c1f1060d040600b8100805b004c01640b583de02d218dc31b067908a6105807d0451150e137833c86ab01f40ab400186aa00022a0c179034914fe0398232829f0a4c1a74147829e051c020453d82e60daa1d0c421074114ee17c834c8a7306cc119436f80660d841c9836e86cf0c041a6419b83360d9c0194537884e10c414684248a6b05b40d2453385a60bec18b453180da085a297c20b042d14b60f881ed059d14ae1de80048a530cb419e452782de05940d2809d02a1149614a822e8a47082c11543a1874201021bac39106e9148603e808686bb0e441ae437f84da0cf20ebc37f03ad147e034808a83ef07dc0e4451d830610c228dc269042d146616b824b06510c6e18d82168a2f01e403a83588a2b08ec1924513836a0b22288c14b028a01021b1c3630065143e0ac84ba8a1b0b5419042a983ea0aa21bec37d03ad0a8e15180848a1703340424509827a067a283c1590a0b08fc192450381861406012808a89ff07d40e444fd801a003c0ab44fb81fa040a1c5c0fd02090dce139822086cf0d9c1c5837285e70be4188429d858200120a8c1510292010212cc2f3095d02d605a825905390436086816286f70dec0eb44f9852a0d3a0b4c09d02d113ae03784ea86a30d4423a436b86d6058a27bc28709eb05dc1a144f385ae0c82278c28709df05f41a144ed8216059a047c24900de023a275c287043913a612884e782b20c92272c2510641138e12e833e89c3092c19044df85f60d32199c33306791376074824f0121136e13680a289b309440ac832689af05ec1a0436d872a0db226ac3c10009134e1e2800489a3097410e44cf873e0012195c251065513361d884590081132e1d1800489930e8400244c7846e0c92262c03303ae0d8c1ca837a8987090c13e821c89830a1c1a1425b85160d3a04fc09f04b512fe060819e897b02740b2436b821a00121adc03306b60daa25dc24906490d66000803306aa0e541b1435780020d641ab44b984e60a0c0ee44b784f60cfa25ac2ff069912ce20f84b18356108a257c0fd058d) (ReplayFast.packedGroup 6 0xd3c2dd84888b5f000c11483aa88cb0d3c1a6829708c915ee10782e1098a15e609880c887670ecc262453f841e0b8c262452387960edc27c83b289d7104427c840e841f0cc410742e7846e151417341b3836612c2268c3f70aa20fea18ec06301150b9e0de84b0843f08dc10f40c584861512011c13b0189007600e8022816b093c05a426384f2086a077c17501dd07e60fc830c818b03140cf40d180160342130c3f7050213d2014c24b0af200a212bc27f067d083e131833c8137095c107809a844b04cc083405380a60742106c121058d045e1b68362821f060c0284099841a083c04c40ef821e045a05ac225016a12b4222849904c20b9c13680ef08050b9e222833d065e0cc40c5847307960c72130c47307960b9c275826109a113ae173847307960cf419884d18266033a077c0b5044a12ac077824900de1344275451184920872275c4ad0666148a18ec0cf027604b42b34225816a126411280ef04920c7425385450b2a12840de845707b312e403982330a26123a18ec249088a04f42758583080503be05a8225063a111424c83d901de100c01f84a706420b5c2cc40ef81de11121ecc445083604cc27d84a10a8a0d1e17584a6863b09442cc42738356115a011c023001d089605a84aa82d7060c27b843081df060c1ec40b58b5e0634139818d016a10e421e80fd0b6203bc112815681df0c741a384ae816b14442da818d0326107426582c101de10f40b585b1016a06cc2bd4511831a10dc2888443065a09a419e84428a2306340c9841d086e144421c834102ee14a41f74511831a16d428885c1087e1514190843d05ae06f429f84b88b8306341d18259053a10f2289c0fd0a25144628882490b6914462da8251031a14422dac18d088116be0c6843a809b012c026458f835610221acc35906c50f661ec84308a57104c2da852a809b013415340d1808e03422a1c13b0046041a293c4270b6a0012291c3cd086214f420d400d801a004429183b28a2310dc0d584328a1704cc0cf4509865a150a269c17f06810d2e212841706960ffa072c0e501b2010223ac183084911c60ba834088db04f42c742738582132a0f5c2730921078610a81e103d511a6137821688cb0bfc020446188c208f42d7446188aa11760d5848088b314fc043444782fe1302215c2e9094d005e00b842a886b005c2884169802e05a20eec01703b90fce00b8526828f005c0a34151802e0542020c01700810f662da8394875301a4285437782ea0d0a09cc139033d0d7611e835185ae0ca20f6c1ed08a10d2e2da84d2862311dc0d5844a84e70b04002422788f207be0d5844c83db06ac23e41eb89021004142827508e10786143827305060fca0cbc1b5044d05060078156802f005c236403f818e142200bc351069610d40a083d9002e056401f844706560b5412c846482830d44188814108c2092c12181ea828306640cb8141004a111c11e824708ba161422c4141875207840f6807d02ae03d40a041ed83da07bc22e857b047a07ae0f58458862307b40f7822f08ba15441bb41f180b6021a0f5c1ab088d00fe0ac8474802f005c1a58434802f00fc236846903da07ac0f781f102b20c4400b83d905ae1194223855106b900fe234846d03e207ac18882d7088e07b40f7803f06bb11742bd835c807f1704234846d03e207ac18882d1007e11922e0c46d08d207c40f5831105ae111c23ac4bb06bb06ac22c401788da11a41688016804f009c1ae830486970d2c0c684748a5b05c41a0403f8aa20f6200bc03f0a5a0b0400b437788ca0b041bb435183e207bc1a845bf82ee0d022dec47d07c6164c24945bb851608a22dcc4a305d212a20eac1d5039a0b540df45b7827a124a2dac173021907de01181f6828316cc043814106c5015e0348216805b00b402b45b38196007c044438d80660e322d6c51902b200a21b7c237096216542d640d186de03422d7c32105a2127c2d78073097116be27985ae8b6303f416445af846616b62a281bc8a5309ac036852e80eb09cc19f405f80be01d2129c2690a51003e007825280ef003403b456788e6159a2b2c4670ac905a60b7816880530b5c0144579803215e2205c40b03b916ae23681dc837f00640df41bd803206f22d4c13d0205160603e8580837700640dd4349865a0d222d3c26d079d169621c8139081d024621e8139082500ae01580908b4709bc29745a180da018c1ed459f865a0dfa2ccc4570a7306ac24143f387e60772264c551081d0d2e0f881ef0695099e1338598885b047c08d82c68857038406a8040884b0144216442180fa01a4043414180ce01740004131828204c21acc26106c9094e07c80f506b101462108051099210aa028c0fd04a601441aa842480a3152c028441f82ae0b24039853880a3094c2b6841e8053092c10181d30052014418c44b1846e01fa210c421085110be121854684a70f4c258841f04a2094c21782e909e610aa2cec2610b330cc419e44b187a6094c21784b104920ba421585990b3703f41c581c3059116662a28428819f067c0c58189019e1312183c13b060d165e03180c10115165612384f28b2709a42c6c0690635162e12e82168abb082c28d44e180b60872264c25305d210ba210c2c1099101fe119822f016e01fa1f6c20b044d0c1e067819e84a7094c211858b0856164c2c6832284a7)) (q (ReplayFast.packedGroup 6 0x25403784910052024204ac06f0922113c1f08025037a01a404a84870476116204ac42107c101be03781170936025421e813d0b060fec09385bf093d0256037852d035101be0d4849d00de0f842148183087a05641d4809508f614a41fd80df02fa068a04ac49d00de0f840c1850f087901be0d4806f022e024624d84d705d6104a037c06f022e126c21e809b08f60a1c05d83fa80df01bc1f08091093e164c130409180de0f8404882a50879024624e8091012a11ec123844f00de0f8401284f106560fea04ac06f07c2026c21e80a1093a0244243823d0765024603783e1022e126c23183bb030e11ec04d8069087a078c214819104be15540c781cb06c501be24e806f0122144423d4091893a025424f809102b20ea4050c4ef018d025613481170936024424e82db07f6056404a82ed0825025606f81790345024608b849b08c60eec21e8091093e062c050809485b701b418d4091887a02441bb8426812310f408b849b0122160c1fd84f5084d061e037821c830b061c0c283590665098623d822100df01bc23d805b067e0c1424f40c78a520fea037c49d00de0984243406f822e126c16d843d027a0be40cf806f018e0fea17cc1170936156c1f042db80b6045c24d82f907c20b6c278858107f50be6287849c85b70ba424f42a5822e156c24d41e382e20d0a0d4c49f024f045c08cc2e90935045e08c83fb022e10f424e8127089e083c2a583e10446121a093c49d02320fec08b843d0a6e06ac1f0850f08f5046624e8117087a04641dc849e8233049c23d8119085209a41994127822e10f4278849f024e16542274127822e10f41778413029a05e4093816f81be05640d4412787c200941f0846306de121c03e83608233045c21e83bd024e05bc08c844f0292078c0d2812b093a056408483e083c70ef408b843d024e052408c844f037a02e406f83e1004a06ac23d815d096215fc243414982de068c1c680168233045c21e8127054a05bc0f181490342057416b811883c7045c21e83bd024e0b6c0b781e285b70ef407083f2854b045c21e849d041f056417c4127822e10f4093817102da083a093c127022e10f40a6841305de14b424f412787f6049c250859f0682127a093c3fb022e10f41de81a1034a02e4093844f08620f840ac80e505b60a8617f8312824f049c2ca849c824f0fec150847b093a0b5c1c483208233058c0938312814b005c152810b014a04621dcc17d06810d8605e85b3010e055c033805d001d0d5e1fd84630776062c0c48183085211c424f82e304ce008c2624117831a0ee423d835707f6118c1dd8117093e0b8c133802303160d8208bc4a1067e01d414181168863009418e43b981360f841dc849c86af0d5c213c18308510d5e1ab84f707db127c177852a877313941d9c1ab089d0d5e23d809b07c212741ab84e5089d0d5e0d5847a860b09a418d420f893e0bbc209409585c2083c067405f831e0c141ab809500bd0dae1de836a87531414243438d82920682076c0f501d90e26128823d0aae0f821c0c41309ca0bac24d436183121312195c0c306390c7e05a844085f30b5c19542cb85d20f22046c08d0ae50b1e17584a283c3018c0f082a982e2064c02841e186760d0c15f81e0816b0aa421f815b05960c8416380b485970b4416b843d0b3610ca163c2a9087e0c7c16382f880430084065808885530e041928433055210f41b08439059615441ea42cb84920b2a1c0c2a9087a10fc16b82c686c3131c16542f989be10f20a0c191028104960ff8124858f0c8416384330a2610e411b82cb835610da163c321048e0944125823d086e0f5421c8585087504be09f812f09890aa62a4843e81a302ac06842a582e613b400b428b831a120c04d83e884c308dc10c4229818e09ac15441fb83d20e340fd422380c6160210bc479046e12120f1c4bd0081071617884ae82eb12d4020413980ca168a098c0190a49045e29d81dc81930b5c19140c185160fb2050c20f0261026e05080c10b5e026a050c139031a100c04d820b019212b403480a102ee063409c851c8143162c1a1409b831a04e406484ad0306123c0ba8069093203340c581890afa10c423983cb06820cfc0bb825d0806085c05080a30136011408b4175833a020c0ba815b0a2905d609c818d095504e612d8475038a04e406081750b7e0da20bac4f904c104e60e2834f05160a940f181c5069a0bc4163849109be124c09c834102ea13aa0f1c19f038a0d340ce84f903c612242d28175021a0eaa0f1c2f90451071612d818b03120634064846f078e01a411180cd0752097c2be819f02aa01241b0835b07020e240f382a7038a04f425241c5869a0bc418482fb03c6127c0e282ca8533060c213425785120cfa114c14f04ae0772111c48d09f2125a064c18d019212ac0c680c90b2612640ce8473079608540418189031615ec253815b0a321662006c22300190326114818b03120a642c9845f076e0b8410781310192158a163c069010a05541634299845206240c58083042a16f42c9845f07720edc1a7834d04b60bfc24282990082010c29f422988ca06240c582a109f20d3c14582e1041e08a40c6852308b615e422d83b28b5f01a4235c07d010911960c4818b0b820674041815b069e0a2c27c85af08ca11ac10a851904520c42235c043078611ac29f45c189f2) (q (ReplayFast.packedGroup 6 0x10ec022c193068205c4212402f892e02841ef80bb005e135c21d844707f2018c1b48501089900be22383f901420f7c0318113076e117c04f859503fa0cfc1a0825d02f610ec1b485b70b52028c083833701f6011401740bb8932125c050841107be0d3417884af03e207f424985890899029609981088143143c124843b0142104409982eb092613ec0ef40a18a1e10ec2388298813f1654249409188ce0efc04881ab00f1024623383bf011f166c0d7802781fa055c05784fb020a0474024802680f303f40ab85b1020601f403c81b706f210b4082801f06b501c603e84888007000c0a4406f80060292029c00302e90106001853c8077000c11040398006039200bc003002d00d600184348053000c0b440198006051a00ac00302a1004e0018040800b0bfc1a9400380060f14029803b000a0e4c123806f006a0064009859504120732002c003007602841d5807109aa02ec001803b078a063426580050a1e0ec2002c003031a132c00284dd007602841d583c5004a154403e8029010d0016001803b01420eac029800500de00e40628345053e00541d885510326049c21283910b3e0e6c048809e802b000c0c684cb00a600141e28013002a0564047859f07350316001807109aa00ec05083ab017702ec1ca40718006095c00180c5099600ec05083ab078a01bc28784f107621544093839100e20dca062c00300a600140c68395069a0bc423640a1878a006400a8237046500ee02983c500de00d400c8013000600ec1d880c70726094405040bb8a2607c201dc00301760eac01a803b0072133402983c500de006400981ab072608f4050c0a103a102ee01a803b007213340018053030502860e682d70411014e1e2800300a600d401d80390486133412581ab0725014e1e2803b007200d400c80130006005405082f500a613542d6839301760eac25881ab099902ee00180a100320f1402984d50b5a0e4c00a801305ea0ec42a880c5018d014e00183c5002a004c05082f50762014c1c98025007600e401a80190356133425883ab00fa021c02d8063043609f41cd4053878a028400a801305ea000c00c80bb072a09640d480528177000c1e280150026028417a83b1003202ec1d5807d03a2055c07e81a88143000c050839301e203bc26a40f18406045a077c003099606341ca806f007600d4184815305d213740a7839105d6133c07880ef08e9028600184cb03c213540e0806f006a081c0c6839501760eac289812707220a4c15a80a104af0ba426e41e18006132c0c6839501760eac1e2851303bd00a60f0802884570b0c26840c5818a00a2114c50d0051088614e8028841f152401441ff86ce00a20fec4b3005107c626f802883bf151401441db8a9a00a20ecc5330051075617e802883a70c0c01441cf860200a20dfc2c1005106f6166802883530b54014418785a600a20c0c2cf005104c617d8028824f0afc0144125858606fa080c2c30201046616181bc81ff0b4401440c780060462037c0c700de049c1e28003099604c41cb825103b600ec00c801303a20b5407f812482630f1401d8039006a0064009809b099a091c0e681df0431049e06383c1074e0b2c001806f0996031c1e081db067e0a2405082830736001411483ac824b000c265818d069a0e52037c3c5024e04c41cb8125047e0f1400a801305ea076401c806e826304c41d383c5024e031c0ed803b007200d40c084cd096603fc1a6418182620e9c1e280130302061c12581fd03a9061e09883a703020ed400181838b0a00120c0c3c50032005411e82328263020c1e28019000604c425881188263000c08c813103b20f1401c824305360d3c0934131824e04c41e2808303b200ec01c8035003206ac26684b100dd04c6012803b007200d405d83b500fa06ac266808700b6098a093c0c707820f3401d8039006a064c1d0852d0595049627383c4818f00ec01c8035018e04942668131079a06341d183c50a1e049c0144131878a00d401d8039024a133406383cd031a0e8c00184b305a2151428783a7046e0ec401283b500fa04c418c81df03e20882098c12b020d04961e28019002604941de82d103560e9c0ff81ce824b0f1406382c30306076c16b8124818f000c063800509be00a409881810307166c1d34181878a000c16b820f0b2a07fc08b83b1075a0c6411e814d076a0e7c11582ef0736095c1e44131878a000c2658131074e16540ff8117075a094404d83b08263137c01480c70006076408c83c50072006400a8127049208cc0374127878a006400183b1096215441da411983560eb2063c3c501760ed406385450052080408b8513074d045e1e2801900260b5c0e940c781760ed41e28003049e0ec426f8551005102ee09883c4814309c413f8390812309d4142839080df0a6c1a74029812210f4037802909ce127204ac14d0a6901be014806f0922093c24e4091884e025404883ec812b0674048809506ae060204ac36b08260244177849e8123109c048847108250246048806f092209ec014824504310246089802908f612741c083b280531274048849f023201bc248809508f606ac014844e812b02541f0806f092200a4227802505ce1484243409587c201a423d805b00de124403184c307f502461f0806f0922024421e809b085e11ea048c09100de124425b847a8123) (ReplayFast.packedGroup 6 0x8e4207807d001e105c07885950829003e11c81bb081203ac03a840f082e03c420a80a30832009411f81f101fe049c20d818d0b3e101c1f58105010e064c079806700ba10940cc8181001e07540df8043022200a211fc55100e908e620b80f1082a01d4041836e82df003c02e8259010d03c614180a380ea020c0518407049a103411c80f10ac212fc0b7423980ea028c2038083049a1034012859702df0fac143833e814705bc1f5817d00ea03ac051840f0b0a13c420640a3814610240d58238814701d420b839d0382028a11cc4c1081905be03a841701d614dc1118409081e076c2a584af09f60c2c20a40eb882e03ac20c816f00ea0cfc07d825d081a01a4297840f03b6163a0b7c0fd00ea08e4204811906aa05ba11cc075073a070403c40eb85d2105c20a80eb081e0524190841701fe0b5c08c840902df103c03a8083082e12c40d5840c81d7105420b816f01d606ac13a840c81d710540b7841701d601d4204811703d608fc0fe8239081a0884034820b0b1508fe03a839d00f105be03a84170aa203fa075c0750106105c203824d031a103420d8147064205bc20a80ff05ae046407584c8843705a410c416f850601d4041824d01f6103203ac21b0512103c20b828107a208fc1908075081a0a4c203816f073a0cfc13b83eb007e105404780fe84ef0a0403a827708190a261408075081a082c19f853107d609de1ce828904ee102c0478126852701d420683d1082e13a42c7421b89c60a020b7c28100ea10341ce808f067e049c10d816f08150a160a784e685030a04141c2e908310a0620b83d10502094403a858f08190a0620a841700ea103419082d70b1d01d61e88417049201d420a81df050206342b7841a80eb0f441748419050a101c19f80750506102c2c38126850b143c20b42818a1e101a13fc117045108be104822e82a70cd421240e782a605a42b840db81ce036c009427d82be0d0a13dc1d1069d069e08e81eb0441021607481a6808f0214023808684f306a426c40f5895a051c07a4241817a003a052c4ad048205ec20d82eb014909061a084ac843b087419f82870a7108761dc844508ae0cfc143848301360fa427284aa82e3082410e40f582a20862075c1b7029208ba04fc2d7048101be0b7833e8033006418a404b81ba03ac0094001813e05641ed800101fa055c03e84770a96112401281048003095c2418193013e05641ed84230002012c24085bf07ea1684061846b086211dc0ed84488097000412b848308460bbc2cf840d07ea05340bc806f0a81000607f809f02b20f6c12b848306420ebc08b8149089211dc012807d010e0174033810501ea00040448107009609ba04fc20f04ae120c13c81930846000c1fa809f0342069c0b880e90b3e120213cc3db01fa055c2b6807d08920d7423b42578ade07c211cc0eb01ba08e2052c4a7014a120c29c806908ae152c16b848f06420a8c08b40a5894e165422b80a5094e165422b8025088a095c27881470656100a12bc4a70716077a0d8c1b106ea095a13ac1470641034e0c882a30b5e10840c78047808e034a077c3d70a260f72047c0ef011d028e07780a2804f03bc013407981de01e202fc0ef00bd06160778184825f03bc097414181de0502068c0ef01a109c6077853e803b03bc00e400f81de003a067c0ef019d066e077819a80ef03bc03b41d781de075a069c0ef01a509be077855e84d303bc26241cb81de072a131c0ef06c90986077835a84b703bc1b1403381de00ca0dcc0ef0371096607782f684af03bc1be424f83060882126c3d10136101a125c1e106a509160c18175044d090e0db8568847b05bc11e424183d60c6211ec21b03b908ee0a883428473004c00a81d5062d005e15d8016846b0ae400b4233856e005a113c2b5002d088615e801681cf039c00b40eb81d6005a06bc0d7002d036e06d801681bb037400b421b84e2005a074c0e9002d085e1588016841308d400b42078472005a102c24d002d080e15780168403081400b41ef8566005a0f5c203002d07a6156801683cb0aac00b41e1852e005a0e8c293002d06de14a80168307080400b417584f2005a0b7c27f002d05a613e801682bf0a0400b4153848a005a0a8c27b002d053e1278016829308ec00b41478486005a071c0e3002d0476120801681df03bc0df8386822f092c00b40fb896e005a078c417082a10342ca840881df07940f482c4818b0ba425640bb85d2110a039c193084900be22082eb0169005e0f5802f089a046424a84b900e6144c00b8215090a085c119402f892a00bc2498595002d00be174802e802f00bc00b82e90925005e24a80bb07f2005c0778527018a10ec0af8298818b0fe40778113029a15ac0b7401781de02ec23c83df013610ec1fc849501e20314077814d032612642a082a1002d03c616b81ee817711e4017826f01760f7c2c6802e8177125404180ba81df1044177802e81cb06a419340c780da11a2062c52707f100be0178494813f04ac27d402f805e11e404f809b07be02ee05d80a103dd02ee1db845f011d02861288228813f00bc23c843b013e00bc1ef80a1076e117c11381c10145028624b802f014212641ef847904b61212050c43b055211e421d809f07be06ac2268069076e117c05080a380f2076a050c479080a121204fc4e903dd00be24b802f031a)))) (q (q (ReplayFast.packedGroup 6 0x4f42c1800303f601442554095895613a413940938136021622284ab014a017e02f84aa800f001c082407f82d2000a03dc00303ca031203cc0e70005017e000842a80a300041a3402f81c6000a015c0410007000c1ff40298216058a001c003064a00a401583f104a200441e7402b8002000c191802903820b62014c003064606a41f8802f000612ec01483f1079e00041fe800303560fd402880ea800700ac0ac83ef00020ff40018123021d000e000800307f9014601280bd020a041c0d6813f02dd00ae00083fd02b600ac0518400805f06ac1fa402b80020ba41fe400385d21002000c02b0006056c000401b815a145a001c0030056095c0ce801b06de00bc1e583e9091e165403e8457004a04140a080f9017a16cc0cd402f80be00bc0c98050805f0bbc02f801b042a0674017802b06de000c1f3814d02d9017e00d805f0b2a006c015836f000600ac12b807b07d2011403c407b80c6088c281844a80f30fa42cf83e680d3018c03e8025010d017e00d802b06de000c12b83cf08060fdc0a1805f04220fc40dd80ff004a0414079818105e201a4022840080d30a341a4405f803612e40fe401b800600ac18481bf0036017c1e781ab0b0a00441f881db07ed017e18481bf000601e42c98003061206fc03c806900be0a8c2968461091901e6001825700560fa41dc83e70612094c0df405f84ae00ac212805f03260fa202fc42500be0c2400181bf003601a427e818f0322155412d826106da075c0c9800300d2097c0c88257043a12b428d809902c20b742b3405f84ae039400dc00304ae00ac18481bf0036017c2c98309037e000c00d80790a52123203cc01b08c1017e1f4850907cd006e0158309037e000c00d852907ba152c0a8401b8056168418481bf0a5a000c061826b084a147c005801b003e024c02f80ed041901460208050800708fc0014047822e0c82001c003029200ac0ef811900fd000e12b800300f602141848079037e01a4188800d04e6082c0ce820d00fa15d40ab80c701f206640234079805601e417380030482166c03c4085800600ac12b8309016a063414581470b2a115c01285970436100a03dc02b04ae0c24177807b016a063407a828a80f701ec001801100f615b4001407b84ae0c2403c81bf04fe077c0a4827300f209fc188830900f206fc001827f00d20bbc105852f04ba15d40f1815280f3051c0ef400380560c2412b83e9031a02d406083e700f200ac00183db028e077c07e809f059204140e183d6800700ac184825707d2063405a8003016e027c0a840038056030417783e68003053c015800101de044c196833b0612025405a819300a2000c115833c800303bc064814f0226083c1848095016a05ec00084c703ee02141778037084a167c17183f707320a340da819500f502161848095016a021407741f78612025405a80ef05de02dc0bc81a080f707dc03d41138612025405a817b0225034e03480d2829f0c2404a80b5029e131c0df817b835603220a7c25700560fa42478551041d0326064817a822703ac00040ef829e03bc089817b8056083c11e83d6829f0c941848095016a03bc0a381ab037d03be015814f041e03241eb81ab07b6131c077414f829e0044107414f829e0c2404a80b5005606ac000820f02f6096429b824c84b30c2404a80b5000601ca126c309012a02d4106840082f7131c0d5817b005e14dc108414f8612025405a802b04ae02941f4409584ae0634015828b012a0c8a015c4e50055021617780b7034100ae042850f061202140df850702b2083c01582570b36115c225819300a2000c29483f0810b095c18480b5031a115c29c818d04ae115c124808503bd00ae0a7802b03be0c2405a8257031a115c042c11907b100ae0a78159065202140748015061e00ac00b42418aa2112a11fc11709e501e617780b6802316c40088078847b0e9403c423983b612220a0c08700ce01742d98140845308dc11480fd083d08b610a802f03c908ae2d383e6842308ac1e741dd824e05d40ee4113822e0d4204ac3e901fe0dbc2a8848e801f0254007402f822600ba00cc019001d083626b800e83f7134c00741e5888e003a086c10d001d00d601a800e806300c40074115822a003a0a2c145001d05fe0bf800e8297052c007417982f2003a0b9c173001d04de21f84a30356114404882788217042c0074135826e04d40fd4143879e01f41fb40338066050a0eac3e5018303042a3814707b6045c0a8c1ab07ad030606083e30147135c05140c181820fa40c683d50a5a064c1e940c181820cfc11e82f303ca15a2060c33f02a208f41ed824307ba07541eb83e501fe15a40da80c083ab0b5c1f2406f80de077206cc1eb01b106fe000847c80830104007417b82f6065e17584a482f7053422a854b02d9053604181c105ce0534246416d88aa12342a881fc829b009403e8087020a019c02e80db8b660902055c28f01560a9a06cc0db002d02de0a6800e806f05b4007402b806e036405b802a82470bac088c471001d03c60bd800e81d7051c19240e58326100a03dc1b5032e08b4108807b04d10376091820c81470bac007402f805e003c23f8437000201d6175847c805f003c260817d005d010e0d181a101ba0052014c24701c9003e0788415082e01d400780eb014610642ae840f0a96163a007c40d00ea) (ReplayFast.packedGroup 6 0x40c0828191002d001600280130059001600984a90786001c0ce82e90b72001407e84b909f6037408280af002f01240194005800e02dc04d8315000a02c2009c001003212941758019002e0004252801306be07f2009c017000e0064009850f015a009c21281910002129413a82df078e051c16c845500d20424246812f004609540ee4027809607140594019802e0064009402380ee02ec04082328033006400082e9004607f411480710971008e13a801905d2000422882d900d2122403b8075019d0066003850f0051005e0098023095211fc00382e909460bbc00c81ab08a607ac09c848b00ee081c11380cd002d00661f284a3014607ac01e801905e212bc04d4023804612042bb845d008e1152011c2ef0026008c240801300da0f1c0038027002206ac0258455084a076c246820b0371009e1e3800707ce15d40e08279035e009a018c2e9026e0232011c00100460ba40f6847d0122076c09c848880470004003819d05d2023409b847c8027004c011802d85de12a2011c00100260bbc0cb4013800e00bc04a80a4801b003404c400b8116004a003c0a7000e01e40624007801600b4003803101f61292005c0a7001604f42c38189031613f408382df004609841c1838f05220c340e381f8800f00b4053800b05d2020c018800680eb06f405840078946014c03a801b03fa009c07e800680eb062c2a1826705c606242b2402d814e00b40058075014e00c404280b5011e0b1a05ac1ab05d6006a042c0a7035613f4042808f011212a2047c4fd0169021622a808f024e02140374075805a0ba4029818b00460624138403d807a01d2062c015015b07541f3400b8016029c056801503a902b6053801507ce01e600a802985d20232005c0a7006200a400580790059002e09980ad020e002c17584a3016b023c13f40ad815a028e0d5801a8053028c01880a7005202b6041813d020e040c0cf812101a100a625280c90169004e01480d30025028e01880a3006201e401680ad05d2024405040ad85d206ac228404b806e02cc02580a480eb02b403a40c1818a031c0148012813b02540604003813a000a052c021034a02b401a404b814a012a060c1590182068a06ac1a10346051402540d3811602740b2404d85c6098c1348385009a01242bf81e680af082c02b40cf80ee08ba066c1e90096027c05840398342069401c815c8177082403b82308007000c08a8166814f1104053803a816b03341a140a7816a02ec05a8123083a12bc0c982f10165000e0538002819b05fc00140c982be000a063c0d50005031607080028183037c00140bd82ee000a05cc17d0005027604e800280430d3c01040b3869a0082058c353004102b60f080208157073c01040a583a6008204fc2ff0041026e09880208133026c069408f8136023a049c11f026900460d5801080eb081406c4055837e00b603a8436802b00b400a809b01f601d2016c0cd002a142c044401b813e114a00ac0990126015400a800300c609b4199855b084a006c01684a280ab0dc4049401580aa005204fc00108a10156049809905d2014c02a40938132026c03a8083033a024c04f80a385d2128a029c3c300020efa020c2e30316014a00dc0cd0a1600042ac83390b3a04b417180410aca006c001402d8786020c0ce802d0ab20dfc09d812d065e0cc428b80ad04d1027e041819d005902662548001094a156c0ce80830136024c03a409783a20082049c15b01d502361f2800107c5014e2ce8052811705cc0014075811611fc0008074811711fc000847d01120ba42404089822211d202cc09700b101de0db802080bf02fc137405585c60c1c0c24053819e04b4134404f800600560208424800b00c4002802103de003e0078072800b0004125801503060804009800503a214ec2d540158062092c00a8314806300042da80210ade00042da807a805b023400084410b6a00841f2809b08fe00b40ba85ab0486122c03e84b903fd00b600084410b6a00841f2809b08fe023401680310002090c10482450b5500c600083e5088202340278453004a00b424585970006014c11a80d70061014e00081f30306072402a85aa8063000422085b50042013c2298543005a0f9411a80b900bd00b600084410b6a0084027845307ca00940f085970006014c10182170126004c0838225025600c4016405f804a041c09681050116019c044807700be03dc098409380020f9422085b500420bfc02fc025044a0062029c00107ca11042da8021011a013c2298025036e122c04d847f00a602e412782210b5607cc0e48055836a049a029c02509c2022a027c00108820f9404d847f0b6a00840f5811d034e089c0db80b300a60154027805f024a0732029c0010b6a014c010408d800216d4042c27b00410206058808d02e2020203dc1f10041017e0f581d880a309f400140218956024c241805f00a2091c124823708ae0fa42478021095a01f403d80030186164203dc16b045900862558001094e0f2c03e81f502ae0084170859d024202ac13440518956014403d819d0a8d01ee028808507d1014602f8093090612ac00084a7013200fc2558001094e014403d40998956143c222405f8126120c02f80fb0959024e0d58092812b05e4001409388ae025404984ab0796023c13f409580be024c1f484ad012a11142558001094e)) (q (ReplayFast.packedGroup 5 0xc01882e9016e004c0514003801200140c680a7041a12a2000c005001e0634008800b014e0024003800d0006097400082e9011a07b4048801a800700bc0018016801b003c003800b0002004421282e9011a07b404881db001a1222001c095000600d2005c0070012002c1a54011815a0024002818d014e001c017801d0356004400a84550046045c0ed825d046616ec246401d801200140c680a7000e025402884a88037015c11c4007800a14240568009000a06340538007003614b403284fd035600140108455004609940e5805e803700dc0ae80d4802b0254028401383d60c5418c82f1095e061a007c00500320024009850f002a03a417484a3000a00240074013800e002401b8013011a0014029801b033a007413f80fd09f603740cc8105003e00ca00dc00500e6006c004802a803706740098053011a006c0128107020a046c0318009017e0c7404380a9006500760ae80430945004e1748009002a0004009801d06be09fa00ec009002a051c013801c8027004c2524027800e02b40048037047612a422a8069091a12c4086837a803b01fc10c4019831a029a00ac4a9002703c411d400985d60bbc004400b83260012004c021000a0634022831e800f01cc002c0070016006400285370186164c13382e30011002e00c82e9002a004c00e8425004e002a00ec053000e0064002859d05c6098c0c8818f04b6032c00f804d020d001e00c802900320ba4009819d000e143c00e4007802a004c25180b7000e109401b810d00f600e4080810b013e04a2003c4a3002600540ce818f000e03f403d4027812a0302005c095034a052c00540198032009c00984a90a1e0f9c002802106be07f422a8025005a0174033803d091a01f406d8104807b001400c802709520084009850f06be07f4016805b043d00b61f38455004a021c03e848d036613fa00cc0130032009c240802d0902001413584a908ba1154011c3e70022015c011402d895206ac2748454804f00541068012803300540098005003212a4240809d07ce06ac00885850a9d008e0ed848c804312a400084a4803b000409b8054802b005401d4019802602e41a0401585d6014c25782e5097213ec0578092801306c4035800909b5004e00a80a70032004c0028133007e023400e84a309f601ea00ec133000213ec083810305ca028407c818b02aa006c2a1801d0aca018410980588027004c0538341017a11d200cc0a70112004a00ac015014d004e0538013000a12a400084a5007e154c175802a8027029c00282e900a60c1c02040058042001405982f1012e12bc009806e802f00bc04a81a4802702ac059400789fa) (q (ReplayFast.packedGroup 1 0x140c98009009d00060048005001e06340538001000608342404003801e000423f82e900a90006002818d014e00041428009000200140c680a70106) (ReplayFast.packedGroup 0 0xec00280190012083400180050002167c1af80208007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294913 : (runProg 5 (evenMask 217) (s2294913,get4 s2294913 0) p2294913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u50 (R u26 (R u20 Z879 20) 26) 50)
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u154 := (R (R (R (R u26 (R (R Z1310 u18 18) u25 25) 26) u28 28) u30 30) u58 58)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u54 := (R (R (R (R u50 (R (R Z2563 u18 18) u49 49) 50) u52 52) u58 58) u178 178)
  have u34 := (R (R (R (R u50 (R (R Z2565 u18 18) u49 49) 50) u52 52) u58 58) u178 178)
  have u118 := (R u54 Z2753 54)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u54 (R u37 (R u34 Z1911 34) 37) 54)
  have good : Claims4 f s2294913 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z2051,Z3978,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z544 u91 91),Z2371,Z4138,(R Z544 u91 91)⟩,⟨(R (R Z967 u84 84) u91 91),Z2843,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1552 u90 90),Z3689,(R Z1552 u90 90),(R Z1552 u90 90)⟩⟩,⟨⟨Z159,(R (R (R Z2168 u98 98) u105 105) u122 122),Z4055,Z159⟩,⟨(R (R Z675 u30 30) u142 142),Z2435,Z4161,(R (R Z675 u30 30) u142 142)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3908,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2260,(R Z4076 u60 60),(R u71 (R Z333 u69 69) 71)⟩,⟨Z770,(R u121 (R u113 Z2529 113) 121),Z770,Z770⟩,⟨Z1202,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),Z1202,Z1202⟩,⟨Z1818,Z3932,Z1818,Z1818⟩⟩,⟨⟨(R u26 Z446 26),Z2332,Z4119,(R u26 Z446 26)⟩,⟨Z798,(R u54 Z2755 54),Z798,Z798⟩,⟨(R (R (R Z1472 u25 25) u30 30) u157 157),Z3382,(R (R (R Z1472 u25 25) u30 30) u157 157),(R (R (R Z1472 u25 25) u30 30) u157 157)⟩,⟨Z1958,Z3955,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z2061,Z4005,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2375,Z4143,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z1028,Z2859,Z1028,Z1028⟩,⟨(R u31 (R u27 Z1558 27) 31),Z3757,(R u31 (R u27 Z1558 27) 31),(R u31 (R u27 Z1558 27) 31)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4060,(R (R Z188 u66 66) u84 84)⟩,⟨(R u7 Z710 7),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4165 u60 60),(R u7 Z710 7)⟩,⟨(R Z1177 u95 95),(R (R Z3103 u123 123) u128 128),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1658 u128 128),Z3918,(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),Z2265,Z4105,(R u7 Z340 7)⟩,⟨Z775,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z775,Z775⟩,⟨Z1217,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1217,Z1217⟩,⟨(R (R (R Z1843 u44 44) u52 52) u164 164),Z3936,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z1843 u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u26 Z456 26),Z2341,Z4125,(R u26 Z456 26)⟩,⟨Z803,(R u54 (R u50 Z2764 50) 54),Z803,Z803⟩,⟨(R (R Z1498 u89 89) u125 125),Z3388,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3959,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2076 57),Z4010,(R u7 (R u1 Z101 1) 7)⟩,⟨Z597,Z2408,Z4148,Z597⟩,⟨(R Z1072 u69 69),(R (R Z2906 u118 118) u128 128),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u31 (R u27 Z1565 27) 31),Z3854,(R u31 (R u27 Z1565 27) 31),(R u31 (R u27 Z1565 27) 31)⟩⟩,⟨⟨Z287,(R (R Z2219 u105 105) u123 123),Z4064,Z287⟩,⟨(R u71 Z736 71),Z2468,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1191,(R u57 Z3111 57),Z1191,Z1191⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z3922,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩⟩,⟨⟨(R u71 Z366 71),Z2269,Z4110,(R u71 Z366 71)⟩,⟨Z780,Z2678,Z780,Z780⟩,⟨Z1228,(R (R (R Z3261 u95 95) u125 125) u128 128),Z1228,Z1228⟩,⟨(R Z1868 u98 98),Z3941,(R Z1868 u98 98),(R Z1868 u98 98)⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z2358,Z4129,(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),Z2806,(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨Z1530,Z3550,Z1530,Z1530⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3968,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z2164 u98 98) u105 105) u122 122),Z4015,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z621 u5 5),Z2427,Z4152,(R Z621 u5 5)⟩,⟨(R Z1126 u118 118),(R (R Z2911 u118 118) u128 128),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u31 (R u27 Z1572 27) 31),Z3897,(R u31 (R u27 Z1572 27) 31),(R u31 (R u27 Z1572 27) 31)⟩⟩,⟨⟨(R u71 Z327 71),Z2254,Z4071,(R u71 Z327 71)⟩,⟨Z758,(R Z2485 u128 128),Z758,Z758⟩,⟨Z1197,(R u57 Z3124 57),Z1197,Z1197⟩,⟨(R Z1788 u33 33),Z3926,(R Z1788 u33 33),(R Z1788 u33 33)⟩⟩,⟨⟨(R (R Z410 u25 25) u137 137),(R u101 Z2317 101),Z4115,(R (R Z410 u25 25) u137 137)⟩,⟨Z790,(R (R Z2696 u84 84) u114 114),Z790,Z790⟩,⟨Z1439,Z3322,Z1439,Z1439⟩,⟨(R u101 Z1891 101),Z3950,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u27 Z499 27),Z2366,Z4133,(R u27 Z499 27)⟩,⟨(R u27 (R u20 Z922 20) 27),Z2834,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1540,Z3651,Z1540,Z1540⟩,⟨(R Z2033 u38 38),Z3973,(R Z2033 u38 38),(R Z2033 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2054,Z3979,(R u65 Z26 65)⟩,⟨Z546,Z2372,Z4139,Z546⟩,⟨(R (R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52) u148 148),Z2850,(R (R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52) u148 148),(R (R (R (R u20 (R Z992 u18 18) 20) u28 28) u52 52) u148 148)⟩,⟨(R u31 (R u27 Z1554 27) 31),Z3696,(R u31 (R u27 Z1554 27) 31),(R u31 (R u27 Z1554 27) 31)⟩⟩,⟨⟨(R u20 Z160 20),Z2170,Z4056,(R u20 Z160 20)⟩,⟨(R (R Z678 u30 30) u142 142),Z2439,(R Z4162 u60 60),(R (R Z678 u30 30) u142 142)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3910,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z334,Z2261,Z4077,Z334⟩,⟨Z771,Z2594,Z771,Z771⟩,⟨Z1206,(R (R (R Z3207 u122 122) u125 125) u128 128),Z1206,Z1206⟩,⟨(R u34 Z1822 34),(R Z3933 u60 60),(R u34 Z1822 34),(R u34 Z1822 34)⟩⟩,⟨⟨(R u26 Z452 26),Z2335,Z4122,(R u26 Z452 26)⟩,⟨Z800,(R u54 (R u50 Z2758 50) 54),Z800,Z800⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),Z3384,(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3956,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2067 57),Z4007,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2382,(R Z4144 u60 60),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z1051,(R u54 Z2863 54),Z1051,Z1051⟩,⟨(R u31 (R u27 Z1559 27) 31),Z3823,(R u31 (R u27 Z1559 27) 31),(R u31 (R u27 Z1559 27) 31)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4061,(R (R Z190 u66 66) u84 84)⟩,⟨(R u31 (R u7 Z713 7) 31),Z2463,(R Z4166 u60 60),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1182,(R (R Z3104 u122 122) u128 128),Z1182,Z1182⟩,⟨(R u50 (R u34 Z1726 34) 50),Z3919,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩⟩,⟨⟨(R u7 Z342 7),Z2266,Z4106,(R u7 Z342 7)⟩,⟨Z776,(R (R (R Z2619 u52 52) u59 59) u179 179),Z776,Z776⟩,⟨Z1222,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1222,Z1222⟩,⟨(R Z1865 u98 98),Z3937,(R Z1865 u98 98),(R Z1865 u98 98)⟩⟩,⟨⟨(R u26 Z457 26),Z2342,(R Z4126 u60 60),(R u26 Z457 26)⟩,⟨Z804,(R u54 (R u50 Z2766 50) 54),Z804,Z804⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z3390,(R (R (R Z1499 u89 89) u95 95) u125 125),(R (R (R Z1499 u89 89) u95 95) u125 125)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3961,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2083 57),Z4012,(R u71 (R u65 Z115 65) 71)⟩,⟨Z602,Z2411,Z4149,Z602⟩,⟨Z1076,(R (R Z2907 u118 118) u128 128),Z1076,Z1076⟩,⟨(R u31 (R u27 Z1566 27) 31),Z3866,(R u31 (R u27 Z1566 27) 31),(R u31 (R u27 Z1566 27) 31)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z2220 u105 105) u123 123),Z4067,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u71 Z740 71),Z2470,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u20 Z1193 20),(R u57 Z3112 57),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1765,Z3923,Z1765,Z1765⟩⟩,⟨⟨(R u71 Z367 71),Z2271,(R Z4111 u60 60),(R u71 Z367 71)⟩,⟨Z782,Z2679,Z782,Z782⟩,⟨(R Z1233 u84 84),(R (R (R Z3262 u95 95) u123 123) u128 128),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z1869,Z3944,Z1869,Z1869⟩⟩,⟨⟨Z493,Z2361,Z4130,Z493⟩,⟨Z917,Z2811,Z917,Z917⟩,⟨Z1534,Z3610,Z1534,Z1534⟩,⟨Z2011,Z3970,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z2165 u98 98) u105 105),Z4016,(R u20 Z155 20)⟩,⟨(R Z625 u5 5),Z2430,Z4158,(R Z625 u5 5)⟩,⟨(R u7 Z1135 7),(R u57 Z2924 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u31 Z1577 31),Z3898,(R u31 Z1577 31),(R u31 Z1577 31)⟩⟩,⟨⟨(R u71 Z328 71),Z2255,Z4072,(R u71 Z328 71)⟩,⟨Z759,(R Z2486 u128 128),Z759,Z759⟩,⟨(R u20 Z1199 20),Z3158,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z1813 u97 97),Z3929,(R Z1813 u97 97),(R Z1813 u97 97)⟩⟩,⟨⟨Z440,(R (R Z2325 u105 105) u125 125),Z4116,Z440⟩,⟨Z791,(R (R Z2697 u84 84) u114 114),Z791,Z791⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z3328,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u101 Z1892 101),Z3951,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z500,Z2367,Z4135,Z500⟩,⟨(R u20 Z924 20),Z2837,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1541,Z3663,Z1541,Z1541⟩,⟨(R Z2034 u38 38),Z3975,(R Z2034 u38 38),(R Z2034 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z2057,Z4001,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2373,Z4140,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52) u148 148),Z2855,(R (R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52) u148 148),(R (R (R (R u20 (R Z994 u18 18) 20) u28 28) u52 52) u148 148)⟩,⟨(R u31 Z1555 31),Z3752,(R u31 Z1555 31),(R u31 Z1555 31)⟩⟩,⟨⟨(R u20 Z161 20),Z2185,Z4057,(R u20 Z161 20)⟩,⟨Z680,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4163,Z680⟩,⟨(R u71 Z1165 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3915,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z2262,Z4078,(R u7 Z335 7)⟩,⟨Z772,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z772,Z772⟩,⟨Z1210,Z3211,Z1210,Z1210⟩,⟨Z1825,(R Z3934 u60 60),Z1825,Z1825⟩⟩,⟨⟨Z453,Z2336,Z4123,Z453⟩,⟨Z801,(R u54 (R u50 Z2760 50) 54),Z801,Z801⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),Z3385,(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R (R Z1496 u89 89) u95 95) u125 125)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z3957 u60 60),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2070 57),Z4008,(R u7 (R u1 Z99 1) 7)⟩,⟨Z573,Z2388,Z4145,Z573⟩,⟨Z1054,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1054,Z1054⟩,⟨(R u31 (R u27 Z1560 27) 31),Z3824,(R u31 (R u27 Z1560 27) 31),(R u31 (R u27 Z1560 27) 31)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z4062 u60 60),(R (R Z191 u66 66) u84 84)⟩,⟨(R u31 (R u7 Z719 7) 31),Z2465,Z4167,(R u31 (R u7 Z719 7) 31)⟩,⟨(R u20 Z1187 20),(R u57 Z3106 57),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z3920,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩⟩,⟨⟨(R u7 Z344 7),Z2267,Z4107,(R u7 Z344 7)⟩,⟨Z777,Z2626,Z777,Z777⟩,⟨Z1223,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z1223,Z1223⟩,⟨(R Z1866 u98 98),Z3938,(R Z1866 u98 98),(R Z1866 u98 98)⟩⟩,⟨⟨(R u26 Z459 26),Z2345,(R Z4127 u60 60),(R u26 Z459 26)⟩,⟨(R (R (R (R Z833 u18 18) u25 25) u49 49) u145 145),(R u54 Z2768 54),(R (R (R (R Z833 u18 18) u25 25) u49 49) u145 145),(R (R (R (R Z833 u18 18) u25 25) u49 49) u145 145)⟩,⟨Z1528,Z3443,Z1528,Z1528⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3964,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2117,Z4013,(R u71 (R u65 Z125 65) 71)⟩,⟨Z605,Z2414,(R Z4150 u60 60),Z605⟩,⟨Z1105,(R (R Z2909 u118 118) u128 128),Z1105,Z1105⟩,⟨(R u31 Z1568 31),Z3868,(R u31 Z1568 31),(R u31 Z1568 31)⟩⟩,⟨⟨(R u71 Z319 71),Z2250,Z4069,(R u71 Z319 71)⟩,⟨(R u71 Z746 71),(R Z2482 u128 128),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u20 Z1194 20),(R u57 Z3118 57),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1773,Z3924,Z1773,Z1773⟩⟩,⟨⟨(R u71 Z368 71),Z2276,Z4112,(R u71 Z368 71)⟩,⟨Z787,Z2681,Z787,Z787⟩,⟨(R u31 (R u27 Z1358 27) 31),Z3319,(R u31 (R u27 Z1358 27) 31),(R u31 (R u27 Z1358 27) 31)⟩,⟨(R Z1870 u98 98),Z3945,(R Z1870 u98 98),(R Z1870 u98 98)⟩⟩,⟨⟨(R u27 Z496 27),Z2362,Z4131,(R u27 Z496 27)⟩,⟨(R u27 (R u20 Z919 20) 27),Z2830,(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1535,Z3635,Z1535,Z1535⟩,⟨Z2028,Z3971,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z2166 u105 105) u122 122),Z4050,(R u20 Z157 20)⟩,⟨Z628,Z2432,(R Z4159 u60 60),Z628⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59) u185 185),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z1606,Z3901,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z330 71),Z2257,Z4074,(R u71 Z330 71)⟩,⟨Z765,(R Z2487 u128 128),Z765,Z765⟩,⟨(R u20 Z1200 20),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z1814 u97 97),Z3930,(R Z1814 u97 97),(R Z1814 u97 97)⟩⟩,⟨⟨(R u26 Z443 26),Z2329,Z4117,(R u26 Z443 26)⟩,⟨Z794,(R u54 (R u37 Z2710 37) 54),Z794,Z794⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z3353,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3952,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u27 Z503 27),Z2368,Z4136,(R u27 Z503 27)⟩,⟨(R u27 (R u20 Z926 20) 27),Z2839,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1542,Z3665,Z1542,Z1542⟩,⟨Z2048,Z3976,Z2048,Z2048⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z2060,Z4002,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2374,Z4142,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R (R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52) u148 148),Z2858,(R (R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52) u148 148),(R (R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52) u148 148)⟩,⟨(R u31 Z1556 31),Z3756,(R u31 Z1556 31),(R u31 Z1556 31)⟩⟩,⟨⟨Z163,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4058,Z163⟩,⟨Z702,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4164,Z702⟩,⟨(R u71 Z1171 71),(R (R Z3102 u122 122) u123 123),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1657 u95 95) u128 128),Z3916,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),Z2263,Z4104,(R u7 Z339 7)⟩,⟨Z774,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z774,Z774⟩,⟨Z1212,(R u31 Z3226 31),Z1212,Z1212⟩,⟨(R u34 Z1831 34),Z3935,(R u34 Z1831 34),(R u34 Z1831 34)⟩⟩,⟨⟨(R u26 Z454 26),Z2339,Z4124,(R u26 Z454 26)⟩,⟨Z802,(R u54 Z2762 54),Z802,Z802⟩,⟨(R (R Z1497 u95 95) u125 125),Z3386,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3958,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2074 57),Z4009,(R u7 (R u1 Z100 1) 7)⟩,⟨Z596,Z2389,Z4146,Z596⟩,⟨Z1058,Z2904,Z1058,Z1058⟩,⟨(R u31 (R u27 Z1564 27) 31),Z3825,(R u31 (R u27 Z1564 27) 31),(R u31 (R u27 Z1564 27) 31)⟩⟩,⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z2217 u105 105) u123 123),Z4063,(R (R Z270 u5 5) u38 38)⟩,⟨(R u31 (R u7 Z722 7) 31),Z2466,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R u20 Z1189 20),(R u57 Z3110 57),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u50 (R u34 Z1732 34) 50),Z3921,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩⟩,⟨⟨(R u71 Z365 71),Z2268,Z4109,(R u71 Z365 71)⟩,⟨Z778,(R Z2645 u123 123),Z778,Z778⟩,⟨Z1224,(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z1224,Z1224⟩,⟨(R Z1867 u98 98),Z3939,(R Z1867 u98 98),(R Z1867 u98 98)⟩⟩,⟨⟨Z479,Z2348,Z4128,Z479⟩,⟨(R u113 (R u65 Z856 65) 113),(R u54 (R u50 Z2771 50) 54),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1529,Z3469,Z1529,Z1529⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3965,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z4014 u60 60),(R u71 (R u65 Z126 65) 71)⟩,⟨Z606,Z2418,Z4151,Z606⟩,⟨(R Z1124 u118 118),(R Z2910 u128 128),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u31 (R u27 Z1571 27) 31),Z3896,(R u31 (R u27 Z1571 27) 31),(R u31 (R u27 Z1571 27) 31)⟩⟩,⟨⟨(R u71 Z320 71),Z2252,Z4070,(R u71 Z320 71)⟩,⟨(R u71 Z749 71),(R Z2484 u128 128),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u20 Z1195 20),(R u57 Z3123 57),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z1787 u33 33),Z3925,(R Z1787 u33 33),(R Z1787 u33 33)⟩⟩,⟨⟨Z386,(R u37 Z2294 37),Z4113,Z386⟩,⟨Z788,Z2690,Z788,Z788⟩,⟨(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z3321,(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z3948,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩⟩,⟨⟨Z497,Z2365,Z4132,Z497⟩,⟨(R u20 Z921 20),Z2832,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1536,Z3645,Z1536,Z1536⟩,⟨Z2029,Z3972,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R (R Z2167 u98 98) u105 105) u122 122),Z4053,(R u20 Z158 20)⟩,⟨Z635,Z2433,Z4160,Z635⟩,⟨(R u7 Z1139 7),Z3098,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3902,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z332 71),Z2259,Z4075,(R u71 Z332 71)⟩,⟨Z769,(R u121 (R u113 Z2525 113) 121),Z769,Z769⟩,⟨(R u20 Z1201 20),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1817 u97 97),Z3931,(R Z1817 u97 97),(R Z1817 u97 97)⟩⟩,⟨⟨Z444,Z2330,Z4118,Z444⟩,⟨Z796,(R u54 (R u50 Z2754 50) 54),Z796,Z796⟩,⟨Z1447,Z3373,Z1447,Z1447⟩,⟨(R u101 Z1933 101),Z3953,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R (R Z540 u73 73) u91 91),Z2369,(R Z4137 u60 60),(R (R Z540 u73 73) u91 91)⟩,⟨(R (R Z964 u84 84) u91 91),Z2841,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1546,Z3670,Z1546,Z1546⟩,⟨Z2049,(R Z3977 u60 60),Z2049,Z2049⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2294913 ok2294913)
