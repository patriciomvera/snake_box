import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2450390 : Store4 := (node (node (node (node (node (lf 155653) (lf 127005875298467) (lf 123709622509769) (lf 3342667)) (node (lf 918820095555379332) (lf 132503030849705) (lf 131407143297191) (lf 105563585773596)) (node (lf 100615985488019) (lf 69823350956063) (lf 9372026984762365821102) (lf 14362001475)) (node (lf 53330676293663) (lf 1925339) (lf 572024230268092478) (lf 53330676293663))) (node (node (lf 4630814725) (lf 6789194545579406164104) (lf 1843357) (lf 10200743943)) (node (lf 2214731785) (lf 417811) (lf 7584129065) (lf 109962437656616)) (node (lf 119309428072601) (lf 565315) (lf 1007715) (lf 125357748158536)) (node (lf 123705863938201) (lf 1695943) (lf 17248821441) (lf 123705863938201))) (node (node (lf 1122439) (lf 3288703013) (lf 9371954918371161194702) (lf 1105999)) (node (lf 10403111059) (lf 531454995955236886) (lf 62129722712165) (lf 117659287601196)) (node (lf 14698111123) (lf 1026932878649893058) (lf 1108019663920054450) (lf 123159664394326)) (node (lf 6778298403) (lf 132505178546321) (lf 3244303) (lf 6778298403))) (node (node (lf 110512261111941) (lf 16040468655) (lf 15772475619) (lf 100065759117336)) (node (lf 86321931657349) (lf 101717040758936) (lf 1957999) (lf 139650191573046)) (node (lf 2080595991) (lf 7969930299079227113608) (lf 16577781975) (lf 2080595991)) (node (lf 1026913085091496068) (lf 531476438915366982) (lf 3244331) (lf 1026913085091496068)))) (node (node (node (lf 1204357) (lf 8486322024707295297670) (lf 123159866687688) (lf 3244383)) (node (lf 647215) (lf 132503030833321) (lf 1108012517094375590) (lf 10469629980)) (node (lf 7895918115861830975622) (lf 1581121) (lf 62129856716849) (lf 15301640259)) (node (lf 53330676293661) (lf 14027432133) (lf 140754603131118) (lf 53330676293661))) (node (node (lf 13221568645) (lf 828759099802173576) (lf 69825498701915) (lf 11274616839)) (node (lf 5436219409) (lf 12282388643) (lf 925769) (lf 123156577386536)) (node (lf 7969822186296669536392) (lf 1630403) (lf 679987) (lf 14362001487)) (node (lf 123708011454617) (lf 62128917192781) (lf 3195139) (lf 123708011454617))) (node (node (lf 1122313) (lf 792728653582860428) (lf 53332689952801) (lf 15033171975)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 132507057873069) (lf 131952938975276)) (node (lf 2214830101) (lf 56630687899719) (lf 974951) (lf 139652339056726)) (node (lf 3020201989) (lf 712787) (lf 3211543) (lf 3020201989))) (node (node (lf 110512261243017) (lf 1450033) (lf 6778560549) (lf 109961363914776)) (node (lf 30238650343447) (lf 1458330) (lf 69826438324327) (lf 12885549120)) (node (lf 6375858207) (lf 972891882211803272) (lf 8523833451) (lf 6375858207)) (node (lf 30239724216359) (lf 122610110882003) (lf 3178813) (lf 30239724216359)))) (node (node (node (lf 1335431) (lf 97318121824421) (lf 1827035) (lf 3211631)) (node (lf 1433745) (lf 106114751733905) (lf 843877) (lf 125354795368476)) (node (lf 17593863946260) (lf 141300197695665) (lf 1153054011731837104) (lf 16107044931)) (node (lf 53330676293649) (lf 15906480325) (lf 17249067249) (lf 53330676293649))) (node (node (lf 13221666949) (lf 11745468587) (lf 69825364451415) (lf 12214255623)) (node (lf 11879587985) (lf 417829) (lf 1925227) (lf 139649252048936)) (node (lf 1270031589472165906) (lf 5167980613) (lf 2007251) (lf 15301640271)) (node (lf 6644097059) (lf 62128917192721) (lf 3350935) (lf 6644097059))) (node (node (lf 40133852274697) (lf 1062946280693858444) (lf 6510215200) (lf 15435874311)) (node (lf 172051) (lf 1107986675685179542) (lf 132507057823917) (lf 109963377180726)) (node (lf 10537361549) (lf 8486430125394151096454) (lf 8523800663) (lf 139653010145376)) (node (lf 125905424130211) (lf 14430134419) (lf 3162395) (lf 125905424130211))) (node (node (lf 9887797121270329483268) (lf 35737416572945) (lf 1099008066820260004) (lf 123155503644696)) (node (lf 84022336846697872777953286) (lf 532509) (lf 132507192090855) (lf 125357211287616)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 2105581) (lf 14966595743)) (node (lf 56628540203047) (lf 122609976631447) (lf 3178821) (lf 56628540203047)))) (node (node (node (lf 873787397950718084) (lf 97318121824393) (lf 14698569883) (lf 3342703)) (node (lf 1695919) (lf 8855234388183685070992) (lf 843849) (lf 94569274638376)) (node (lf 101715094462613) (lf 140750441873568) (lf 1153054011597390000) (lf 13422420040)) (node (lf 106113677910169) (lf 647239) (lf 141304358904001) (lf 106113677910169))) (node (node (lf 73735) (lf 15772016811) (lf 140202833862875) (lf 1105987)) (node (lf 1812111379) (lf 34638307680279) (lf 15906726059) (lf 13087637548)) (node (lf 10671595675) (lf 125907840344261) (lf 2023603) (lf 16107044943)) (node (lf 8338730055520019054755) (lf 132506252353741) (lf 3326217) (lf 8338730055520019054755))) (node (node (lf 92918464454789) (lf 7449468967) (lf 6913040483) (lf 17046757502)) (node (lf 204821) (lf 101717107875993) (lf 15906676941) (lf 123157516910646)) (node (lf 1302559) (lf 40136939708425) (lf 7986667575) (lf 131956831289446)) (node (lf 125905424130181) (lf 5503483924) (lf 3178785) (lf 125905424130181))) (node (node (lf 112710479126669) (lf 97318524526761) (lf 1099008066820014244) (lf 139648178307096)) (node (lf 118207768879251) (lf 35738356211759) (lf 140203907735727) (lf 13422362691)) (node (lf 1318945) (lf 1794255) (lf 69827243532351) (lf 1318945)) (node (lf 127004935774371) (lf 9076798002144061571222) (lf 3342663) (lf 127004935774371))))) (node (node (node (node (lf 286725) (lf 127005875364007) (lf 123709622509721) (lf 3342673)) (node (lf 918828891648401540) (lf 132504104607919) (lf 1108016365720846534) (lf 10469531676)) (node (lf 118209782145171) (lf 69823216672815) (lf 9372026984762097385646) (lf 14362894422)) (node (lf 35736342732825) (lf 1053962173398220994) (lf 572022031244836926) (lf 35736342732825))) (node (node (lf 9463472261) (lf 828759099802173604) (lf 1679517) (lf 10201653272)) (node (lf 3288473609) (lf 3691405347) (lf 827465) (lf 11274936360)) (node (lf 6789122479188201341064) (lf 581699) (lf 1007699) (lf 126457259802696)) (node (lf 106113677893777) (lf 1827023) (lf 141303419248833) (lf 106113677893777))) (node (node (lf 1237127) (lf 7315234853) (lf 8265145767599913156766) (lf 1695879)) (node (lf 12013723795) (lf 531458844581478422) (lf 62129722662989) (lf 123156845821996)) (node (lf 981871590655615122) (lf 918844288368394372) (lf 2007269) (lf 125358687682646)) (node (lf 3020234789) (lf 8265082710607389065360) (lf 3260687) (lf 3020234789))) (node (node (lf 92919001391241) (lf 11745452199) (lf 15504007331) (lf 105563317338136)) (node (lf 85771907383428) (lf 105565532782744) (lf 69826572574827) (lf 12885450816)) (node (lf 6375596059) (lf 936859236700815496) (lf 16577781943) (lf 6375596059)) (node (lf 1026915284316102788) (lf 531476438915366934) (lf 3309867) (lf 1026915284316102788)))) (node (node (node (lf 1335429) (lf 1384489) (lf 123159866687640) (lf 3277151)) (node (lf 9961593105864873607174) (lf 106114751766673) (lf 1108016365720617126) (lf 13892812828)) (node (lf 7896026205551422750854) (lf 4362592289) (lf 62129722499121) (lf 15302418532)) (node (lf 35736342700049) (lf 1712333) (lf 140754603131102) (lf 35736342700049))) (node (node (lf 11074117765) (lf 828759099802157192) (lf 69825498701911) (lf 11275395112)) (node (lf 9731940489) (lf 12282388627) (lf 925737) (lf 125355600674856)) (node (lf 7969822190145161576584) (lf 1728707) (lf 549504032302579762) (lf 14362992726)) (node (lf 123708011454609) (lf 53331750395921) (lf 3227907) (lf 123708011454609))) (node (node (lf 13745036271621) (lf 1062946280693907620) (lf 6510329936) (lf 15033491552)) (node (lf 1220629) (lf 1107986675685277862) (lf 15906726117) (lf 139649520484396)) (node (lf 144131132739452940) (lf 98531217785703672605851654) (lf 974935) (lf 125359358771296)) (node (lf 6778363941) (lf 745555) (lf 3227927) (lf 6778363941))) (node (node (lf 6198790635083801870468) (lf 35737416622121) (lf 59930162274341) (lf 10201194520)) (node (lf 47832447000599) (lf 1392794) (lf 69826438324271) (lf 13893107776)) (node (lf 3468267126628559306774) (lf 647245) (lf 8523833435) (lf 3468267126628559306774)) (node (lf 56628540153895) (lf 119311441748167) (lf 3244349) (lf 56628540153895)))) (node (node (node (lf 1335443) (lf 101716168335525) (lf 1794259) (lf 3244399)) (node (lf 1302663) (lf 132504104607913) (lf 6913040425) (lf 126454307012636)) (node (lf 13745371906056) (lf 141300197630113) (lf 1085498367919390896) (lf 16107724912)) (node (lf 87045020344130017658339344) (lf 1941709) (lf 17249067233) (lf 87045020344130017658339344))) (node (node (lf 13221798021) (lf 11611234467) (lf 105784551419033653416149022) (lf 12214919222)) (node (lf 14027202705) (lf 303125) (lf 4501501009324950700074) (lf 100067101294636)) (node (lf 1270064574955225115) (lf 6778593349) (lf 2007219) (lf 15302516836)) (node (lf 11208532131) (lf 101553901283135817486237712) (lf 3178761) (lf 11208532131))) (node (node (lf 40134926082057) (lf 1433647) (lf 15101321425) (lf 15436144742)) (node (lf 15944596496389) (lf 1107986125593821334) (lf 16175177933) (lf 12214460470)) (node (lf 10805813397) (lf 8486466157489704943750) (lf 8523800631) (lf 126459138850916)) (node (lf 125905692565667) (lf 981902380672499858) (lf 3195163) (lf 125905692565667))) (node (node (lf 86321394720901) (lf 62126769446953) (lf 1062975421309026468) (lf 125354526933016)) (node (lf 84023517438318590189256710) (lf 4362444829) (lf 140203907735787) (lf 126456722931776)) (node (lf 10671579287) (lf 1679555) (lf 2007277) (lf 10671579287)) (node (lf 88859811084653856798556166) (lf 122609976533143) (lf 3195205) (lf 88859811084653856798556166)))) (node (node (node (lf 2483101701) (lf 101716168335497) (lf 1843419) (lf 3252619)) (node (lf 927837191354318982) (lf 1466419) (lf 843817) (lf 100066832859176)) (node (lf 88520954929289) (lf 140750441808032) (lf 1007735) (lf 13893173320)) (node (lf 123708011454623) (lf 778319) (lf 141304358772929) (lf 123708011454623))) (node (node (lf 188423) (lf 15771984035) (lf 140202833862871) (lf 1597575)) (node (lf 3025491222364862709779) (lf 279253416822489110) (lf 16040943787) (lf 109962706092076)) (node (lf 10537361555) (lf 112713432342661) (lf 1859795) (lf 16107823216)) (node (lf 1351717) (lf 132505178579089) (lf 3244301) (lf 1351717))) (node (node (lf 110510650499205) (lf 7449600047) (lf 7181475939) (lf 85772107743256)) (node (lf 237589) (lf 106115288604825) (lf 15906676909) (lf 125356540198966)) (node (lf 2214846487) (lf 44535120437257) (lf 17114783975) (lf 139653412798566)) (node (lf 125905692565637) (lf 5503483924) (lf 3244321) (lf 125905692565637))) (node (node (lf 112711552868493) (lf 106114751783085) (lf 1892455) (lf 92369446043676)) (node (lf 100615985504407) (lf 35738356211743) (lf 140203773485287) (lf 13423370312)) (node (lf 53328528793629) (lf 1925327) (lf 572024230805094494) (lf 53328528793629)) (node (lf 100617059377319) (lf 9076770979996205891734) (lf 3162443) (lf 100617059377319))))) (node (node (node (node (lf 9518817198302440767492) (lf 6715398561535624495238) (lf 119311441666201) (lf 3162463)) (node (lf 647185) (lf 106114751766697) (lf 1108016365720846502) (lf 13087506460)) (node (lf 118209782210711) (lf 69823216672799) (lf 9372022478413690945710) (lf 15033172035)) (node (lf 53328528777241) (lf 1679437) (lf 141304358887647) (lf 53328528777241))) (node (node (lf 10000343173) (lf 792726454291169416) (lf 123159933714588) (lf 10469212167)) (node (lf 5435957257) (lf 3691405331) (lf 827433) (lf 13892911144)) (node (lf 7969714099905612644488) (lf 680003) (lf 1007667) (lf 131954818023496)) (node (lf 123708011454621) (lf 1958095) (lf 1157564758318907584) (lf 123708011454621))) (node (node (lf 1368199) (lf 3984712917445207425036) (lf 9371954918371161129118) (lf 14362001415)) (node (lf 14161207443) (lf 100617327796375) (lf 62129722662957) (lf 125355869110316)) (node (lf 1286173) (lf 1026932878448541828) (lf 2023543) (lf 126458199326806)) (node (lf 2751766533) (lf 8855446076609906966672) (lf 3293455) (lf 2751766533))) (node (node (lf 110511187435657) (lf 16040452267) (lf 15772442787) (lf 10201096216)) (node (lf 1237015) (lf 12013887643) (lf 69826572574823) (lf 13087801408)) (node (lf 4228112407) (lf 972888033719779464) (lf 16577650871) (lf 4228112407)) (node (lf 1368103) (lf 531472590289027094) (lf 3178801) (lf 1368103)))) (node (node (node (lf 1597573) (lf 22542605918217) (lf 123159866572952) (lf 3318163)) (node (lf 1187975) (lf 132504104607917) (lf 9076870067985174806694) (lf 117658213859356)) (node (lf 1253401) (lf 35738289045536) (lf 508967238280806448) (lf 15435874371)) (node (lf 53328528744465) (lf 15906513101) (lf 140754603065566) (lf 53328528744465))) (node (node (lf 13221601413) (lf 1400875) (lf 53332690001951) (lf 11543085063)) (node (lf 14026940557) (lf 1466531) (lf 7583899689) (lf 126455112319016)) (node (lf 7969822190145161560200) (lf 1859779) (lf 2023669) (lf 15033172047)) (node (lf 8264866511433774596240) (lf 62128917192777) (lf 3252619) (lf 8264866511433774596240))) (node (node (lf 22541666164741) (lf 1062946280693907596) (lf 6510329888) (lf 15301640199)) (node (lf 1677893651) (lf 1107986675685277846) (lf 15906726061) (lf 105565330604086)) (node (lf 10805813403) (lf 127008023060679) (lf 974903) (lf 126458870415456)) (node (lf 6778298373) (lf 679955) (lf 3277079) (lf 6778298373))) (node (node (lf 7379382255801213173892) (lf 62126769446959) (lf 130307497435301) (lf 13892780056)) (node (lf 47832446984211) (lf 11946770586) (lf 69826438291503) (lf 117660629778496)) (node (lf 10805829787) (lf 745551) (lf 17248985325) (lf 10805829787)) (node (lf 30239724199971) (lf 122610110881991) (lf 3277119) (lf 30239724199971)))) (node (node (node (lf 1597587) (lf 92919941079177) (lf 1794203) (lf 3285391)) (node (lf 1433759) (lf 132503030800529) (lf 925799) (lf 131951865233436)) (node (lf 17593863946248) (lf 106115221553312) (lf 9445818464107209818288) (lf 17046683715)) (node (lf 88521357631641) (lf 1679501) (lf 17249067201) (lf 88521357631641))) (node (node (lf 7231862348606289805445) (lf 15772000427) (lf 105785658223678075989245982) (lf 12885426183)) (node (lf 7674638256168252833928) (lf 3355738132) (lf 16040960235) (lf 105564659515436)) (node (lf 1270064574955216914) (lf 6778626117) (lf 2023651) (lf 15435874383)) (node (lf 11476983971) (lf 132505178579145) (lf 3211529) (lf 11476983971))) (node (node (lf 79791760605864921497911300) (lf 3288719399) (lf 15101321377) (lf 16107044871)) (node (lf 1946361877) (lf 106115288719529) (lf 16175177901) (lf 13893025846)) (node (lf 10805813389) (lf 1646665) (lf 7986798679) (lf 131956697071716)) (node (lf 95119098552453) (lf 671812) (lf 3244315) (lf 95119098552453))) (node (node (lf 95117487743109) (lf 62126769446929) (lf 1099004218327990436) (lf 126454038577176)) (node (lf 84023517546408279781031942) (lf 368669) (lf 140203907735783) (lf 131954281152576)) (node (lf 14966579355) (lf 1794253) (lf 17181868268) (lf 14966579355)) (node (lf 96218610196643) (lf 9076798002144061571270) (lf 3211591) (lf 96218610196643)))) (node (node (node (lf 4630585349) (lf 101716705222821) (lf 1794205) (lf 3187075)) (node (lf 1187857) (lf 450611) (lf 925797) (lf 105564391079976)) (node (lf 119307817394327) (lf 1153027619828400288) (lf 974931) (lf 117661166649416)) (node (lf 88521223381137) (lf 909391) (lf 17248952545) (lf 88521223381137))) (node (node (lf 319495) (lf 1053937981860438178) (lf 140202699612375) (lf 13422362631)) (node (lf 10403094675) (lf 531458844581576742) (lf 1071986469458690218) (lf 11543371820)) (node (lf 14698127515) (lf 125907571875973) (lf 1859763) (lf 17046683727)) (node (lf 2751766563) (lf 132506252353737) (lf 3162383) (lf 2751766563))) (node (node (lf 92919001325701) (lf 4058562945784431853606) (lf 15504023779) (lf 92369177608216)) (node (lf 172037) (lf 105565532897448) (lf 15906480301) (lf 126456051843126)) (node (lf 4228128799) (lf 110514274869385) (lf 17114783959) (lf 139654083887216)) (node (lf 774711505958748292) (lf 557076) (lf 3277089) (lf 774711505958748292))) (node (node (lf 95118293049477) (lf 132503030849709) (lf 61029808136231) (lf 94568469331996)) (node (lf 118208171548823) (lf 69823350956087) (lf 140203773452463) (lf 1597519)) (node (lf 35736342749209) (lf 1794243) (lf 572024230805094462) (lf 35736342749209)) (node (lf 127005338443943) (lf 9076798002144061472918) (lf 3195211) (lf 127005338443943))))) (node (node (node (node (lf 1106053) (lf 8486285992611741450374) (lf 123709622395033) (lf 3211615)) (node (lf 647199) (lf 97318390276241) (lf 1071983720075411622) (lf 109961632350236)) (node (lf 6715326495144419672198) (lf 11732696719070564040734) (lf 1974385) (lf 15033983072)) (node (lf 53328528777233) (lf 5436448837) (lf 1153061708850118878) (lf 53328528777233))) (node (node (lf 11074084997) (lf 828755251310133384) (lf 1826911) (lf 10470088732)) (node (lf 5436088337) (lf 1499315) (lf 6778593321) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 1614019) (lf 811091) (lf 139651399532616)) (node (lf 106113677861009) (lf 1712209) (lf 3187075) (lf 106113677861009))) (node (node (lf 1630343) (lf 97318390292645) (lf 1843297) (lf 14362402902)) (node (lf 14161240211) (lf 135801968320663) (lf 16175177963) (lf 126455380754476)) (node (lf 18143888236565) (lf 1630279) (lf 1040503) (lf 131955757547606)) (node (lf 6778331173) (lf 1728595) (lf 3326223) (lf 6778331173))) (node (node (lf 110512261177481) (lf 16040452263) (lf 1876069) (lf 13087473688)) (node (lf 30238247673875) (lf 1458346) (lf 69826572574767) (lf 109964048269376)) (node (lf 6375596055) (lf 972891882211819656) (lf 1144050110474928310) (lf 6375596055)) (node (lf 30239321546787) (lf 531476438915268630) (lf 3309873) (lf 30239321546787)))) (node (node (node (lf 1204359) (lf 26940786647049) (lf 549490837693284378) (lf 3342687)) (node (lf 1302673) (lf 132503030833297) (lf 7584145509) (lf 123155772080156)) (node (lf 18143619768341) (lf 106115288670369) (lf 1153054011731837136) (lf 15436636262)) (node (lf 53330676293657) (lf 1679557) (lf 140204243271902) (lf 53330676293657))) (node (node (lf 11074183301) (lf 1342097980676988962) (lf 69825498701855) (lf 11543830572)) (node (lf 11879456905) (lf 1466515) (lf 598057) (lf 131952670539816)) (node (lf 1269787) (lf 1613893) (lf 2007267) (lf 15034081376)) (node (lf 2617548835) (lf 53331750363153) (lf 3326211) (lf 2617548835))) (node (node (lf 22541666230281) (lf 1062944631225090188) (lf 53332622835744) (lf 15301927012)) (node (lf 1946329107) (lf 9076626847213796245654) (lf 16175177957) (lf 13087719478)) (node (lf 10537361557) (lf 7896134315035445444742) (lf 8523800679) (lf 131956428636256)) (node (lf 95119098552483) (lf 14698602707) (lf 3326231) (lf 95119098552483))) (node (node (lf 1155085) (lf 62126769446957) (lf 1099008066820260036) (lf 117657945423896)) (node (lf 47832447049751) (lf 532525) (lf 110620845065368920025317422) (lf 123158187999296)) (node (lf 10805829783) (lf 876623) (lf 2105589) (lf 10805829783)) (node (lf 56628540137507) (lf 122610110881943) (lf 3350935) (lf 56628540137507)))) (node (node (node (lf 1597603) (lf 101716705222823) (lf 14967070875) (lf 3309935)) (node (lf 1695903) (lf 132504104607889) (lf 7584145449) (lf 139648446742556)) (node (lf 17593863929864) (lf 140750441873584) (lf 1153054011731607728) (lf 17047249022)) (node (lf 106113677910173) (lf 663631) (lf 141304358904033) (lf 106113677910173))) (node (node (lf 1105927) (lf 11745452195) (lf 123710025195735) (lf 12886007872)) (node (lf 1543675923) (lf 1499191) (lf 15906726115) (lf 11543273516)) (node (lf 87421711769747) (lf 97926681079912863791333380) (lf 2023635) (lf 15436734566)) (node (lf 12013854883) (lf 114912724066449) (lf 3227913) (lf 12013854883))) (node (node (lf 84122371432581) (lf 4228243495) (lf 9445746397715736690848) (lf 16107233392)) (node (lf 1946361877) (lf 106115288719513) (lf 132507057627309) (lf 117659958689846)) (node (lf 720662262378037388) (lf 44535120453701) (lf 7986798647) (lf 139653278580836)) (node (lf 125905692598437) (lf 671764) (lf 3326235) (lf 125905692598437))) (node (node (lf 95118293082253) (lf 91882494582086001678942224) (lf 9003074083391570215076) (lf 131951596797976)) (node (lf 100615582834835) (lf 173727132516380) (lf 132507192058031) (lf 139650862661696)) (node (lf 14966579351) (lf 1925325) (lf 2089087) (lf 14966579351)) (node (lf 100616656707747) (lf 8191327264458147414166) (lf 3227975) (lf 100616656707747)))) (node (node (node (lf 4630683653) (lf 97318121808009) (lf 1843405) (lf 3219847)) (node (lf 5435957261) (lf 417827) (lf 7584129097) (lf 13087604776)) (node (lf 119309428007061) (lf 1153027619828400288) (lf 974899) (lf 123158724870216)) (node (lf 106113677893785) (lf 1712335) (lf 17248952513) (lf 106113677893785))) (node (node (lf 581639) (lf 1417261) (lf 140202699579551) (lf 13422878792)) (node (lf 14161191059) (lf 531458844581576726) (lf 1941613) (lf 13892943916)) (node (lf 14698143899) (lf 125907840311429) (lf 1728691) (lf 17047347326)) (node (lf 3020202019) (lf 123709085524113) (lf 3211535) (lf 3020202019))) (node (node (lf 110511187370117) (lf 11879702695) (lf 15772459235) (lf 94568200896536)) (node (lf 86321931657363) (lf 105565532897432) (lf 8855504637150434525356) (lf 131953610063926)) (node (lf 6375612447) (lf 972891882211819716) (lf 17114783927) (lf 6375612447)) (node (lf 1026915284316102818) (lf 1761367) (lf 3211559) (lf 1026915284316102818))) (node (node (lf 112711552966797) (lf 106114751783081) (lf 4353927053985891008550) (lf 100066027552796)) (node (lf 118209782161559) (lf 69823350956079) (lf 8855513644349823500462) (lf 1695939)) (node (lf 53328528793625) (lf 1925315) (lf 572024230804963390) (lf 53328528793625)) (node (lf 127005875314855) (lf 9076798001593970114710) (lf 3244363) (lf 127005875314855))))))
set_option maxRecDepth 524288 in
private def p2450390 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7e1d287de8eff00e43bf4771865a1dc23eec5610fb922c614688b09007133440147f98b221fe245ac2a70fad1e7e16a879e81e300ec07841f3807a07ca1d9c39707650cde190833689df0e742774435873610d2219c39b0865015601c8054869700fc1a540f5807603d2079c03b01e521fe1cf887e84c30e941304343864e0d0a035c04100d501b6020806c87870e7c1e143c5873e0f12084c0430211042e021810a820f010c083477984c61de2103c045040d13fe1d284fe840b01141024209808a0822222c3a308890f4e19583d286830c9c1a04501874a1402281c3a50a05110e1d1844288830e8c220435386520d4a1a7c329069d14161d2850486a30ca41a8485584ca215205ec14f0179160e1d185828f0b010c3c248b38ac20d342414839869a20e23f1c5cd0b87170c0454005800a1f8c2e448b18b320c6a457c55f0b1d22b61e6852a915714d429684768b5316a400248a9894a12ac3aa48a78a660b9a3bdc13b05d109f6147827d0135184611982e68bfb01943bd437186e213bc2fe861f0c211f0e15386b505ae0adc2b280ff0f8504162b281050599229602180450cb2157c169451589f21452451c09b11430a9c02180450591227e153889d846a0b9a3ecc2a70fb1226e32e81c70ce522661c583930a29225e06c8110912b0364418489380ba048a448c14d05d1223e25a84b9111e1622446c88d0635223e29c82e6911b0a0c2cc85fb02720bac1748539055a21542c4488b88960d5c1f048898c8e109c1fb48878aba163a442c4e10919176604581930b7a18742ec488389a2075c23943fd89c214421fbc3f70a6e0ff2440c561069a0ff230ac0d907ad170e30a85c290ff0e2c1e2487d837620c240fc547103d21ee0e386c490db21b41ee4879853a07aa43bc41505d121d62a5854d0dad1dee1e0877a90e701dc0ab4345864e0d1222ac4550eee21c627c858c90df0f241ea486d865e11ca435c07d03aa093a434c0e50b011ef616682cb01f61ef2433c1fb0595219624a84a90e45104e209841107e9218e070812c90c3072c0e186aa8f031e0425784990d591e063c086a090bf18ac257863e90bb036c412479d85221e7242dc0ff025511e6296858688e711e4297847290b30f241f247fb80c21fea42bc45d108d215625d823c90a7150c0ec847090a308cc0dc47e98a5a14bc3f4484f81b2036c0c9484d80d208a2425c32f07a9212607381128b6f186c2db48478ab613d424147fd865614c42ba84130ff9211616a87a490870fec1fe83cf0889210614283168c0318041b8483f853a0b0241ec0d5022d20ee06c8116907301a41b248378a460f5a41ac0e901ce16b2419c1c70ee520c615a852907ad20be0758559057d20b6145827b013520ae0c284508b7f16fc045482989ba1312413c1ff059520961e483d680a7035c0294823875a1142410c103059d207e2a686e08bff17fc1b8481d81fe0fea40dc18f0221206606d881786660f7240ac0ff0599014e0c2805290270cbc1ee405380a6045a408c0ff101f0b64166480d81b20f62405c2930a31202608d8220900f07dc16544c580fe0942122c4c504891dc622f8770900b0cf423a4803846a093a3f7c45d0fdd20060ec822708e211d41c880290685155e22e85610f2d07ae2ab81ea8fff00ec01e82c083c70a9c17441df83be002c0f147fd872612e41c140bd817a17b620a8142863b069c14882db06390c1e04583070b8618542f647fb83b2089a058c0b101351fe627987f7898e143a3fac4f108c2120a21bc4370fe70f3c1fa47f1853a0afa3f7c1d108e11fb617e857e85030a0404d47eb88be11ba3f4c1ff09111f9e197878e8bf70a5c141809a84c302c4130809a8b4f169c2fd83708fcb03fc1a683fa8fc7187c2d447e185d2105c2c747df896a140413282e68fbb0d343d9853b0911028e05180a10619160e0ba8417088916061e483e28a37160c28d85808fb7147c292857e8343067c0d086ee8f6306a43d847d98fae1df404d47d784620b9a3eac27f06291f4e2ca85748fa30d341ff47cf8bfa0dc23e6c6f1099e1bd23e5c5930f9310ec2ae858a8f8f0a9c3be47c5885615fa3e1c2cd0d651f060b682e88f7f08a40d9822a8f7b07ec04d47bb850208a23dcc1d1044d1ede26d84708f6b133c23847b3869a15841fd47b18b420c7a3d7c1f705520b3a3d6c55f0b111eae00c832706520d923d4c54d0f4f0a7415e47a583f61e8e164853905a11e860fb82a905911e7e13f81fb04511e7613f809a8f3713542ba4799877a168c28c4797869a12222e9c61f0ba51e563ca828505121bd23cac6b505261b223c9c54309b615d23c8c1d704491e3e1e483d88f1b164c377478b82ea050a3c4c08b06e216fc30f85fc8f0f0624226478582e603040834783885611323c0c49b0e451dfe04580550b7a18742d9477d82720ba22e3c07704a116c604585b10b8d1dee03b80b48ef306d41044777833606ac04d41eb83d60af23bac29500c608a22d6c005011616a430f85be8b5700142d685aa8ee70a7415a47718836107c1c1476f866a1db600283710b56186c2ff45af800a16c42d745e5811609dc2de861d0bc91dae0ff82288ed30ccc1ea437f86fe00623b3c0eb07c910b6077842d05f61d961f18529057d1d8e1d484508ec31d843a984950ea91d8624e84910eb11d7e36d849d0dbd) (ReplayFast.packedGroup 6 0xc6413f8974804b002c012802f006208ac23a825f08ba08224d3c3af032211424d2c42b0f8a148c1f0499786ee265a4d1c043008a0b3a4d0c223004e08a24cfc28700b226760ea822a900f0aa4403499b80c20cf41b14109818204222a7c54f05fe13b42be499980c20764115438d871a0f124cbc38108492656270848693270d341b2499189f21622284c069045505ce4658509096504260b98108887310e42c5498f85520804167498d824e0094095498b85520ca2057c223015e089a410c2ab1041262622e81d903a20ca424448c58d1623123f6c5470fd902c60b680b0930f136c3e9420d841a0b02260c46b09820f2c1ec4985875a112a168c2db052209fc04d80fb05a113f62ad84fc8f630b6c14287b089fb13f42c4476b85b21daa4c1c12d02de04a24c0c59112e525fe0e085aa92fb11744bdc54308dd25d60d1897492f313c423088b292ef13c4230848492eb065c04d408382ae0e54041494d8a8625321fec3fd0965259e2af8319062e259c13045878876165c2c3497389ea156c2c4482f853a20ba4b8c1e903ce16b2106c20d022525be0bb810692db1044222496b870e1e224b4c2fd0aa61e9a085c1770215259e0b8858a92cb0bfc180878889c7139c2718788805f0094017822681e302dc078481d8a7614d440e49638552158c10082d292c30eb4227495f8a12232c2b4857c92bb0fec421853f020925464a8846e92af15a44ab495b87920f824acc7db0579255e2b5878892ab0124134822092a711842a048cb8762232a4a8c0330685253e0c7830c929b133c2ba494b88ba12224a3c263128d25260e682b48c230ab430849458aa625124a3c1b504790a0614a8280928b0a7417e82be92870a9c16649418bee17fa49fc3bd06d1034e29c853d0905013602680d3022d24f6292857c927708ec0dc493985520aac19342a385460a942d449378856112a49ac551085615ea499c267040924c608183d10f6524be0ad8167089924b62798586925713ac2be4929872e0e6c2254927864a0c841ea47ff8ffe18c2492c45d08e1248e39887090c9a1e223e8c5610fa1248615e88c1057d247e03e80348987061408844c18986130423586010b5e0f3406683d891a32464468491d919a134c37a491b89aa137448b4919899e136448bc73b002e003400a801891a31d5439984d3002e0034468490589aa241248ac54b0b01244e36484cf0d8924460e382b4921f0c1418185be921b05940884115807600e408a490b8b2a16843a8478d8f1a1bda484c9090eba16743a849098b2616443a74907870e0f72482c4db0ea909ce139830c92070cac196854092030e5c1cd844e91ff0ea422548fd8b42167c3a748fb864a0c841ec48d98ac2236247cc72d0b3a1ce247bc8f50dee164437a48f58b2a167c3ae46078b52181c21948f384e2062c186417d82fa059c088440f879610a4207400587920f3400280f491e316fc46785a882bf05740af857e91df0e741cd857a91db1a94476488583ca2212476c00d002e005430f48eb89ca153c2bd48e987960f5a19cc33908dd239e07282d2919b1bac46648c5801a231243dc1c310f523961dc851891c70bfc18085c091c3063c0c1868e91bf1b5400b800d002a1b3a46ec0d707ad236e241848904ce140246cc34d08ba155c24182670a02081425a81b308e11f162a887c491af17042fb834a91ab013c0c6811681770f3407380ba91a71afc36484d31193003446448d1802a1a7a467c3cd07ad233600b8015001a1b9230bc08b0c2e13ba465c3a90f11232600a80170c39231e29d83f4918b005c00a8626918307a446048c3884e1132460c1e7106922fe23a847107220d0a14cc08f053122f62ad84fb090522ee3a584a50d5122e60b980c10215183e2d8860e916f13ec23084bc91630a1c13c88a284670a9c11981cf03ee06e429a82ca911b0b5c3e7831504f620b407d82c88f9f0a1416d831485930a9c16482cd0ac60b9c11982068ef70abc44e80148ef30abc3bd471788be1502389c065078202d2387c13d03c505060a082e88e1709ec14587028e0f14e4174470381361bfe09c82ea891719ec0e38690890f121c29a848a828305041be44d1849a092426484d1002e00340f046fd8b32223200cc65700311bee32586fe8ccf188c33346cf8c661b3a372c6370dc91ae632386fc8d0b194c37d46278c4e1a1234fc64f0d71190e32c869e8c3f18ac30f461d8c5e187230dc63f0c350e0e32183828bdf19042f74329808e0ca231dc0450ef10d4e1d08352869f0e841a7435187420d42306c6430c190d2e1cc832306950e0e31d8382802f005c1c1400d801a0e0a00ac0150705006638980188dff1c1c00c46678cce0062367c6cf00311b9637280188dfb1c0c00c46fb8e1e0062342c68500311ae638580188d3f1c5c00c461f8d3e006230ec6b90031186e37d80188c1b1bfc00c45ef8dfa00621bec37d00310ca6194801886570cac00c437386e60062193c32700310cb619680188baf17bc2eb45cf8bde173a2dcc5ef0b71022e306808a8b97186c2e545f78c3617da302c61f0f9d16a630f85a88be7187c2f945bd8c3a16f22e8c61d0ba1171630e86048117171404545bd8b7a022a2e0c5c101152236458888c8f7b0b643de4835807620d2400c2a705cd168e0068800885b156421644558b4611521b8c39d06e1)) (q (ReplayFast.packedGroup 6 0x25be00a8017001a1a123d6c4fb0f59259e17886928b0f13d42c3495d8c220a9c211889f0cd9247628e8614908f211c4544911802e186a458c6f5098e2472451c2a70a81223625784ab0e49221e26983b50a1d21ee2a3884b85e220b2421c9670f5920b63a884210d2d204620e84cd11d91ff6430887b0d311fee15786fa8fd325bc1fa4097812e2792017c097005d1f6604b89da8f3b025c3ce44d1812e1342058c09701610b4604b82d0820b025c08247bd812e1fea3d8c09712b91dee04b89748503025c140400d812e003200ac09700291dde04b877a8ee3025c416473f812e22c2385c0970e15005e04b80168e6f025c4464455812e115237ec0970df91cce04b87bc8e5f025c451427d812e09f2395c09710851c6e04b87fc8bf7025c2fd46eb812e1dc236ac0970eed1afe04b87d88137025c04d406180c20cec4c946a5883a133428543b78b060fe202dc05b06760edc1b4433f83b60cfc239466d812e21dc00a800d0706240a28fc34d0fd10f6e22e89890b4626b21d2c2650a010e8e28f891087431184264439f808e1eaa1bdc0e5048f0a9c16740c18666203204bc9e7012e1bac352824707420e7c1d180c10e560dec1d2873f05fa1b542b2860d0cda0364185883b0222012407283ff09520f1c38d83db0d170cbc1b143a587460e94443460d8aca0a9c408437b812e1bac17786bf01821cac35283a107460e94178868b0c1a1ccc2a184db06f6075c457855d0daa0a7415f80e507fe14ec1e3884b08ed183624e824686f7091c28387930842169213ac275061903061e483d70792025c37586a50196036406d866d0d161de417786bf0c22183402e807d03aa02664258034812f026406080970cda1cbc395837b0daa159c075829d058207944d2472f8132091c2b089e2812f030404b873e86f7158c39b437985b62802060c3a3074a278204bc0990a72091c1bd82e705d2025c4a389a513c5025e3528379012e1f3c3d88179033e1cbc0a180c113fe091c1d083a307ee1014411871a8e6f278c1234099813228244d28736941312541234a078b5e17e2502c19f0f9d02665038a05074202641d282e70a7a0ab42418208940b091c31d8a05093a1cca503c2470d4a0b544f186a507420e940ff82cb0a7a1232502c3a1074a1174241473b81b22092352c73b0d49280e1a483e093cf0e8c1d285470a9a279c39f4a0183520c624d7c2cb135e1e8a4f7c2d7033e0c524f4c5eb05ed225e06a8824907b05241eb478781ca225a39dc4ab048d163621587868a2f06d41024513830a20f2123c3a5073e145c39d850f0ade1cec1d2839f0a2e143c2cf86eb0a2627a414486110b1a0a9c30885170e760e7c1d2851305121a94173824714021a9428b8099040e24944f74a01934a126c39b458d8d4a026436a82050b1a269443c873693d327a437548158aca20524ffc7830e5516361d183a505fa1cfc2c8858c9037036440d49fd838e2252463c8c7091927ee0c885b0939307544e449f989d218124fbc1c3106127d6296857493e70b5c4f8c56513db03fc4a145178a2e27b44f7c4a50e6527b61bc890a8a2f145c1bc891293d70b5418b45178d4a1cec35f85170b3e0bbc37545178e760e7c1d289e90dd60a4c28b49e985de1afa4f3c8af0da92796211841d002d278e24a873693c316542c640838272020a4efc8a90d5d277606c867293b709f426b824c8587071c3a942bb8586147c15d49d98ac608044b181190595275e06c88328ecf0f243b349d5924e03442d4485183f221424e9c7730db927463a988330db9134612684d709a1273e4e784930ea6125c3aa4493892612843ac49cf8d561abc24786ac939b0e4c2ba44c181b2252426082b49397033446749c980fa09424e3c57f04b615ea4e1c23905cd002e4e1800b0a66107421188df0ef20b9c11d86ce9387167c4e249bf83762252448c13d05d11c0e25c82e68017167c00586330daa26fc4e185750a66224418d82830e0527162ba89c3884610744e0c4c711bd1c0e2cf85fb052e04e438182e9047a14cc2638574937f1354146807d08461074126823511bd257e0e281bd0b5521461568463039e2142264c235099213c425e491b872e257a002c32500091f962b287e48177033405d4141801e0502232c465123526961d083a5090d23c647d88f082e70e5c0b945518aa22692271c39d09c5232e1cb88ca8ecb15643b24971807a25c21c6c1d907191e5e16a87968ff70b54017400580760012119c2d90465168e3fd85a28fcb10143f2406d85aa01b205dc2a5017526f62cc89908b0f15742c3493b8a861ed248dc2ad1275103e2b5840e8673117419c48d39226234a410c56510412466267897c9227133448d490b899624623c6c90b0f1924164828912917b118445e48c98d7e23221a9c04706a50d4602383508a171cfc006850a9377101c49f49b985de1b2a176c23505d926de2668574936b03ac261450b8e7e005c00a864282e7142c0b940b580ea0024013824705d202d40a6814282830abc009800902810e3619e899b071a11ca4d9c4db04a126c615382ca935f159408447978ac607fc3cb853d0a6a209a3cfc4cb0ae913060e084c080db1e7c0fd827f00da009c111434f808e0d3a036c09100da1e7a082c105013526b6057806d044d26ae1538866935314fc1fa403185220164115402f862e) (q (ReplayFast.packedGroup 6 0xc2c226407380e6158c20480ff0a6614c43be81df023e037c070884313460ca41be844507fd077e2a188510c22077c232485181fe0ede2a18779076e1a7c252861e876f150c29980070a920edc0ef8201883a108c44f800c80e7102407f8073023e037c07082009087158c4c742018ac60a9c12389a30402240a1f5c4d5049901ce20480ff0ac60a9c3bc807308c615041f5831c80e701cc153856310be240a40fc919015f16943c94073854e001c20e8423001a118403980330fe6077c26482350b4a133405784bc8fe7246426585a50ae91f960c0844c8fbf24642678343006624923d6c2d903fe158c244853d05951636353858d0cf51e5e15385630c221afc3cb80df14491e5e03b819d0c22055c20e842302760f4c481895300191da602b809a8133037c07086b880e7158c2a08549078e015c039809888cb080423280968a93080c27ec77d01350ede02b8073068300d421183408407158c10182d282070aac1e88103076e032218ec4631445009e013803306c502be3ef857480db01b450685490a9a1b7448e86750a8a02bc0368a0d0a92153436e891d0cea03fc2a2831d067f0b644a1431d8a9201b43798a0d0a9a1b7448e867501fe151417788010d8e18445048231040d0b3e09d80c8815f0b5c4f6406d8a9a01b42a282cf10ea247433080af0d3618cc19f86cd0b2a13f418e8a350b150cfe036854d0a8a0b3c43a80af0d362474330833f0da21da436d845d0f6e147617786b287470bc433f433f880a0d340348839117a0d9c1c488df087a1fca036c2cf00da0cfc03683a301fe02bc4c4869d05e20bbc33d8699054e227c174813d093f108c476405b880a016a1d1c06d059e152c4c087470a9602bc35381ff05b215144c482cb100e03dc29e85330d72168c24e874280db0b3c057854b123a1514337865d0746198c4c082d50cee228403687970ce6127c33443a3923a02bc32e854705e20bbc32d865f054e214444f8779114a0ba450b86668293137412840af859e05242ca854d015e0cfc51f85430f2615d426586b314260bd433f433f85ae228450d40af867e0b3c0a485950a9a24742a286610f5a02bc1ed89cd0a8619cc1d180db0846196a1edc00d002e28c219fc2cf029216542a5891d10ea19bc16b88a1108505261678a370f960cfc51b83db123a198c20286e70292129c3784149867e28dc1ed891d0cc6101437386ef059e153436685470a3a25741d683d71046112c0a484270d02107421188cd09f622ba19fc7e5067e28dc1ed840513250cfe17782f10a8a153451b820b123a0b8c330865b0cbe250c153889f0c220ba40818667027a003426e833f103d279626e89e087b728ec1ed881d894a1bc21edc9e514760f6c2a6881d147f129436d4847894a1a4240ec993059e0d3440e884693cb28ec2a588750e860e8c06d89e4947b108c0064a3b946e1f9416783db0a9a1b3402d86e70a8e12b44aec6f511ee25323f2c2cf0a9a257417882ef0cfe1acc26d88b71425016e07f834d0fca24c42ab8881117a0f3c0228203040210fc195809b00b6003251cc0e100ae0674092495d85de0bc423382cf0a8a150c25589050aea164434a895d0d9128de2a588750dda0bc44f2c2ef0d1a1b044edc2a7113e21dc42bc42313c10f6e48e83db103f19cc48e82cf1302128433b43f38b261e4a1edc20b05c624742a686610a9619bc1678545095619dc27a885707e6250a167c81f0a8e247433c86590a961d2407f82cf07b60b5c0d382030f450f6e2a386f7059e196448e8679103e0bc434b82ef07b50b3e1678547123a19e42a58749103e03fc2a282d7128521ee07f8988859f151c43d82cf0eba151c48e86790a961d2440f80ff13b6262435849db8a8e1bdc2a387570cb2247433c881f0746036c34b84a705de1c9c36585fd0d7d2636178869690f7151c167875d0a8e1bdc2a58749103e1514267854310f624940e989b890f7117432c84cf1232150c49280330c8624e44f242cf8a8e1bdc2a58749123a19e428382cf080a100c39385a505de21ec3b4875690f7151c4ed42cf859e111c2a3887b0ded0b3e2a3891d0cf2152c3a4881f01fe151425586b105b207fc4c687b113160b3a168c1ff05a128d621f809a94670a5c28c41a7834e066404d491f81c2247a3dbc54303ae1eda518c0150ccd28be0ce809a945b003400a80170d3d22de11a88b6902319ec408869894571b0c26689ac934b1a44362841d0c2213344d245fd851e06742fe4a2981661442513c4db08ed28960708902944708042444a2193461cca3dcc1f70f71287e0ec8073006926560328994943b019404d4995833a04b23b4c51d0ed1262616c81ff0f4520860f2834713291a9617882ef139a15d434b86a50d950f6e365819d0d7d02be21e858a80db0b540ff88210f2e0f6c4c4806d015e14cc0824a1b8b2a210a50cc00f000e1a1250bc6bf027a0754143882900192856367807d03aa200c509c41d1423108c46f4a0f899611da506c5490a961d124d0c53d03fe12244d0898a9417061434043f387e622ba4ffc9ff0eaa128c3924a09854e0b4a4ffc4a9093a1c824f3c1fb013527961e8854093170aac4c549e38802115a4f0c00d002a005c35c49db8f261b2a4d6c015001a005c37d49a5802a003434f4993895e129439041dd801a0772005c00b0dbd25d600a80170d09) (ReplayFast.packedGroup 6 0x81e2b2820680e703c408c80730d3a11ec47589898196038406f86e512cb18444fb86b48f430bc433d80e101be290430f407381e2046423d82b7021a0bc416380730f421a32039c10d056e0b1c078811900e6026604c8611149103c60a780f101ca03fc40f86ec81e3053c23d810d01e223ae340885d0f421bb2078c2b7028a1e84376842b01e11e862b28769854e28c2163ca0d085624545298a46829f053c0868a0d0856294c527414f829e0b1c0728a4513b6296a163ca45054e1df41638027024a01043bc850310ae1da435c42c7833a0bbc360861113d9053e0a782f1093619ea162c54308e9053e07f80738aca01ca090c2ef0d9101ce23d8206804f053c37b8073024218343a483530eb60f2417884090d2e292c034865905b21e8407b80fb004e0b1c16286430f7e1ee4140875d091e1d5a399c279050e026a162c659071a1d5c11482810589009e37b80690f4203dc01382338c8608cc4dc402781f601a432c82d9071a1d5c01382c5891e1d72013c0fb00d20b64140822904560b1401383c10e651e8632c82d902461e943d0480f83f608820a7c14f0dde048440780f714ba23ac377438d867a287c1c68281133123ae32582d905de1b0c11986bf133e1bea407c60d101e23ac52e85db81c2176a475c23314b1203e32582d9081201a409187a514ba1e8619f89648bb7037c37d414f824201cc0a785db084e10ac376856501fe10141a883ff0a7e203a2edc14f0bb6039407f89150dd9176e0a787a10d0223ac2ed47a1829e048416c88eb081201a43d087a303f618dc51786e501be2622517c05d01c2262619f812312cb065404d48eb8c1a0482397ca4507ce0bc452a42c982f20b2219fc063033a048a0c4c195145d053e0a780e514c61014532812105b2298c0a7804301ee03ec039840501ca1c4c08e84e50a5a14e419f842b05b20ba442b872f027a06242d28575139a1c0c4f0433f867e245404d885785d20b9c09e823910ad1c4e40f874489cb139421582d91356026c0c484ed892a1d1a272c2d9067e26ac04d433f813a0c8c4c489150e5206243a384e511d623fc28d85690ad625920c4c06905021c4c3df822b00561ae20a7ca63080a01cc15b810d029e29144b3818906160b263c18a4483130f242158783030206440c486250d120f8c28d84ed0591053e19f812114c601a416c87c713ce06740918539029e0ba2533c7a50136003c00380110f061ae219fc33f0241279e45089e70f45298e153812105b22054204480f81fe15944074a5f883a26b2103c2a7040d263605385d886470c8c192870108560f822edc85d0dd90486090869d00e6064e24d86f281e32454412844d089624bc07880a70b96176c0c94201832a055a090c12101ee263452e82ef0d86184410086fa931b298c52f898c94cb207c5224a63824203dc52f82ef0d96184444f864314c3107451e4a5f824203fc0728a5f103e1a9a52fc12101fe0394039881f1499296e177881f0d810486039812114b52976178868e94b71aa424d874c94b30bbc36142078a06081a090c121131a048415382ef14af1b2c174889f027a2946211850a946328ec1034121854e0484518810d14a1295634983490d0d294e01d803f07cd29462048355056e29144c48a0d10ea293e2158915056e291e52385fd87320f24215851b09da17f42264a4585e21a32408c2ef119117f60c0819105910486090850385ce08ec04b42c98b860f5c2e680f082431df4518840900e629141778699116a0b2434c8145023e0484439861f000e01f404d81570bfa04f421188110a0616944768575046a14bc25e4a4b81960f5a50ec041143929160398a3108122914525877d116a0ba444f813d149e135426d88a8949f15d421185a5070617f404d4873801e04ec439809a949b126c3a24a4b8a5a081a522c0731489292617786c0948f24a4180842b104a245422680f10322172c4714a4585de126c3634a4385e219ea520c611147f0bbc34c4a31854e28c42b28a3b85a606d41734a3789b61e4c5128250946b0bbc178867c946301cc2b2820785a60b9c1318206944b09f42d2481f885624521bdc6ed085607fc2b1881f0a460dec1f14a2381ca2452039c07314370b640ff8a178ac626c240fc42b03fe158c2bd84e1059614f424245f993160b2a2e7c68105ea1ad406d83dd10620cbc0e3881f0de111964c286f480e701cc37786f70d3a11942e784050f061bb22e7c07314261a72232c6ef0dee11ec15b810d14260d5420286ed08560f2450689150696056c2fc85cf08c9284e25786e680e701cc4aec2f10d1e0bbc36182a705d2227c09e8423135901ce039840506aa11ec15b810d12ba21d6178869710ea1a32506c42b12b5235e1cc88d692bb01cc20282ef12ba196435886cb0f2e1afc2a185fd11512576202835508f60adc086895d10ea1a9a4aec10d056e11ec1aa8405123a2574202878313b527b635f800f000e1ae24aec30b131e25741cc85510e51263e19185510e01262601d803f10b219124aec30b06aa11ec4a084a509561d0c3a3845d084613262648953883a27824a0c42b0f8a1544437844b0ad215ac1a583871281247617786c110eb10ac1e4891507c20d2c2fc85cf089a0f240c0846581e20f5a039c07308c909ae2e088e304d60c32428c81f10870e3c3ef446585e21a1c257867a83bf)))) (q (q (ReplayFast.packedGroup 6 0x22ec2a1834e85ff12bc38f4065804e019434e83010d360bf417f43018d360bf41aa84050d4e065414042ff804e1a6c3f887a7021a102435083df00020b1e25186aa80031a8434e86290d46150c211841d11da132c2ba85a50fbe1ab40f781f1000101961638065004e1b3418183050c6a1ba40a2810d14261014376842b059311344c6844a80af0abc02b42c780ca009c17e863105fe0c0408682cf06aa101436b842b058e0b2450642cf85fa0dea02bc0f900ad019601380650dd21b8c366887914260d5420286ed141a0d2c2fa85f70c260b3a1cfc5a90b920eda032c065073e101420c44c9940e0d2a20cc35508f60a045248419094a1d0a20cc45d0a86136c3c98339099216921dbc92f01e50e7e03289930a860e361c683410b490e36057814e86f712bc3684065821a1e041aa840500ca026604c828080cb01943a243698dae0b1c36e4001934e24bc2df85c103d6172c00080f2869f108c20e834e8367122424181b312650d3e4d6886f065e1fca1a0c4230fbd0b3e21587c50fb6146c2b4856b057a18140f488ff09dd0b2646b819108990a8e15e82bf01da25c2140c3df131e28341cc8940848f01f41a042338fda1f6c28d85690ffe0e7430b41eb924e16a415183cd057e02dc1eb419d8d8a0ccc35d419588561a6c17e87ed0a4a0af4506810388fa146a04cc42b14a61f142a887db0a4607ac2fe83e280cb1e04202849b0d4d015e1e882ce804f019402b80990ac607fc43d8749004e01a4393834f12961d5c199886e8133015c032875b004e01a424c8726804f015c01380650dee0bc434b82d9076e0264070823281330b64096819d048e26e2032c0570dee1d44358802705e21a5c0818099032a0b24177806500ae1bdc17882810d2d06563a482c9079221bc1eb832f01960d941b48347074e216422880e511d502662b180ff01320dec1a6872b032a258c321805f01c204921bdc6b1059312bc393410380ae040a140c6cb048f196435f41038d62126c3ad409981be040a039c33d03b6247a02bc057143601cc04c868f05e21bba04cc02700ae01cc3a686ef05b2026432582ef0d86184435f85db1329026603984990e3d01ce02b82d900e6026443d837a8133015c01386f30c1a1bb44c5842b10d20b6424c86e700d204ac0ce819513cd01ce0398a1b00ad01ce03985430132091c2c6409980e6150c2968057004e0264140842b0a5a0b64299838d12290a062e7874281330b6440a80df073d01ce03985650592015c16c809900d22914215802705010b2603984190591139602081288833015c2a4842b122a039427284188a9315942e742c980e6015c16484e580c601042b2853905b21df404d87a501ca207c42b42c98aca14d402b82d9004e0edc164842b122a039420cc05705b2009c095819d02f2159429c877d14cd0b263a1841d0846278426588530f721ae2140c91501ca0b24095407380e60a04123c49112cd01ce02b807300d20b641238027076e0e7c20c842b05b201a415389ab0efa026c0ce8a230255106616c8069076e10643a2407380ae0b64013835100e6139402b82d9004e091c2a445cf89221d122a4c2d9054e26ac3be809b00c606741db812d01c2201c481428180ae0b6412380270502152430683530b1a01a416c87b906ca0cf43d5893901ee0b322c6c2f10d21152602b82d9004e0d4403984e5948a0b64153842b0e5e0e3607282cc8133291417880988503015c16c8247004e0a0403483b7071a1d4c1cf8419854e26ac3be809b033a04ac07284e4873f0b6407f881500e61ebc0708328871b0b6403483b70f721eac1cf80e106a6260c1c642478086011412343b781ee037c094439f902a01cc07080df073d0a06140875309321c82140c02700ae0a042d28575083a2194485428185b20a9c4d589a30efa026c1408063033a1efc115812b03b203dc481414f939a15d420e84cb1021026652a8a0c80e703fc3d84057829e026434e80730de6173c15380990c6e01cc379802700ae1bb4215891501ca152451c83b701be276437243b7833a2454072812500ca1c4c3734057854e1df434e856301fe015c39580cb01c2037c4b28328840710641e940af90a202ba04cc0990f42080a04cc3b70406032c04c88251489026604c8503819620921dbc073076e259c01382f113e10ede15380ff0aca080c01380e101be1df439585030651081e17786c68407081c1db86a7054e10ac03986ad004e16342c080e50efa080c3cb89ed0d411e5e21587138792222c43743b7840e009c02b8a42840f0bc4039810d040e0edc1ef82b713120d5443a43b7840e01cc439807307be1c4c2158027144610ac1db8041133d0ede30883df0f2e1afc0ce812500ca0eda439c2b7021a0f7c257891c8e270a9c3be80270e26039417786c70c2222d450c86bf033a28e44398684840f01cc01382070d261a344f8c98901fe0a9c44089db8b060ba24c4c4af0d0d25763c9854310a21692103c027040d080609c8200840f015c4ed8a4880af0a9c3be856501fe040c103872b0406011c04d819d024a015c4b1832880e701cc0a7c95d0ddd03c6211889f135901ce0a7869d01e201cc376898913172174340407380e627c240ac56501fe1ec440a812913160d420a7c07313e2053c15b810d058e0264522498b80be262a4f6ca1d133f1134475c1790249) (ReplayFast.packedGroup 6 0x252213bc3df12d2079417e8945076e155c17786b70cfa1b1c0a781ef0ae2107421182bb11920e7c3f580dd102502be05782ef0d8a09c625186ba815f0bbc057412985fa10ac1408a0d0a361f6c23e82bc817f02fc00f810d04e21ba431a8277053a000420286e7071a06ec09483a389b60d7434080db10d90e3615a80db0d0204a41aec1d7083a108c466845f071a1e4a138c00106ba007c17e80bf021a263c0f5842b04e10e3649d85a486bb0f7c00f80bf000204340f5434f856623ea1a0c39d0736146a17fc05d03aa091a0f5c969128a0bf411f82ff035e0edc15982bb125e0f74079802103d6172217fc969128a0bf41db829d04160ad406e80d11252249c497827101e610a42e485cd13aa07b42e18191061a019422840bf803e043405f82ef0dd218d417f82778dda10ac42e8a0d0b0203bc13b8303059109de21587a70a3609dc23e86f285ff101437381d3820604a625186f0820700042a182f50d02015c20e8423119a117c26585750b4a24ec42981d10dc902fe00f86b505fa25a405f8102815f1aec35a82f10cfa1af431686b712d202bc4a2410388121b041aa842b141a040c14040bf803e04341ef84050d7602fc093c4a30d8902fe35d86b505e219f435e862d0d6e25a44a28543015f09c4217841d08460aec4d388c901e6132c2e685750b8616940f883410d8d007e01386cd00020bc400f867f0d6618443bc8a14803f0bbc3664001815e00043968705004e1b6435486ef09361d3400f82dd017e1d2c0e38773019603744a2812701ca1d043d982fe817f000435486ef09361d342a180bf0e820bc41a7868e817f150c00080270d52126c3a683af05fd02be00086ef0d52009c36c82fd0c960bbc36188790e9a04a406580bf015e20cc3a540af8a62136c0578301124a0f4c0e981db06f904a600080270db21aa437782fd10f21d3416e87050e5a007c094874b038e1dcc06e8945024e03943a0857b05fd04a600080270db21aa437782fd10f21d3417786c305ba14dc298853b003e136c057892512fa06cc01981d306ba0ca40628128815f14c4057437188560bf43f685250a4615a42b582bd085a0f8428d844f04b211f41b4c8cb09de0dc430c83ab0b610b3e28d857f09ce23fc4ab42c787920f3407942bb81a2233a151c6c70c22061c34242778f4e2834410851a832b0abc09d82ed0029061e20e842300fa076c09ac8030019000600f802700021ba437186350d9a1a7413b8195060a0c0c1518429013f036c2c683d70baa17041e68187026a114404f814a8547009c366819506060c1431a86e30dd2173c2264195828a009c36686350dc61ba4151842708561bb424d86f3032a1542151c57f0fb6113422585230ad215ac15e818702f60f540f4896a84ef000434e881d0002009c366801f0d3a09dc18183050c6a1ba408682c90856150c37680270d3a284c1d7819284ef009c366810d04ee009c366842b0dda109c43c86f3032a284a13bc6350dd21f6c15e82bf03d224bc1644099927a0af2032c0a90116246c2f3827680030bc4000867b00ca007c17e810d10f2251434980e507460d542bd80990d1909c617e83b70a360e7417e857f0fb6146c29185690ad60af412c844b089a0f541c385490c0106561a6888101ca0aea000c06505fa009c00082c70d4e10ac0ca87130501049e14e82fd128a03940778127054605e4138830c858f019400082cf058e264a167c2fd021a0d5420c809914990b1e2a1838d0f010006032802705ba0bf400f810d059e251402b80e500020b1c3508a3f0c22187c070836880031e9c0f2862907be150c000855708461074356892f11da07bc22f84cb0aea16943da81bb0ee6034406e89d50b9203ca180c543075d0b3e03282cf004e0b7417e801f09360c041f58561069a0aec07288810f66109c29d87db0a36221415e42bb8ac20aec15f81e50a4a1f6c2be842709c2231a2bdc8810f66160c29f82e887d7081c4e8894500ae184406580e50d0a0da602f81288603264c167c49b0a86009c16783af040e184402b868500e7017c03942cf893612bc2a1838d0e450196013867f06020f7c0328779059d019608680270d360da420c80648603009c36b867f0602015c167c0270d3618cc00f82dd059e0bbc35986110d9e017c0708983025a265404d8231029b05341754301804e0c0436b43af869a158422e88d903661ed21bdc53913510c06013869b0c66007c16e82ef0d66184403280570d9e017c070807d13062654096809b02f208c4139830d0dbe09a41f5405781be015a032c37b0d35007e00f86ef00ca297200fc06506021a7401386810d9a18d437186e9003e0c1418183af0dce1014376842b079221bc506844d08960f5c1c38187028e255c48788d7081e27e42bd43af804e1b3400f8303060a1a0431a86e30dd20ebc2e7c1870b9d0ebe34086350dc61ba422883af0b82163606d88310b1a0f5a2e7c5c101b620f4418858d879a257a00fc0270d021b3437186e90aa21014376842b079221bc22687db07ae007c0c3817b0545154601386cd0dce1a0440c887905ea1bc4379895d0d690c060328301148515260c089fa8603019418043b7807600f415d430186020bf408683b707be10241aa8098876f291420283a385e22622180c0270745019603286ef004e1b6435482fd10f21d3417f84050e82)) (q (ReplayFast.packedGroup 6 0x4da277c55f085901962a18986807300e4032404f8072013a274c9270b1902d604780b486d30e741b441378f2604da259c2a9147500960ec80248867001c517442d85b22882168c56305a1106629c89a080b3016450f43eb880a20e2155c06d107d032615580c887971174162429f8aaa0a7a01fc03f11ad0ece2af88a2875f01b43f841038a86040a1d5c55f14110e8e2af8942863b158c18e439f88ce24121c6c2630a2d0dc6210867c86bb11743db434989561972192c4210cb50c86210867a85ff0364185811084eb062c13a42f389b2232209bc421026d0b3e00a800d12210a8e26e88de8543106c46241378aea2734265841b118a0bcc464410180be218a064c101026e032214fc3c9140509ae03489ba8467158c41341f38aee0c2400f419380420f72013c2550bc9007e00f800104d607cc33181930dde036447483dd1396008401382770466282a0c9c01f04d607cc0dd81c70de21f342a18925032509ae00f850703e6169414f869d0002198c37780d911d206ec1eb83dd139620941e386ed004e08cc340818505ea0444411844d0d6a0394373842707461f44378848f0de5009e13585330a86009c173429f838e070c37887930d6909de1ee8451022e0294483835b076601542dc8602804f1bc411a802684d7008419781bb0c6a1b8c37484b102061bc4123c1c10edd08ce211823283e7007c00088950cc507ae35f828f0b8d077e421891883a7184432589ad032a05f40ea837e82fb184432589ad032a200c03e837e829f133411a824a8253251c47340f5866a0f72060c423083a0f6a057c9570f12138c22d84b2809f006c06c804f037a23c2032c529053e0a8406085a90b6a015200fc01f00c901de08b895506190196000867101b2192438289cb112a185441283dd0a460f2c01080650db225a44a280e90fda06bc303406583760bbc36182f10d1e192c32487050e5a000433882a70efa1afc04e8077146e1d2c0e085ab0c12238c2bf817d0865007e00082f1003e019432d881b01ca03640c7883b0d1207ac44a861508a2113441283dd00360f1c29180a506b6109c52286870efe1f442a78966815306bc41a4065803e0bbc00082c904ee07ac0ef80f5056e0bf44b48945015201940c782bb0252053c057406583d624a403240af853a24a43398281015d03d600f81eb05de000415d814f03a607cc0c7883b1036036444a861508a2006c41283dd000a241c07a835b038217242f9833683e7000432e8611084610740ca83db0cce133411a886a83a7197c362818f1076206c44a861500360704002414f884610740a78611030e136c0ca861f0cce075c06c886c829f150c177865f029e232444a85a508be06ec49d401f85e200041648277003e196c344818f1076013c0c781eb1396074a00fc001048e007a0e9c89512be09aa00fc1eb12520bbc1648277003e0bf44b4894510f202a40f485c103a607cc1518833016e03744b842a3859219cc4ee89cb12be1dca0f9c6110a86061c26d8423083a06541518667137e24920e9c2c90cbe272c4af8894803f0bbc00f81f303a627f43304247856e091a164c3250642203433242778076206c31041df8ad610a40ef857e848f0004177801f03d607cc25281d383a619ca0f9c611030e108c20e81950cce074e44a881b0c2a07140d8c1bd0009007e32f8895038a06f440d861503d60012000c01f00021bdc17886970dee0bbc36586110ef2190c0ea807d100600d620e8a50803f000435886f705e21a5c17786cb0c221de43218187094a1d5a000c01f03621bbc52e801f0dde000452c80690ef218442ed86fb03aa01f440180350676297a0d8c01f0dde000417882ef0d1e1b0c3bc86110bb61bec02e81d5030e091a081c45f141d02fe22f84cb10a5009e0e586b4803f009c00f86350dd202fc08681d3060a0c0c081842b10ba0b22081c027003e02fc0e98303053a18d437186e90002082c08681030d6a06c406d82bb0ee60f7447483d703760084291852707461bc40e0833508d60e7c2d785ab0b520b0430085e10bbe08bc0f984e9096506c630886810ef20d7437281d500ba1a04070807d006a200c0d8833b0467107446641b181c20bfa081c2f50dda074c000820b021a040c37886ed06060c1414e86350dd20b2421385790362128c16086e701ca08ca0d8c2bb0dda0a7431a86e30502128c37381b10b52177c24881f2836307bc0d886f30a5615841a683c707e908ce44084910de5074e31a86e9021a1e9c3f881d308562174077851b04b20b220e9c7f101ca1e9c31a86e30002043437681d30d6a08cc13b80db05761dcc1ee8021073d09de35a829d0c6a1b8c340835d07561bc2119c1e5053a06bc0f7838d0de61f7437341d38dda1fc407287a7053a18d4371810d03a6040c37386f103960a043b980d1073e07bc2bd86f280cb0c34032845082530bf4215812912b107ae21787e480cb095403240af873e03cc0f687e2804f007c17e8001004e04344b480af131e0bbc09481eb0d8104a617e8341076e10ac1b88129085a283428d8191069209641678232815f007c4a280e5017e02bc299852d0a62276c1fc40af87be007c000810d03d602ba054c191061a02a422840af87be007c4a280e505fa25a41db82f1053a02fc08680af04ee0bbc36286b70af61b1c0f783ab85020aec1cf428181ba) (q (ReplayFast.packedGroup 6 0x28c08683090542141c03c80a90f961de4400855f056e1b0c40d80e5017d02a6137830c80f30a9c174810900f1028e00182a711220a84452855f05de12cc051889f0846245c44a81bb03d5028e44881210b22162421184f31191000e150804b0006028c0c1818b031e238433f8593026e1a44054882f0f5207c424e83208147000c10183bb05e2012c186826d04ea028c33f43bb8406000c51a82550b221e4c17886830d1219fc34786910a9a0a7406c82810ada09da12ac2f10d29080e001804b0b2604dc101830d04ea09b417880a98d061a2433f8691075e0a7406c87a90ee60a0405442038b26000c51a804b04aa0bc4101867e84ab15d420d891284071a5410183ae8007000c0c784210db203641778548804f08d427984bc8007012c150830d004e09cc13a826f04da095406c8002822b006c02a40038222108436c892f0da60454412800284ab1084051c1150096043426b80d9075e20ec3d48773059203a407381af003616b2013c11500960c3428e823f01461b7c3888739004d028e28e823f0b0e150c308804b061a108426a8423083a065406c883b07ba028c12a8895003a1b64107827684ab03641ee883b124e09a402584d70b6a0ebc3d487730b6203a412a801b07761aaa2dac20b13921bec34f80d9053a0a0413b4587822a012c18684210b0e16d426b8711004f0ebc41d87a90b6203a405180268a3b04842da8543084214742ea82ef0d8a275c34c45d589ae0364105811500960c34088811701d2028c17785e504aa1ea22dac591083a15d417784b28b0f1b7c2c889c484070394075868d0b0e080a2d8c29d01b201b42b681c50ee515b602588f3124101de3d4877303ca06ec03b42038876080a259c91311a6131c36443f98b221e6a1b8c9910135080e298852d04050c1e1e0851885ff0f1c1ff420387fe080c1fc42cd92162344263875480cf019c1b142538b2e0ef421d89e280971cec129857104a6012c150865906120bc417786970d961084211841d0ef218442858643046a01f4175824d02722892129c04b0542094c166853305e20bbc52b8696859b012c150874904a6159417789cd0aea1b2c30884cd054e19b2129c04b05421c5432c873d0dc2094c29985430eae0bfc06c829d05e21a5c17786cb05021752129c2a100961a9209ac38f09b225f2025c0d9104a012a03cc80107460b8c1d581fb054e157c3e38891042e15ec2c780518b12164c221404b86160364184810d00960bbc52286c10c221de435c811101ca014436b855f054e227c166889113c901463bc86110d7201f43b981bb1006108c4a9404b85420364184807905e20bbc08a8051107623a42ef811101ca0434025867f0d2a16d424a86928097177c2ae8779083a012c14d82a7055a0ad436786b3037601f421181348097043408880e506e21de4173804b04a602fc11a8a11042f0b9c11a82e902721de42da83a307561da445284ff0426085c04d85890b8e13742b68524817f1acc2da83ab0ed212cc36389470c3a123c05f86c480970ba448085b1060e235402585da86e31b7c36485b50ed20a9c489837105d1177e2ae85911186162a166c2a70b6a0b341d58769042e2722028c079022a0a843e580d905f20bec26b8773107623a4027801b00a209da2edc8910bb6014602885270efd176e36486af12260dc22eac29d05f20ba417381390462026c04e883503820ad203cc7cb01b20c24086864b0baa0bc4177868f0d861de43e386110d7e227c15386fb112204440c389ad01ca1d2c03c85b50e9e123c3a645d58f96036436c82f105de1a3c2a4c6c30ee606ec1ecc423083a05f2028c96100a20f62293c3b108a10f663078434845f27342ba84b50a9105ce2118548811712ec13284fe8007022c2f185c30c1617042db811711d205cc21a822f12c2000c02a41738b86182c474811711f610d422789610efe00741ec85230a4e05ca2e7c2e70b1616244e6843d0976152600b866c89af1cb4262c18f12010eee199877e851f05d420b8442816b0eec147854880f301e41dd864b0c220a3c3ec84d70ef2131405a86fa8b730e6c2d745b5854e0d4417183a28b630574486457f8e5215fa2d7c39912b61ca22a5c54b12b516ae20b878a8b03157c45787e10f1515fe38086450f1115ee25d894686431a5c34786950d26161c34641f58b3a15d44e684210b0106e60fa81b885430bc42bf854703e6139c1778321054215ea1b8c611027204ec00c80070e662722150c371051226fc150457f841615fc2a381f301b2108424588308b1b071c418457f8a8e07cc273857f0b3a04da2c1c8e50aa3254423843458c221aca135c5510b1a1544210855105e2139c0b184a505de15ec190867d0512107c15084a303aa160c1a2826a8b1b0bc421086908543107c0a784210541160e21086868b03131c150457f85e215ee21086948af3003c003866682c7058c2a8455585e2196a2a8c54703e5153e3598611032a1b3a00fc06d003d152626b851888df1174492846f063a00ce01983268a6f134c4e0452b8932124439043518ac607fc169420388020d42063c0c70405149600680171205139e2a381f308420bc4192c4ab0cf60bbc33e8495093a1a4c1ae869082c70bc4192415b82b6057c29282be8133139c0f4809882c3058c0b087db057d02d61ba80b48a2f03744ea41378a86) (ReplayFast.packedGroup 6 0x190401b85bd0b66170c2ee8207109e044c3b9804f0229046602583df0815012e008804b0af2024c02380430232191c1fb82a1008e010c1fd8153878e185208cc01100961cec2bc40e3894a12ac32781370cad012e003800f0082010c025812501c60514065812b040e004408686fb0a9a011c3208037056220941eb88370c8e0f1c1fb8119084e15742258659014e07cc0af89c70bb1012e1038011001e001c37d82b7008e0104021817902a6012c158844d08a2036c21383a70c4e0fdc0cf86470dca0b74437832f06c218fc19988230c9e195c441815882a7003c003815301c50ac60238043104a222422642a18aba25b213ac027092a195a123c4f30705081e3198207054e010c02282d2840f024c00782070bda1c1a103c4210c6622842a28043008a0eac103862305ae0002103c633114215943238563004e010c02283ab040e0b5424d862a840f19640088007001e1bec372818f0f050566177862e804f009c3a682470de6168413a86ad040e194c21081590d260b0c06d82f50d8e01cc4e94275840e091c37982db004e28043a6427385b60c62137c2d70631004e2c4858b0026215417382eb055e16aa009c013055a16ac174424792ce009c210874c840f009c3a6867500061bcc2d080d90e6a1c34328841f083625bc25881590ea6073641883dd11d20aec0e682468317150c26786eb0f32160a0acc543004e081c3a6414b80d203fc0c58845034d030e2af80af8b2a162a039c737116a069a038c1a70e6d009e0388675004e1d6403687350e1a194c32880730186108c1ca83930d260bd406d86c7106202bc0dd875b10ba23a41288745050a1dc44f986ad02b21b7404c809e818701cc03886750ca6030c0a282f50d8e04bc4b7841501b620c40dd83dd065e052c16d8285062e15c41258231034e1f3a0a5c1bb0d5a0b0c2a184db08ee14f4174412f888e265a061c69300e219d409780270eb2030c432412f804e1d82057c5950fa614cc296818280e7009c039875880e3009c3ac80d9112a0f740dd832f00e21a4c20e842312de040c24e875280e309bc139889501b20f7401081bb0ae2009c3ac865105ea061441587630d8e0ec4057812f029601bc03882510b760a1427486ac815f09bc139806d01b220dc2ca875b0ca2009c3ac882b076223a40c287630e1a044449784e30afa225415888250e6a078c17586dd045a007418184c1015d09be13780270aea150c3b0427380061bca137c39304e625bc20e869305ea09bc3634273804e132c3b0426f804e1e4c3b0426d833e0b6c129c069080a04b2126c1d7144d04760d3811d108908ae03482db0455068e03d89e88317101442d4027804e1ab4252824c81230a5c0d1831a805f14cc296818a804f009c37984470ca60a4c129826d0e4600bc34982f50d8e13542ba8997060e1444299852d0292062c282402f8ca6009c3798253052609b4391802f01220c6a136c0270de6094c1268293014a19d412ac0d9102d029616d83168123009c37982db088e095404880270de6094c149826d0a660292136c89105ce270c132889912dd095632980270de6094c149877b0d260bd436384d5060e15d404d85330f81094e013859f0de509363a98027026e1bca013c447004d029620e8423014a15d2013c06d05e20bbc34986c709aa07cc3ad83f9083a108c297802712dd06b6197810281330c0c04c4091812202540d64207883e106c3cf896e822f115412940a5898e25ba00ec54d01ae045c08883dd11d220dc226882b06b60294074801d070e0cdc2f885c50b7a169c21a8303125505ee2ae8588818b05ec22640c38186108c20e896e8187150c25586ad00d2194c265845f0fd611c40e8803300e6037c16d819f0fa604b4091840501ee030c06285670a8101ce25586ad0a0e1d84379807308be0932039c6f3000619d417886930a0e1d844328207083a108c0398974849b1edc103421789e21442107c069044d047e03683cf07ea10dc21e80008233047c08c83fa8407037c07080cb1066187a07cc3d101f20fea0b2c2c1057a0594079418b86e2162c0ba82e8803f007c37b418385ce022c2c441678abe0b2a0a4c5330fad04de2cf894c824308d4385824c81e3156c24240ed81ae26d205fc23b05cd02d61ba838109bd02a61e4809d086217fc3b685f701da0d2c1f2409d879224541f080ed099101de1f183e101de00fa025c04309c900e60b383ae8007012c01c8003031e253c41d820f1129000e1508003109500e6150800305e220b40c782a100060bc417786cb0d621a5c32c80770d7e0a1c04e883b0072171c26d84d50eae028e24e875c80731ac406c87150376075c15a87570a5200e400e880c80ef000c15082f100ee063c41640778612043416f82a100061b8406c804b00ed01ee0e6897e80f3184420e8187032a190a001c0030abe0a9c174807b00f2238405f8a3480f301ec0c78003054e0a84184810d1122028c28380790f960bbc07886c280f70a8400182a705d222942af804b015228d445a889f016a095413980bf05e21a3c33d830d103609a407283a307560d4410984ff115e16040ba809b0fc21ddc03d8148817f164c20f84390b161ddc2d540b5916a0a9c174855f0b22162c20b81750b56026c05a87768153000c153855f05420c2408688910146141c05488b50f0e085a054c04b0006))))) (q (q (q (ReplayFast.packedGroup 6 0x116c23583fc82e71184012874f04521b6406c877303760f74197849d0e961e4c081817306a508a601289eb086a1a3c142822888c3009433883d90d520fa60528439033209ca1ecc02509561d3c105894d11750f4e06d883086e3071c0e1874b0f261b0a119c5430f3d05ce2118a5e804b05cc3778025095623f2012c1730dde23f435480250db21bbc16a82a7092a08ca012c6a902e61bbc47e8495004a19c40b986ef01b21dcc0dd88fd07a6150c2b882a085a3204c1d0422985ea1b0a012c1730dde23f424a8024836f08a40d0c2db087203ec3d140258dde0b6c03681a10a7a14cc16883d3004a168c1b840258a6614f416d81e5036e07f40d3802500d2085402e88be804b1b64299829b058203941578123004a1bea1e9c49d0e950dc615687fa85a30b6c168837086a71b0c17a868e82730ba409c843883431bbc16d849d0e960d7436182f50d1e06840f9c7d508aa0a4418a417386a601b40f9875105e20bbc347842302e61b0c30882af0df610740068a2b070505ce03681f305de1b0c178868f0ade1d440ac8571083a0e0c0b9435380da07cc4848353091e1d2a1d9c43301f6026a1a9c06d03e624241a98a5884771f1c40083b30476022c11c83d3065622bc04d80ff07d228e21a9c4970d52075c17883d90d1d08de1a986ae83730ab411b81b888bb0ab415780188297026c3e08314800f001c0a54073800e01ca08ec0070239115600384fc805f001c0174117800e045a090c0070241062600381888067001c019443d800e14921d8c007076107ae00381ea85a3001c16841a7800e069a21cc0070f3902c600380b0820b001c0824435800e1ef2218c0070ef510660038938881b001c3b84327800e0c9a196c00706590df6003837c87f7001c3d5437f800e0dfa195c00706550dce003837287ef001c39b43ab800e1bf213ec00704f90986003826084bf001c2fd4109800e1b5204dc0070135030e12f8204809f1bd402786950b2a223c1c98071883a245a027c6f500e21b7c0a280db05ea1b244828595009e1d1c41986af07ee2102027c5950aba013c009843d122501c615386f50e06078c038823f0186105c469407183c620041538703128e0eac03881090abe16542b985ce80e3001c15382d702ce1c0c400894704c601c21fbc2db112e19da005c6cd001619fa0afc42f02be11321f5c0d5098507d618483eb0cce151c2bb800104d6139c2a1801905e207d21f5c30900061b92033c3c100cd0f9608a818f01010f3e3f483fa811711ec0454027942e009a10bc217004d060e23d818281e303c40134135826a009a1e5c76b004d0eee3fa8026876311bc01342338466009a1aec35d004d0e861e5802683bf077c01343878f5a009a0d9c1b3004d0c06180802685a30b44013405b80b6009a1c1c8b7004d0dc620c8026863b0c74013436187d6009a030c061004d0d6e28f802686a711ec249435188f6273a1a6c3a1004d0d2e4a58026867322cc013433791b6009a190c97d004d0c364bc802685ff25dc01342df9232009a169c973004d0b2e4c0802681a7034c01342c39262009a158c339004d0a86492802684eb22f401342578fde009a123c557004d089e3d9802683fb07f401342258902009a0fcc1f9004d08761a68026841313dc013420789f6009a101c4f1004d07fe2318026831f07fc01341598ab6009a08cc561004d04562b18026821f11ec31d40e388f60822057c48d004d024e2438026811b121401340818912009a032c483004d012e23d8760808f13d4013404588c2009a01bc45d004d004623d8352801f03640e58772800f081c01b808d0022001c00780450c4e036c17a87730c3a06ec20f80811006106c1c14045884200da020c31b06320a141704037808a0cbc008800f000e010401b804b040e036c42e87730c8e0bd40dd84050c3a18fc40c864f09b611ca022c0410087036c1ee4041800e003c0088627008a01040078011000e1b9410380cb05de18743b981bb008501060228011000e003c372862702b201042118047083a0e0a023c235029901060088007001e1b940ac8041008710742118383100608d40a882ea808300dc02080430246081c2a68011000e003c372800100ca0874177841d0c3a075c32784a30c7e011c26a85910a3214441c58246808f00dc02584050c8e0234023804110de0cbc43f836280cb081c15b82dc808b001c00780110c4e02bc32380370096101402282db10bd011601b8207033e011402080430246032c3b981bb044e081c01b80cb0ee606ec02584050022003c0038093008e010c31582030386193c20e84230c3a136c03283d7088a0d0c45582fe815f140c003800f0022189c01b819f0082010c09182db01c618aa01bc207053a00442bc804b000e003c37d8037081a0364023804108a20f741d3868a809f15740574037802215e4027810f000e003c37d818f0c6e05fc0c681790232191c103804b0ee606ec20680370f5204543158045008209d411282930cad00de10380110af21dcc07381190c8e0adc3208037000e003c12b85c10606190c13a86570b320c6c18c829305c109d6022849d092a193c2ab865284af06ec02280410c7200dc4af807b0c56193c1128557052609d208ac2070c7219040e288c0809f081c2a6804b057e0b042068011000e003c37d8579031a05fc12b818f06aa) (ReplayFast.packedGroup 6 0xa7c1f183e70582148c23e8934852f126c14b429f8a520ae41f14297892a15dc07782fd0856245414f80e50922217414b82bd0d5e04dc35542bd857a19dc392869505b601a40cf812302730c54070845d02710af62cf80a5129a19ca14bc3890dea253437840e38a2201a43df80e281df10ac1ef854d076e0c8c3b287c50a361f6c07785230ad615a415e83e104b211f41b4844a814f029c225419b803e1e6a0a5c2d5034a10ec0cd8439062d043e16a8027831e009a051c2970d2e0c241d580db01460c3c47b856f0ae212ac3588285029e094412583950462142c20a81e307ba0cbc055849d0ead02ae23b82a10a7a043c055814a861f028c14b869701b61e4c3ab88410b1a1ac2051c3110eae0a5c1d580a30a6615cc222830f04a20e5443b8424861f0a1418786b1038e10da222c35b080e227428540a386221d5c222879b0145111618887570612127447b431187560a5c34b830909b6150c3c9878d062209440218395065e109423b853d10ed10de14b869701b622543b9867907ee1b821d5c1bb052e1a5c06d88950ee619e403986e0852f184401a837707020654321807d099a048210bc01f042e1bdc01a84c70aea14cc177889d0d95085e01a831d07020ddc10b82970885085e01a84c7129a1d5c24882168713007c21a433f83c627bc4d741058aca219c08240c983fa1eea044c0f701be0cfc064809a80c30d9c1c48364804b10041de83ab00c210dc04480248827046410e84128357066c0d5809a8887131c2ba84250a66270c22a4441877a0d9a21ec40706b607720efc54303bd088620b8420815702ac11042a388f215d200ec4cd05450006000801c81530004054440380021db204fc001013d0efe00088f08763000430043998002170a1b7c0010b7d0db600085fe86d700042e0429980021dfa13ac4a90d4109be04a829883eb007c4a641dd919a005400b800d03e9066600b81dc83170664137416f8cbe057600186b4821315741d5840307e902260cd809a80c30efc0d580248003000403040878aba0eac4964085877a1462030c06103161c62030c36f06da0dac0448087010a0574374806100060e64335857f0232087420280f9023e04242bb826b09ce119c2a18301059a0ec2084c15d0dd2000c335836f010a0224043836b06da0e642bf84050232087408f873d02de248c08b8275021105be1b780850112021c1b5836d073215fc39e8119093a1ce400f816e87370d9c1b2838900190e661cd83990a9505760ae8929034905760ae873912520d6c1de8407056204220aec06109561a8a00ec185003902762ac809c80ef156403b415b82ba056a04cc553013105862a9816087b30b6c1ec419985ae066207cc40501f1001e16b800688770b5418c44378b3221c200fc59f003d102622384088817111c2054425888e109221ac4470b490f0e22383c2878b111c1e24421888e111220fc4470885106e2238440804b115c01241ab835600920cdc19b0049101e20d8024835306a4012440388060092200c40100490fce2038024877f0efc01243bd877a00921dcc45300490eae21d802486f30ee4012435b883e00921a0c59700490c76210802485a7167401242c38b260092147c59b004906962d0802482f70eac0d28599086221c44de853905d213e40bd828e8563080c3fb401f8b22167400f41178a8613641584109802e005400685ee80c3018408b40a58b3e0a4c05240618002062c38c839b073201b416981090dd20d0447786d30a4604540c783e10e520a9c10e8401072e0d6c1618437063a01142f78061087904262d080b106f2042421086890b420bd402086bc8213066c08481a50d120bd435e823105ce0bac1cec2af0bd90de62d08378872f046410e808085a71cf42c9839b00da1f242d7418b895224a401280010e72062c39e859705a5062e25786a30e7224a41cd839900da23e40c586e906821b4c477852307c21ca430680030cd5062e25786a3125200940c584a30e61062e149818a8003000408bc9290049000600084590e62045c39e839707e61af21cbc2f50869045e03680010a4223ba000c00109221cc2000c001092a1ce2000c49b0d460e741cc806d08fe12640f28719022e15dc1cb8461045200021cbc66b026e000c374411780da1cf41cb84610cd6000c2dc81170dd10e5e01284630cd61314374873d0cd600941cd8397089e05e40c283ab0d11118e11486e908d60a24231446b80d21e44231c2ef0d7908a6149822888c3101c034893f08c21ba4149879908da08aa230c2f1086b1084344434185fa0d021fec4cd0705007e00f800300da00040b18678850f0a1c13c809a87b3069c0fd880910890dc629c858a86a70b6412fc0f70745038e13380e2841f07e4107422985b621320e9c0370a81066618b819904bd073642a80ae81f3087407c417d899e0a82058c2d5062e078c18c827f016105ce02282030979015e2cf8293098e085a012c02507b21aa40b986ef000619c4412874105e20bbc34786c30c2210742118057039a05f20b9c3d90d52009406d868f02e6107421181d2839b075437d417394b21bba0b7c0470b11009623080d9106205bc354802506e105be230802502e60a4c0b789eb0db105be06c81cc820f041c0b7831a839b0a4c32487050e5a1dcc0dd894d0e96072c36184d5049607341ee8837045a)) (q (ReplayFast.packedGroup 6 0x3dc36281450d6e18b40a086cb060a0bdc2f585e90ba20ad44748133017601ea0a0c03101ee03c607886c480c300cc32f80290d6600c401780f70d8a051435b862d01b20a742a682bf056a039c0d14033805e1ad40cf803101ee1b1418c82db094a1a62018c02f0d6a00c42ca86ca806300bc35a80310b3e1b22018c17f0aee067428384950062087408c83d10282089c0e783f480630674018821d023200a41e7853b0a7e0e5c19c857b05cd00c6089821d023200bc35a836101f201a416d861d006601841b38031078905fe34c85770a0e125c0ce80290d66046410e817f0a7a14fc156837b044e02cc07282ab05d607940e6417f85ce0ba4059817f09760e920cec02f034a1ad20bfc11907ea0dec29d80af071a0b9a074c17f060a03a20c9c467033a0f7201fc02f0d6a069401f857482cb105c0ba841e82bb141c3ca851081e3124424e82cb0d91021e1a0808680b7251c175403f880e0682017c02f05e20c7433e402f80521acc178867d00b60d5401784e70d9618b420e842302ba23240c98045040e03c42a6829d02ce000c3d482f90732173401f40f183ca03c201fc1590a9a0aec14e8165007e109c0944193892a00ba0b7c2bb0b52145c0c9877282cf24bc17d82be82bb0644293405b805e12a435d402f80b61b1413886c90006016c13586cb0b220bc433e815d0aea00bc20e842307821fe4464415d85e219f420e84b281d303a40b0842f02d502de001826a80ef0b1c224807707ae02dc0794129840e163a07fc41d119103ee419869881ef150c0db40b382ea0882028c2a5115900a6014805080c7200415383130862098c19f405180a2018c362805b8d920e7c2a1801f0ae901460b786b5146a018c3628423054e150c028850709ce1b2c2af877911220ba4464871708be08ec25680c700b61aea031c0510942057435a846705e209ac33e86cb0abe1b24400801f0b1213cc04b885480a305bc031805103ea1b12031c6b50d92018c27386ca80c71a6407b81f701160f7c02886c5004e004416c82a704be13bc30e80b300c503de02886c50d320b6407f85350a5a168c09487a301f603dc04d861d03a206e2094c69905b20a9c0b386cb0d6a1dd427386c881ff0b644d8402785b2009a028c4670d32022c1ef82d9054e1ad451a87c701fe157c4008167112215ec02888ae81ff1ad4086826b0d9500a6094867d083a108c46482110cbe001c34c8029094a1b12014c67d083a108c46482110cbe001c0fd80cb05ae067c2a1845f04320cbc43783d50d820f1c2b280ff0a82048c0148418843319f420e84231192068410ac45f12f5084615d84b10d6e18b406c889511d20f740dd832f02061b1407a807b06d904a6184814501b6084441282a710021b0443b87c30aca109432f837702520faa108c35b080e232406d814b03f720c41ee81bb035a1ff20e9c54303a5073e0bb8420836f15d420e81a189960bca031c49900c504ae03483f30881022e306808a820b0e2427380ea8117001c37682ef020a0b6400386ed074603ec04583530d720a9c27786c1113e1cfc03a81d5148a0944448839313c1022e08282d90115046e16c83b281672664059899a820b001c082868d02361d0c37682ef0d821e4c1c4831c82371d2400386ed021a119c1354105800e0bc4376406380c6001c373810d06a61c9c13584e703ea1c92031c2d9036e1c9c031861b01170aa40fb816680c7001c373810502361c940e781b70e4e018c16c808b04f2203a045c11b0e4a073c0db8727034204ac07280fb0e3a245404d8287084e01d4124808b115d073e0fd861b03b2073a031c05d00c6186c15484ee83f707440e7c48f0e4106de00386e70236139c39241a185b20e8a095c2d901fe0e8a08dc0070dce0b6408d82ef0d7604ac30d81f7039e088a095c05d1339046e144810585de1aea003c0070256087c16c810502360c52095c12b05b206da095c2d9000e07ec0d382110629041600382d9042a1e8a003c00708760a5c1ec4007800e04140fd81a705b2068409582190629068608281fb034e0b6407d811d88720c52082c2d903420f6418a4007834a0a9c16c800705320a440828408800f0b6400382930a11001e087800700d2047415382d9053210e414880fb085a048c29a852d09da032c087804b0fce11d214cc11d05b20c5211bc8170e490656177819481d7000c13580eb08ce0bbc4828574841b0d6c2038916832b0bc434a820d0d9218440c38423083a065400c420d8eaa1b2417886950c22000c135875d0ef2006420e807d147a0ff440181d5046d044e0ff81f9072d03ae2a1826a815302a432d80eb075e0c14181829d01d615341e4880d01b221643b9811302220084106835901420a62054c0a90cf6043407782c10d2a007c16f81a905b60a4c18f42df8d0228d434a801f0f2609aa160c0a90cf603bc27386810352069413940a98152079e255869481530b043d481e710f20f24312868301de15341ad8407104a0f5446280dd065e12c416f869106660cd405442c181de0bf434081a509561a54077835b080e231426385750a86211a14fc54b053e21ba14bc27f034d00fe2a580a7007d03be07782970a9a0c0c2158077814e0f241ea888b00ed0af62cf81370ffa0a340cd8149034e0c6a15cc1d91009029e053844c853f0d5c225429781de10ac2a6829701d6) (q (ReplayFast.packedGroup 6 0x1a5c165849d0d29010633d82510d02010405283e901fe1a540d2869701de1a3402a849d0d21015608c805503b2074431382af07a2074a02ac543006e046434a82a109960cdc10e84a90d0d010614e865b01b20ad4341862504b21a440e5828109460bdc2f585b700f6039c02081110142015212cc1bb05a2094612d868105de09440cd825884a3150c128425f85de066a12dc251026e096624a869484a3124434841e385ae0c640d381e3062d093e2458894849b14cc1744231803e085c34b82f105ea1bdc0a380f7021a1d5c127824d080e142c2488230849b007c10b869705e21bdc17a80f7021a093c1268424849f0e2c28c424d842e1a5c00f82f5021a05060a085748497006c357423f880e2332067c3cd019e0f5a058c6cd00061982014c0b1005102d611f80b481f708fc07d405b847e016a00ec01d0051028e05180288337066c014424987fa00a211ec2870051066611f8198847722740144237936e00a2039c073005108d61c1802884630d340144227849a00a2009c23f00250486090802882930524014422387f200a203cc079005108861768028843f27240144219847e15ea108c35d005107ae0f58028829f053c0144187830e00a2106c6110051081e420802883f71f3c01441f7881a00a20fac3f7005107ce44f802883cb200c014407580ea00a20f1c27b0051076e11a802883af133401441d5847e137a03ec07d0051073e1428028839b08fc11e41b9849e00a203fc07f005106b626e8028832b092c014418384a200a2086c4d50051033626d802881070754014407183b600a2027c28b0051010606688488037013c33b804100e21a5410581950dea043c36f8083030a035400d8772810701c40ca86f5009e19dc020810f0dbe1a5406b877305ea06ec0148795029e0832027c1950dea001c36f804100e21a541f4819d01b61d1c17a83dd00520cbc1ae8361046e1d52020c1950dea010433b80710d2a126439280db10620bd40dd8795045501060208083032a013c3ae40838eba14cc296800311ee060a020c10d00e21a5438886550106150c05b86f5005e1b7c03082f5034a00a40a481ab0081020e0ca80710d2a1c4432a86f5005e1b7c03080710d2a06942ba840705ea12ca027c6f5009e1f4a030c0ef00c101c609c80830cee00bc36f829d01b20ad40dd80710052072c3aa8423083a0f740d6891680e306ec1428829029e01c20b5c831003720ec00d827682d3036441b408381060b6c09cc1950de9020e04181950dea067c09c411d81fa0472041c31d032a1bd407f875d000e1b7c0cf80ef0e8e05a411f831508720a4413f80fd0866020a0b4c1950dea058e5028028828f1e4c0144131846200a207fc59507d1030612c825b0f5100e60b48038817f092401440bd8d9a022c34e40b9885215ac2a3840f02be03fc474844d0ba6051c05c81308123045402cc0590cc600bc04883490ced024602c80bf017a226c331815b0b3e20c406d865b0182108c20e8091088502fe02c81370cc502f602c802f0cc501660b5867700b212743394059854e058c33c83090a860bc432d87c70ef20ba440080bd018208e405f87170976026c33383c7018e22bc1ea83f1065e0e8c02c82e282d7058c33c85910b1213cc060855482b7056c16181a50cf205860b1866282b705842a181b90cc205ac331829d063a056c32d80db05ea0ad401481bb11360a140a7416b85e205aa0dcc31d0cb60bd4014889f02b505ae18e865a82c30c740ad865b136e0bd40144087863a196c0ad808710ba19ba0adc40706b60f6a046c42f060a24bc0b0815b02d501160228119096a02320dbc4b50976229c2ba41a386b60ac40d0c4071459067647a80ef0349064e2528993043a1d0a0c8c5750a5a0bfa0bfc017001a0054194416d8e921d5c1238726828707fc196412f83ae00a2093c35b063a231207fc9c7014e0dba07bc28d005102c613e84d0807f00fc366402f82960b5400382a7016220040f1802f135e03fc07b812f128d03fe058810f0b3e012a07bc28503ae26cc1ca879305aa0a9c0f1802f029e21dc18a816d002a050a078c18103220dba031c4f30b1100fe37b80ef0dd900c651483c2805f0b5403182a703e500a601786b5006200a401f86ba806300a401886bb01ee049a05fc2ad017d00c601486bb005e1ad4018803f8b3e12a4364403180521aec33e80db03261b142a1857509522412014c0310d8200a4359803f01de03c201fc03f00621b04078c31d10ba19f201fc6cb007e150c078403f805e1ad43658595139a00fc0db80f0807f109420a84110e0e162a018c031080a197c20083df00521acc35b862d007e19f4030c0d90002225423483dc807f00c4202865f0846084407f403388060ec405d85d7026500c61ef80330cfa018432f803f092200c40308029023208740bf8227079e1e1415782e882ff14fc38d82e6807f00a435986b70c5a1b142a18001007d03ee0228575139a137a030c0330cfa00c401786b500521acc07d894d00c21b1207dc0fb006619f4018802f0d6a00a4359817f0a86036c3b983e90ff905fe01786b50aea27344648425097206a418c831b05b61c0c175826f073903ee07d86c9092a104a0a0c53310ed03ee018894d0d8a00cc33e802f0d6a00a4359806181b6029407d40338066197c030803101b200a4359829d005e) (ReplayFast.packedGroup 6 0xc7402140318062143a016c59f01ee04340cd802b0a66052404d87c1063500ae1e08a328053003c37a40238e1e004a008c41d0025003e20382d3129a008c0078507002200a426382d301cd00a60118035001e10f2008c035005200440e5802c805302dc378400f85a6003c014894d004900a600782d30056150c0a3813503be05f401481988057003c1ad802b094a128c47680290d4100ae16981a30d560ef44c940258922126c355400f8a0e00ac02b802509a6234400b800d002a050c194810d0946186c1f2812b0a6e003c0ad40258056015c14982d3004a14640ef8379145a128c167402b85260b4c283849909220b3401285190e420de401582ce80530b4c014402d912a056a015c4c706ee117c2a1855080530ef4158402585260212011c023021a00a420382f5024d008e0128029080e0d6c0938017001a0054195832901b604244128022804b0114169802b005a06ac203802500520d6c476829300a901160148379077a0b2c2038499059d0096012808700520b4c203835b024e0b3c06b84a7106228b40e18146805b0a0c28a402580560b4c0128029005900ae0158029080e0bc4093402d880e049c42e8022805700a41ad823e80530b4c01584f3005100ae1dc87f88053131c1514023880e0d6c4f04019863a0ab401182af0052187c00c82af00460ab401586e50a66097a015c2ad00460abc014861f0a7214cc29e802b02f60066255801880570dfc1be802b0032167c2ba84a511a100ae1bf83290a0e126c19b4029855e0ab4011837306fe0df4014802b006a058c0ee402b80520abc15680230a6614f41938223044e006424e869e80530ab401182af005200d407f82ef0dc900a615782ad00460a9c367837306fe0ca41be853f0a7215dc0ee80ef033e0b6c35c811d07fe108404a807080470a9c299853d01c203ac0148023083a108c006831d005602fc01a802d0b3e02bc16d805d003601f4022831502460ae4134843901ca016c100822d00de207c3a181cb048902be2cf8035015e092c34d80ef0d4e12a4350840506f6125410e40af8b3e02bc255859f0dbe06743a340af911a10141bd849b04390116070826d00f900b6075841d0846003418e802b017e00d415382ad0a6615d41198273036e0c6c06184c713be131c3af85390a7a03bc24a8045015e064c353402b863a00ac20e8423001a008c15385330d9a02cc2ba823306e222c437880350952124407786e70dda101401640b38a72007c1c486f5092a04a203ec2db00ba0c54091812d087203f42044071839a1bfa016c21d06f5008e011802b85de00a2011c31d054e0abc07080eb00e201f415685390a6614f420e8423001a02fc05984210836055c04a86ff02ee008c015802d040a12e425d8125020615d41f6859f06a202ba05fc595017d01f616d805d00f901c618e841d08460034213853300e21b9c06980b307120bac25c857481a715dc05f898511ed02fe29980f880e303ac20e80e108460034038805d0a6614f415c86f1017e101409281770842034c07cc88f0ae9034e2bb858511ee123c19c40bf88460034213853302ca106c376857705d612e425d857511ee123c2a5834701a501f603e812c80e30a9c21380eb01c20abc16e841d0846003418e80710dce017c080807d82460fbc085407189461bc4119801f08c900a603e80e1040203ac0ab82e5017e29840eb81210a6615d418e80f900e21054014843506a208d207cc07d01c203ac0ab841505ca06e41c981e5001902fe11e8083017d03ae530818904720532064c6cd09ce1b7a01fc0ef0d4d004617a8467006a02dc05084a30dce1bd4252869d00220adc01f849100831014034830d02320874020811f0735004623380b70d9a004c37a869d017a0b6403483df01d6004408a818f01921dd408d85f881d712441c34089846e0d6c0d0405b91720baa01ac0350cf208c43ae84a90e4e12743ab8495006e12ac3588089053a036415a81bb058a150c1088117065e0a8417a878f0996004c0b6850b027a016a073c5750147076c4534035806a028c35840ab867a0d8203cc40500830464020404385ea004a01ac0e70eae00d41978043002601e401a832f0086004c17786f705b6067c21183dd10de032c3a4826d023a224c1a140358156004c0738757006a132c10a40ab81ce1d5c2a18089056e036c17887730dee0bd40dd82db039e03340c18195026202aa073c20b01ce127412540e7803e085c00982f107d21bda044c0a30d621b84017808901ce19e2044c0a30d621b8400386f701d60bc400982ef0a6214b416c820d0f8e26ac11e80890c8615cc10f40eb81461ac437080070dee03ac1c486a481d7028c07c80eb0cf103e637080a30d62022c1e483d701b620b2075c6b10dc2052c073c0030ded01e621180788147028c009821709561d72051c2f105ea028c37b40a981b623a2050c31d00250156147831a808301a408980f907f5004e12880130cfe045415380410d02043c40080550d2a167c0c5871b0cb6074c1274055802619fc12880410d02043c255867a80830944020869705960c9434a404189ce03ac00f86948027010425286910026010410582b704a21a5c054868d06022622009c6910a860104009822303cd004e128815905de1a042ca80128083094433d804100aa1a44177821080ab01041288467016e)))) (q (q (ReplayFast.packedGroup 6 0x1d5404e83dd057628b42588020807312dc25a8338802b19cc000859f009e0b6c00a80cb015e02943b9869f0376015a00ac6730002167c04181a501de013c16d80a70e86094c4ff400580020694041800501b21dcc0dd88e901d20c24384864d05ee17ac2f485d1026602ec4af86ab039e053c02d81ad00fd001633980a7000a07ec35540058002167c4544001802a019c02e867300020114384864d00c2000402280ef0e860054002805f0072141c24a89ff00de087408c808100ca07f425a808a800301743398045002a1c24326804b005e000436d404b802a012c033c02f0db5012e002805f0096141c01c404b80ba19cc06c8015000a12fc3aa80b50e761d0c03b8773011200d412084e1096a037404389ff0a1a075421c83a700960e4418b821d072e086c1b1405f800a075c0d6805f145a025c126405d87d2005201cc0110599005600a86aa804b027c01c80c4802b22a40128046800b00141f48015009f22a43554015800a011c012852b0526001c16d80e30451001600284b107020ddc384864d0ce6277400a8755009e225443081bf0392272c47483dd080601c4198805d0e41013e00a8755001e2774002838106ee02cc43e80f7030602c418d40158ce627742ba8533000a12c41c08377002a22540dd89cb07ba02cc0108221012a0792010c02111d21c243268861037e0904121802f08061b6c1d488ff0ec6143401c818d01820efa00ac5750a660014021823a800b0504516809d0aea00141ad852d00ce19cc29983e9011200d412682e702ea0594132809b13e60bd4027801480cf0614069844c800b0d6c04e80db0e1219340338673112a018436d802f0d560fac1eb81bd038a24bc0024067813a036c1c287090c9a0fa4355839505ea20c40f181bb037a071436d80a9019e01d40dc81830806027c116826909d60c0c0f4825c80270c6400981f7062d017e2ba89cd1349016e0088a2c806300ec01886ed001e007c15883a7126d00c6186820306ee003c263801f0061014e055807880930abc04782e8800303b400040478b3e0024015c04700fa0222004c0090b3e05040568008802b0c5c18d81a705c10026029859f00b60124004805f00ce00541da84d3110e00ac4058209071e0d8c035818b040a15d4297852d0101019e26389f50775017e029859f00be0894443817f098e00ac038405f80b601242cf809101be005202dc0530b3e019c02d809100bd016e0da822500b6221c00b406783fe167c033809300ca06d4296805b139a005a033c0530b3e080c02fc017076a030a024c0530b3e019c024805f0122003406fc053076a167c061c4d30a3203dc17a809c8123131c0c8405f8b3e017c1e083b500e2003202fc00f0b3e0ac400684d30676202c28c850f018608940c5840b06bd0126029859f001e0464186821d001a0ed4269809d0676143c1b1880b0412012402f80dd072e0814289809081bb14bc29e822e80cf014c2cf894d06560dfc0a18329064e0dcc34f80dd02320ce41cb820901be0814033829300f2026c08383ff02e20c6a06fc3e5094a23b206ec053001e167c4f080ef11be062c1f2840b06be0d941e0806a80a7037c02980ad821a018e17a801080a7039406f805306ea004417a80db01ee003c2cf81df102e1aac40583c3015a0372029c0e501be077c00880e1001e082c029883100c6226a072c1df0e420394073858d0d41039e2cf80df01ce0a4c18b40e7801e1be431e82d505b61b4433480610021039606f80e181b6004206fc59f001e037c1bb8203098e00c206fc0df059e027417a84d3013a036c07b839501b9037e0ef850709460b34516809d01b60e5417a80f701bb21f40c140d1813a0342063c541018e0ba2069c427006901fe03f818281a3004446640bf868e08743b386ec816705142124013832e004a058c155002502be0708012814f067c00940a581be004a03fc07f002502762118012812f04f4009409582a2004a047c13b002502362bb8434811715dc28040358b1600d2044c5890069021e21f8034808f011c01a40858b2200d2041c595006901f60ac803480ef157401a40758aa60232038c443001d01be29780fa80c7029415e405d852a0c1a02dc4c702e500f600d89de80770bc4009800306390076161803480070bbc0014019807600f415586308007017402d801d05e20c241a7801900da11340c0829d0ffe000c159830b07ae1ea41d782c7035e05bc2e4405d80b6007403682f106120bbc00c829d0ee61ffc49380d101ba0a740368003089a029c225816706161ea41d7805d02de172407880f303e20a7c04e405d83da07bc1b585cb00ed016e03e801d05e2004c00183090abe01641778423083a016c03184ab027212cc00f805d028e298404b81e103d5018e0f988ec80bb157c00f806280b70b64045891501ca0e8a00ec30900ea04e4177807d05e2004c24e8423083a12ac24a824900e228b200cc01301620d1403780190ef21b3c02d841d08aa007402e84a50d3501d603e8427003e0bbc03a407d8612041401a4075844614b42c54071883a084424f406f8db6107421181870a9d0176047823d00ea020c0c1405b82620b9a02bc9ff0096083a02ac67300aa12b43554055875a073c16d845102f20c52022c043011214cc0a4804505d20b9c04d81db027e0d6c516404583560694027831a8087) (ReplayFast.packedGroup 5 0x278200dc013008e00e402b8047002600e4027800b0012006c17a84a900220b3a009c013008e00cc36f84ab0d3500ce009804701de00cc01f84ab0e8d00ce0098047000a017c02b4013800a00cc01d803700260c9c02682f500910146028805e807300dc01c405f823200dc10e81b3005d0146028802e807f00fc34d405d80020234025405b8106012a02bc88d0496223413a400183be0002029c0530001015609b800080a304bc000404f819a0002026c2110001012e0a38000808b074c00040418466000201ec2b9000100de01b800080770c84000403384ae0002018c135000100be1508000805b0d2c000402b848e0002014c3a1000100964bd8000804715440004019929a000200ac90b0001004e42980008017132c000400989b20002003c477000100162a18001800a000401784a5000d001605080050002056c06b858d005e0022002c001000a002c0d4802301b6071c41982b503ea0a6c203835b0476237a002c023001606a40fd81a5080e00141ad8575014623b2005c015016e000424e80288013003c12540078496005405b8007002a000434e84910011001e1258015000202dc0118019004a20640038013002a000412a8160800f000440c83330056001c005402b90de02f2012c0190046005405b879504960094015802d0076004e00582d5003e004a015c0230f2a092c00a8161021a007c06c803b02ba00f441840258046009416d859f040d009600086e70d9a01a424883ca8033092c00c84a30001006614e8001002a0a0415b8019004602dc2a38025059200ac018802d01b20184074877301ea23a40e082f7006605a42f5845b00a201ea018c2b7002a00640b0803100c20342016c023005a19a201ec0d1037612ec0ca4025802a03bc05b802b008e0092011c02f004500e619c8039072e099c045403b81ae06140b5402385ea008c015824b002a002400a803b0062034201ac089006a0c6418b817104c100ae2488000802b00540008085092200aa012c0250dcd00be24e8000804b01043764005835a0012011c4a5000100860f980d0802b000424e803c800b075c4764001800200ec3784001800a0bd400080830c9a06943848015000a008401780610db5008600081a5000a00540c280830e121934355804d07d60354036806111ba20c441b815f0361005600081a50ce6005435580050b3e1d540e7867301b620c40dd805504561c8200ac0010b3e1d540418005034a1c2432680730db6026405c8024800b001436d802f0002167c00286db002a0084339886111290086003804e802b001436d88010046076c04e8a2c800b004400081a5002a001406c87730b3e)) (q (ReplayFast.packedGroup 3 0xbd40278773000f0f740dd832f000d002e001800b0d3a006425581388017000c00580010dce12a409c400b800601b403e8005006e00f436680110cc6014c376886f065e009400580d0802302fc01681f900921b92006c00900b6003417a8083000a01044e685750022005425588ec801b016c00280370062005c011800b05ea00c400980110019005e02d8005006e00f417a8013810600c403e8041002200d4024817f002e00b419382130051002600480030d9a03bc376801305ea0064046804101a1006600f801880270014027805100b90026009804f0016002400d806311bd006e009804f00160024077801b00c6) (q (ReplayFast.packedGroup 2 0xe00780090142000c010400f8012002c0028115006e0a9c4f980c6801b001408a8037054e031c1738339043200aa005c009022a016408a82a702a60112004c0090016010c00e804a80170024021800f000a013c050800b0192036c3b981bb005d002e0d2804a80130034004803700061b34002800b01b6) (ReplayFast.packedGroup 1 0xc80010006125409c40038002125400080550936092a000c0090016009c001800100ad000e001800d0011000e002804f0006036c01b800707a5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450390 : (runProg 6 (evenMask 217) (s2450390,get4 s2450390 0) p2450390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h30 h42 h44 h52 h58 h60 h64 h90 h93 h95 h110 h125 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u46 := (R u110 Z2329 110)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2450390 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z958,Z2254,Z3670⟩,⟨(R Z295 u69 69),Z1215,Z2639,Z3965⟩,⟨Z531,Z1563,Z2856,Z4087⟩,⟨Z768,(R u101 Z1901 101),(R (R Z3235 u64 64) u191 191),Z768⟩⟩,⟨⟨(R u1 Z45 1),Z1017,(R u126 (R u110 Z2371 110) 126),Z3895⟩,⟨(R u7 Z339 7),(R u57 (R u26 Z1245 26) 57),(R u52 Z2660 52),Z3987⟩,⟨Z591,(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z4108⟩,⟨Z797,(R u101 (R u71 Z1997 71) 101),(R u126 Z3306 126),Z797⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u30 Z1087 30),Z2429,Z3919⟩,⟨(R u65 Z424 65),(R (R Z1365 u28 28) u155 155),Z2754,Z4009⟩,⟨(R u93 Z644 93),(R Z1759 u106 106),(R (R u121 Z2945 121) u125 125),Z4140⟩,⟨(R u26 Z873 26),Z2056,Z3385,(R u26 Z873 26)⟩⟩,⟨⟨Z183,(R u71 Z1165 71),(R u121 Z2525 121),Z3943⟩,⟨Z477,(R (R Z1444 u90 90) u124 124),Z2806,Z4049⟩,⟨(R u7 Z716 7),Z1866,(R u121 Z3039 121),(R u7 Z716 7)⟩,⟨(R Z914 u90 90),(R (R Z2191 u44 44) u171 171),Z3521,(R Z914 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z969,(R (R Z2270 u106 106) u124 124),Z3753⟩,⟨(R u7 Z316 7),Z1221,(R Z2644 u116 116),Z3969⟩,⟨Z541,Z1606,Z2869,Z4091⟩,⟨Z774,(R u101 Z1932 101),(R (R Z3259 u95 95) u125 125),Z774⟩⟩,⟨⟨(R u65 Z65 65),(R Z1021 u116 116),Z2385,Z3899⟩,⟨(R u7 Z344 7),(R u121 Z1276 121),(R u60 (R u52 Z2664 52) 60),Z3992⟩,⟨Z596,(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z4116⟩,⟨Z803,Z2025,Z3319,Z803⟩⟩,⟨⟨Z141,(R Z1123 u94 94),Z2444,Z3925⟩,⟨Z436,(R Z1388 u95 95),Z2783,Z4013⟩,⟨(R u30 Z664 30),Z1773,(R u60 (R u57 Z3001 57) 60),Z4146⟩,⟨(R u26 Z881 26),(R u57 (R u42 Z2067 42) 57),Z3424,(R u26 Z881 26)⟩⟩,⟨⟨Z187,Z1182,(R u52 Z2557 52),Z3948⟩,⟨Z499,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2817,Z4068⟩,⟨(R u7 Z725 7),(R Z1870 u116 116),(R u57 Z3116 57),(R u7 Z725 7)⟩,⟨Z922,Z2197,Z3598,Z922⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z997,(R u110 (R u101 Z2304 101) 110),Z3820⟩,⟨(R u71 Z321 71),Z1225,(R u60 (R u52 Z2649 52) 60),Z3974⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1650,(R Z2907 u116 116),Z4095⟩,⟨Z778,(R u101 Z1937 101),(R u126 Z3292 126),Z778⟩⟩,⟨⟨(R u65 Z70 65),(R u93 Z1051 93),Z2394,Z3905⟩,⟨(R u71 Z368 71),(R u30 (R u26 Z1293 26) 30),Z2700,Z3998⟩,⟨(R (R Z620 u5 5) u29 29),(R u42 Z1723 42),(R u121 Z2933 121),Z4120⟩,⟨(R u1 Z827 1),Z2031,Z3328,(R u1 Z827 1)⟩⟩,⟨⟨Z159,(R Z1128 u94 94),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3929⟩,⟨(R u42 (R u26 Z450 26) 42),(R Z1392 u95 95),Z2792,Z4038⟩,⟨(R u110 Z687 110),Z1814,(R u57 Z3011 57),Z4152⟩,⟨Z894,(R u121 Z2106 121),Z3441,Z894⟩⟩,⟨⟨(R Z270 u5 5),Z1199,(R Z2589 u116 116),Z3953⟩,⟨Z514,(R u30 (R u26 Z1512 26) 30),Z2833,Z4073⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),(R u126 (R u110 Z3198 110) 126),(R u71 Z740 71)⟩,⟨Z935,Z2209,Z3632,Z935⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1002,(R u101 Z2320 101),Z3825⟩,⟨(R u71 Z332 71),Z1231,(R u60 (R u52 Z2655 52) 60),Z3980⟩,⟨Z575,(R (R Z1655 u94 94) u95 95),(R Z2911 u116 116),Z4103⟩,⟨Z790,(R u37 (R u7 Z1971 7) 37),Z3299,Z790⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1064 93),Z2411,Z3913⟩,⟨(R u1 Z392 1),Z1353,(R u101 Z2736 101),Z4004⟩,⟨(R u93 Z628 93),Z1750,(R u121 Z2938 121),Z4124⟩,⟨Z859,Z2051,Z3359,Z859⟩⟩,⟨⟨Z179,(R u7 Z1148 7),(R u57 Z2490 57),Z3938⟩,⟨(R u42 (R u26 Z456 26) 42),Z1428,(R u126 Z2796 126),Z4043⟩,⟨Z705,Z1822,(R u57 Z3015 57),Z4158⟩,⟨Z906,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3469,Z906⟩⟩,⟨⟨Z288,Z1209,(R Z2593 u116 116),Z3959⟩,⟨Z523,Z1558,Z2841,Z4079⟩,⟨Z758,(R u101 Z1895 101),Z3227,Z758⟩,⟨Z947,Z2219,Z3651,Z947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z961,Z2256,Z3696⟩,⟨(R Z296 u69 69),Z1217,(R Z2641 u116 116),Z3966⟩,⟨Z535,Z1571,Z2857,Z4088⟩,⟨Z770,(R u101 (R Z1904 u69 69) 101),(R (R Z3236 u64 64) u191 191),Z770⟩⟩,⟨⟨(R u65 Z62 65),(R Z1018 u116 116),(R u126 (R u110 Z2375 110) 126),Z3896⟩,⟨(R u7 Z340 7),(R u57 Z1250 57),(R u60 (R u52 Z2661 52) 60),Z3988⟩,⟨Z593,(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z4109⟩,⟨Z798,(R u101 (R u71 Z1999 71) 101),Z3310,Z798⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u30 Z1094 30),Z2430,Z3920⟩,⟨(R u65 Z427 65),(R (R Z1366 u28 28) u155 155),Z2765,Z4010⟩,⟨(R Z647 u69 69),(R Z1760 u106 106),(R u126 (R u121 Z2977 121) 126),Z4141⟩,⟨(R u26 Z875 26),Z2059,Z3386,(R u26 Z875 26)⟩⟩,⟨⟨Z184,(R u71 Z1167 71),(R u121 Z2529 121),Z3945⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1446 u90 90) u124 124),Z2808,Z4065⟩,⟨(R u7 Z720 7),(R Z1867 u116 116),(R u121 Z3040 121),(R u7 Z720 7)⟩,⟨(R Z916 u90 90),(R (R Z2193 u44 44) u171 171),Z3524,(R Z916 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z970,(R (R Z2272 u106 106) u124 124),Z3754⟩,⟨(R u7 (R Z317 u5 5) 7),Z1222,(R Z2645 u116 116),Z3970⟩,⟨Z545,(R u30 Z1609 30),Z2875,Z4092⟩,⟨Z775,(R u110 (R u101 Z1933 101) 110),(R (R Z3260 u95 95) u125 125),Z775⟩⟩,⟨⟨(R u65 Z67 65),(R Z1022 u116 116),Z2388,Z3900⟩,⟨(R u71 Z361 71),(R u121 Z1277 121),(R u60 (R u52 Z2665 52) 60),Z3993⟩,⟨Z597,(R u101 (R u65 Z1703 65) 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4117⟩,⟨Z804,Z2026,Z3321,Z804⟩⟩,⟨⟨Z152,(R Z1124 u94 94),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3926⟩,⟨Z440,(R Z1389 u95 95),(R u126 Z2784 126),Z4016⟩,⟨(R (R Z674 u46 46) u142 142),Z1788,(R u60 (R u57 Z3002 57) 60),Z4147⟩,⟨(R u26 Z882 26),(R u57 (R u42 Z2070 42) 57),Z3425,(R u26 Z882 26)⟩⟩,⟨⟨Z188,Z1187,Z2560,Z3949⟩,⟨Z503,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z2821,Z4069⟩,⟨(R Z728 u143 143),(R u37 Z1873 37),(R u57 Z3117 57),(R Z728 u143 143)⟩,⟨Z926,Z2198,Z3601,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z998,(R u110 (R u101 Z2307 101) 110),Z3821⟩,⟨(R u71 Z327 71),Z1226,(R u52 Z2651 52),Z3975⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1652,(R Z2908 u116 116),Z4096⟩,⟨Z779,(R u110 (R u101 Z1939 101) 110),(R u126 Z3293 126),Z779⟩⟩,⟨⟨(R u65 Z71 65),(R u93 Z1054 93),Z2404,Z3906⟩,⟨(R u71 Z370 71),(R u30 (R u26 Z1305 26) 30),(R Z2722 u181 181),Z4000⟩,⟨(R (R Z623 u5 5) u29 29),(R u42 Z1726 42),(R u121 Z2934 121),Z4121⟩,⟨(R u65 Z840 65),Z2034,Z3351,(R u65 Z840 65)⟩⟩,⟨⟨Z161,Z1129,(R u110 Z2463 110),Z3930⟩,⟨Z451,(R Z1393 u95 95),(R u126 Z2793 126),Z4039⟩,⟨(R u110 Z691 110),Z1817,(R u57 Z3012 57),Z4153⟩,⟨Z897,(R Z2112 u106 106),Z3443,Z897⟩⟩,⟨⟨Z284,Z1200,(R Z2590 u116 116),Z3954⟩,⟨Z515,(R u30 Z1514 30),Z2834,Z4074⟩,⟨(R u71 Z742 71),(R u101 Z1890 101),(R u126 (R u110 Z3201 110) 126),(R u71 Z742 71)⟩,⟨Z940,Z2214,Z3633,Z940⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1004,(R u126 (R u110 Z2358 110) 126),Z3854⟩,⟨(R u71 (R Z333 u69 69) 71),Z1235,(R u60 (R u52 Z2656 52) 60),Z3982⟩,⟨Z577,(R (R Z1656 u94 94) u95 95),(R u57 Z2919 57),Z4104⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z3300,Z794⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u93 Z1067 93),Z2414,Z3914⟩,⟨(R Z410 u137 137),(R (R Z1362 u28 28) u155 155),(R u101 Z2742 101),Z4005⟩,⟨(R u93 Z631 93),Z1751,(R u121 Z2942 121),Z4125⟩,⟨Z864,Z2053,Z3375,Z864⟩⟩,⟨⟨Z180,(R u7 Z1149 7),(R u57 Z2493 57),Z3939⟩,⟨(R u42 (R u26 Z459 26) 42),Z1437,(R u126 Z2797 126),Z4044⟩,⟨(R u7 Z710 7),Z1831,(R u121 Z3036 121),Z4161⟩,⟨Z909,(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3471,Z909⟩⟩,⟨⟨Z289,Z1210,Z2594,Z3960⟩,⟨Z525,Z1559,Z2843,Z4080⟩,⟨Z762,(R u101 Z1896 101),(R (R Z3232 u64 64) u191 191),Z762⟩,⟨Z948,Z2220,Z3661,Z948⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z964,Z2258,Z3750⟩,⟨(R u7 Z306 7),Z1219,(R Z2642 u116 116),Z3967⟩,⟨Z538,Z1572,Z2858,Z4089⟩,⟨Z771,Z1905,Z3245,Z771⟩⟩,⟨⟨(R u65 Z63 65),(R Z1019 u116 116),(R u110 (R Z2377 u106 106) 110),Z3897⟩,⟨(R u7 Z341 7),(R u57 Z1251 57),(R u60 (R u52 Z2662 52) 60),Z3989⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z4110⟩,⟨Z800,(R u101 (R u71 Z2000 71) 101),(R Z3315 u124 124),Z800⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1099 u150 150),Z2432,Z3923⟩,⟨(R u65 Z428 65),Z1381,Z2766,Z4011⟩,⟨Z652,(R Z1763 u106 106),Z2999,Z4142⟩,⟨(R u26 Z878 26),Z2061,Z3388,(R u26 Z878 26)⟩⟩,⟨⟨Z185,(R u71 Z1171 71),(R u121 Z2532 121),Z3946⟩,⟨Z493,(R u93 Z1490 93),Z2811,Z4066⟩,⟨(R u7 Z722 7),(R Z1868 u116 116),(R u121 Z3041 121),(R u7 Z722 7)⟩,⟨Z917,(R (R Z2194 u44 44) u171 171),Z3545,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z973,(R (R Z2275 u106 106) u124 124),Z3756⟩,⟨(R u71 Z319 71),Z1223,Z2646,Z3972⟩,⟨Z546,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2883 u64 64) u184 184),Z4093⟩,⟨Z776,(R u101 Z1934 101),(R (R Z3261 u95 95) u125 125),Z776⟩⟩,⟨⟨(R u65 Z68 65),Z1023,Z2389,Z3901⟩,⟨(R u71 Z364 71),(R u121 (R u93 Z1279 93) 121),(R u52 Z2666 52),Z3994⟩,⟨Z598,(R u101 (R u65 Z1704 65) 101),(R u121 Z2930 121),Z4118⟩,⟨Z806,Z2028,Z3322,Z806⟩⟩,⟨⟨Z155,(R Z1126 u94 94),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3927⟩,⟨(R u42 Z444 42),(R Z1390 u95 95),(R u126 Z2788 126),Z4035⟩,⟨(R u110 Z682 110),Z1799,(R u60 (R u57 Z3003 57) 60),Z4148⟩,⟨(R u26 Z884 26),(R u57 (R u42 Z2074 42) 57),Z3427,(R u26 Z884 26)⟩⟩,⟨⟨Z189,Z1191,Z2586,Z3950⟩,⟨Z509,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2824,Z4071⟩,⟨(R u71 Z733 71),(R u37 Z1879 37),(R u126 Z3195 126),(R u71 Z733 71)⟩,⟨Z928,Z2201,Z3610,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z999,(R u110 (R u101 Z2311 101) 110),Z3823⟩,⟨(R u71 Z330 71),Z1227,(R u60 (R u52 Z2652 52) 60),Z3976⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1653 u94 94) u95 95),Z2909,Z4101⟩,⟨Z785,(R u110 (R u101 Z1940 101) 110),(R u126 Z3294 126),Z785⟩⟩,⟨⟨Z87,(R u93 Z1058 93),Z2408,Z3909⟩,⟨Z386,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2729 101),Z4002⟩,⟨(R (R Z625 u5 5) u29 29),(R u42 Z1729 42),(R u121 Z2936 121),Z4122⟩,⟨(R u65 Z849 65),Z2049,Z3352,(R u65 Z849 65)⟩⟩,⟨⟨Z164,(R u7 Z1135 7),(R u110 Z2465 110),Z3931⟩,⟨(R u26 Z452 26),Z1425,(R u126 Z2794 126),Z4040⟩,⟨(R u110 Z693 110),Z1818,(R u57 Z3013 57),Z4154⟩,⟨Z902,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3445,Z902⟩⟩,⟨⟨Z285,Z1202,(R Z2591 u116 116),Z3955⟩,⟨Z519,(R u30 (R u26 Z1517 26) 30),Z2837,Z4075⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R u71 Z746 71)⟩,⟨Z944,Z2217,Z3644,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1007,(R u126 (R u110 Z2365 110) 126),Z3866⟩,⟨Z334,(R u57 (R u26 Z1239 26) 57),(R u60 (R u52 Z2658 52) 60),Z3984⟩,⟨Z579,(R Z1657 u95 95),(R u57 Z2921 57),Z4106⟩,⟨Z795,(R u37 (R u7 Z1974 7) 37),(R u126 Z3304 126),Z795⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1072 u69 69),Z2420,Z3915⟩,⟨(R u65 Z418 65),(R (R Z1363 u28 28) u155 155),(R Z2748 u125 125),Z4006⟩,⟨(R u93 Z635 93),Z1754,(R u121 Z2943 121),Z4130⟩,⟨(R u26 Z866 26),Z2054,Z3382,(R u26 Z866 26)⟩⟩,⟨⟨Z181,(R Z1151 u151 151),(R u121 Z2516 121),Z3940⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R Z1442 u90 90) u124 124),(R u126 Z2799 126),Z4045⟩,⟨(R u7 Z713 7),Z1848,(R u121 Z3037 121),Z4164⟩,⟨(R Z911 u90 90),(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3472,(R Z911 u90 90)⟩⟩,⟨⟨Z290,Z1212,Z2613,Z3961⟩,⟨Z526,Z1560,Z2850,Z4083⟩,⟨Z764,(R u101 Z1898 101),(R (R Z3233 u64 64) u191 191),Z764⟩,⟨Z950,Z2221,Z3663,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z966,Z2267,Z3752⟩,⟨(R u7 Z315 7),Z1220,(R Z2643 u116 116),Z3968⟩,⟨Z540,(R Z1579 u29 29),Z2859,Z4090⟩,⟨Z773,(R u37 Z1906 37),(R Z3258 u125 125),Z773⟩⟩,⟨⟨(R u65 Z64 65),(R Z1020 u116 116),Z2382,Z3898⟩,⟨(R u7 Z343 7),(R u121 (R u93 Z1274 93) 121),(R u52 Z2663 52),Z3991⟩,⟨Z595,(R u101 (R u65 Z1692 65) 101),(R u57 Z2926 57),Z4113⟩,⟨Z801,Z2011,Z3318,Z801⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1103,Z2435,Z3924⟩,⟨(R u65 Z431 65),Z1387,(R u126 Z2781 126),Z4012⟩,⟨Z653,Z1765,(R u60 (R u57 Z3000 57) 60),Z4143⟩,⟨(R u26 Z879 26),Z2064,Z3390,(R u26 Z879 26)⟩⟩,⟨⟨Z186,(R u71 Z1174 71),Z2541,Z3947⟩,⟨Z496,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z2815,Z4067⟩,⟨(R u7 Z723 7),(R Z1869 u116 116),(R Z3050 u124 124),(R u7 Z723 7)⟩,⟨Z919,(R (R Z2195 u44 44) u171 171),Z3550,Z919⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z982,(R (R Z2299 u46 46) u173 173),Z3757⟩,⟨(R u71 Z320 71),Z1224,(R u52 Z2648 52),Z3973⟩,⟨Z547,Z1649,(R Z2906 u116 116),Z4094⟩,⟨Z777,(R u110 (R u101 Z1936 101) 110),(R (R Z3263 u95 95) u125 125),Z777⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1044 u5 5) u29 29),Z2392,Z3902⟩,⟨(R u71 Z366 71),(R u121 (R u93 Z1280 93) 121),(R u60 (R u52 Z2667 52) 60),Z3995⟩,⟨Z599,Z1712,(R u121 Z2932 121),Z4119⟩,⟨(R u1 Z814 1),Z2029,Z3327,(R u1 Z814 1)⟩⟩,⟨⟨Z158,(R Z1127 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3928⟩,⟨(R u42 Z447 42),Z1391,(R u126 Z2790 126),Z4037⟩,⟨(R u110 Z685 110),Z1813,(R u57 Z3010 57),Z4149⟩,⟨Z891,(R u121 Z2102 121),Z3430,Z891⟩⟩,⟨⟨Z247,Z1197,(R Z2588 u116 116),Z3952⟩,⟨Z512,(R u30 (R u26 Z1511 26) 30),Z2829,Z4072⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),(R u126 (R u110 Z3196 110) 126),(R u71 Z736 71)⟩,⟨Z932,Z2203,Z3613,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1001,(R u101 Z2317 101),Z3824⟩,⟨(R u71 Z331 71),Z1228,(R u52 Z2654 52),Z3979⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1654 u94 94) u95 95),(R Z2910 u116 116),Z4102⟩,⟨Z787,(R u37 (R u7 Z1962 7) 37),Z3298,Z787⟩⟩,⟨⟨Z88,(R u93 Z1060 93),Z2409,Z3910⟩,⟨(R u1 Z389 1),Z1341,(R u101 Z2732 101),Z4003⟩,⟨Z626,Z1735,(R u121 Z2937 121),Z4123⟩,⟨(R u65 Z851 65),Z2050,Z3353,(R u65 Z851 65)⟩⟩,⟨⟨Z178,(R u7 Z1146 7),Z2486,Z3932⟩,⟨(R u42 Z453 42),Z1426,Z2795,Z4042⟩,⟨(R Z699 u94 94),Z1819,(R u57 Z3014 57),Z4157⟩,⟨Z903,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3449,Z903⟩⟩,⟨⟨Z287,Z1205,Z2592,Z3956⟩,⟨Z522,(R (R u30 (R Z1524 u29 29) 30) u62 62),Z2839,Z4078⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z3211,(R u71 Z749 71)⟩,⟨Z945,Z2218,Z3645,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1008,(R u126 (R u110 Z2369 110) 126),Z3868⟩,⟨(R u7 Z338 7),(R u57 (R u26 Z1244 26) 57),(R u52 Z2659 52),Z3986⟩,⟨Z588,(R Z1658 u94 94),(R u57 Z2922 57),Z4107⟩,⟨Z796,(R u101 (R u71 Z1988 71) 101),(R u126 Z3305 126),Z796⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1076,Z2427,Z3916⟩,⟨(R u65 Z422 65),(R (R Z1364 u28 28) u155 155),Z2753,Z4007⟩,⟨(R u93 Z641 93),Z1757,(R u121 Z2944 121),Z4131⟩,⟨(R u26 Z869 26),Z2055,Z3384,(R u26 Z869 26)⟩⟩,⟨⟨Z182,(R u71 Z1161 71),(R u121 Z2519 121),Z3941⟩,⟨Z467,(R (R Z1443 u90 90) u124 124),Z2802,Z4046⟩,⟨(R u7 Z714 7),(R Z1865 u116 116),(R u121 Z3038 121),(R u7 Z714 7)⟩,⟨(R Z912 u90 90),Z2170,Z3500,(R Z912 u90 90)⟩⟩,⟨⟨Z293,Z1213,(R Z2620 u179 179),Z3963⟩,⟨Z529,Z1562,Z2855,Z4084⟩,⟨Z765,(R u101 Z1899 101),(R (R Z3234 u64 64) u191 191),Z765⟩,⟨Z952,Z2222,Z3665,Z952⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450390 ok2450390)
