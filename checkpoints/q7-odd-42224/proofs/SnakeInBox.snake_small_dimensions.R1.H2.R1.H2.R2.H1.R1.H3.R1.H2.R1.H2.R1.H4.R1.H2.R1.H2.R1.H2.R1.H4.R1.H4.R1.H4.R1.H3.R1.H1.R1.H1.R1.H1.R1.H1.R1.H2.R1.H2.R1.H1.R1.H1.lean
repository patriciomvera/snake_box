import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2488235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 16912449615) (lf 15235063971) (lf 15235063971)) (lf 1679555) (lf 16175145189)) (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 12544200348022960848916) (lf 140203773485287)) (node (node (lf 117110136283269) (lf 13892780056) (lf 117110136283269) (lf 117110136283269)) (lf 3557072917) (lf 51133398294557) (lf 17114816747)) (node (node (lf 10478164982626875768844) (lf 116560447045686) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 105015911309487) (lf 141302345490593) (lf 3482023))) (node (node (node (lf 872488965) (lf 3260747) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 16644751446) (lf 125905692565667) (lf 125905692565667)) (lf 14027432133) (lf 16040943843)) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (lf 8707655931444491223180) (lf 12617996332616565440534) (lf 13577312604388730732592)) (node (node (lf 118209782161559) (lf 10469629980) (lf 118209782161559) (lf 118209782161559)) (lf 12282282134) (lf 123709890928845) (lf 1153060609606910172)) (node (node (lf 4228112411) (lf 123157785346106) (lf 4228112411) (lf 4228112411)) (lf 811075) (lf 6913024035) (lf 3408145))) (node (node (node (lf 73735) (lf 3539287) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 138553901154406) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 3422773267) (lf 12482723847) (lf 3422773267) (lf 3422773267)) (lf 12819243183) (lf 123709622509721) (lf 9445818463007429755056)) (node (node (lf 88520954912905) (lf 11543371820) (lf 88520954912905) (lf 88520954912905)) (lf 105016045559963) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 1318945) (lf 16107044928) (lf 1318945) (lf 1318945)) (lf 125908377247941) (lf 125909316706469) (lf 3473693))) (node (node (node (lf 10268844169) (lf 3506533) (lf 10268844169) (lf 10268844169)) (lf 96768164659336) (lf 5839167571) (lf 8855504637150434525356)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 11216124835161333678096) (lf 6376104027) (lf 140754200363224)) (node (node (lf 102814874558611) (lf 13893009460) (lf 102814874558611) (lf 102814874558611)) (lf 851282596235411612) (lf 9371954918371161129118) (lf 1157564759124410592)) (node (node (lf 123705863954585) (lf 2031811) (lf 123705863954585) (lf 123705863954585)) (lf 15638143173) (lf 131407143297191) (lf 3260721)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1017906985415508131) (lf 117661971955796) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1925315) (lf 1908965)) (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 121510330671253) (lf 9372026984762365821102)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 12617949332) (lf 68725987057741) (lf 16846119099)) (node (node (lf 121508719763613) (lf 126456051843126) (lf 121508719763613) (lf 121508719763613)) (lf 140200551866527) (lf 141302345375905) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3260753) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 126458870415456) (lf 15369347237) (lf 15369347237)) (lf 15906480325) (lf 9224444023324234498218)) (node (node (lf 5436088337) (lf 3473791) (lf 5436088337) (lf 5436088337)) (lf 3288719403) (lf 118211661586583) (lf 141303419363561)) (node (node (lf 7895918115861830975622) (lf 125354795368476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362526745) (lf 123709890863261) (lf 1153060608667254972)) (node (node (lf 6375858207) (lf 16644522042) (lf 6375858207) (lf 6375858207)) (lf 1859779) (lf 15772475619) (lf 3227927))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 139654083887216) (lf 15503515811) (lf 15503515811)) (lf 12396716465226540220432) (lf 132507057873125)) (node (node (lf 10403111059) (lf 1597575) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 15101272277) (lf 811091)) (node (node (lf 972865490711134344) (lf 125355869110316) (lf 972865490711134344) (lf 972865490711134344)) (lf 1126003273486385306) (lf 105784551419033653416149022) (lf 1153061708313116862)) (node (node (lf 53330676293663) (lf 1597519) (lf 53330676293663) (lf 53330676293663)) (lf 1630279) (lf 1044961022799544484) (lf 3457315))) (node (node (node (lf 1155085) (lf 3424615) (lf 1155085) (lf 1155085)) (lf 127555161342088) (lf 14430150867) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 16912539772) (lf 99516071190675) (lf 99516071190675)) (lf 16174686381) (lf 6107586587) (lf 8389615723)) (node (node (lf 837756402579759250) (lf 125356405981236) (lf 837756402579759250) (lf 837756402579759250)) (lf 1135011022027194524) (lf 53332690051153) (lf 3162371)) (node (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (lf 1044953874766020804) (lf 1071984270166769830) (lf 3473717)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 131955623329876) (lf 55528894341157) (lf 55528894341157)) (lf 5436448837) (lf 2040041)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 990909030104334484) (lf 62129856913489)) (node (node (lf 84022336846697872777953286) (lf 138548666662936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1499191) (lf 51132995575837) (lf 208915598884956)) (node (node (lf 8117288054694580748428) (lf 139650191573046) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1144019321196232862) (lf 9445746397716005126304) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 139653010145376) (lf 99517413499013) (lf 99517413499013)) (lf 647239) (lf 62129722712109)) (node (node (lf 10805715081) (lf 10201653272) (lf 10805715081) (lf 10805715081)) (lf 3154468903) (lf 972895731106496662) (lf 141303419347121)) (node (node (lf 1677910037) (lf 138548935098396) (lf 1677910037) (lf 1677910037)) (lf 1531963) (lf 139103053652125) (lf 1720444884832075838)) (node (node (lf 12819112095) (lf 1597504) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 1876069) (lf 3473689))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 123709085556881) (lf 139104396091621)) (node (node (lf 46730922074131) (lf 14228185172) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 14564368537) (lf 2056419)) (node (node (lf 32437539397651) (lf 138550008840236) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021045) (lf 140202833862875) (lf 141304359002337)) (node (node (lf 53328528777233) (lf 14362001475) (lf 53328528777233) (lf 53328528777233)) (lf 8486466157489704943750) (lf 57731273482311) (lf 3260711))) (node (node (node (lf 9887797112474236461060) (lf 3228009) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 14430134419) (lf 69826438324327)) (node (node (lf 86321931657349) (lf 94568200896536) (lf 86321931657349) (lf 86321931657349)) (lf 3959857203) (lf 14967070931) (lf 8523833435)) (node (node (lf 1286173) (lf 138550545711156) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 12986944728738600452128) (lf 3227907)) (node (node (lf 1008894837687255184) (lf 14362992726) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1044953874766020744) (lf 197919610052710) (lf 3424567)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 123159664394326) (lf 11611185315) (lf 11611185315)) (lf 6241755205) (lf 7449960491)) (node (node (lf 927837191354318982) (lf 3441021) (lf 927837191354318982) (lf 927837191354318982)) (lf 11068532859376786292748) (lf 12617996332616565440534) (lf 13577312605488510992464)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 123709890977949) (lf 139105067180221)) (node (node (lf 1302559) (lf 12482895930) (lf 1302559) (lf 1302559)) (lf 1441187619047604256) (lf 6913040483) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1695943) (lf 68727060930661)) (node (node (lf 14027071633) (lf 12080021511) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 14564384981) (lf 9445818464107210014896)) (node (node (lf 88520954929301) (lf 102266124582956) (lf 88520954929301) (lf 88520954929301)) (lf 67624193450011) (lf 1826911) (lf 141304358756543)) (node (node (lf 14966579355) (lf 14362001472) (lf 14966579355) (lf 14966579355)) (lf 13758931077) (lf 13134550210374361710628) (lf 3326235))) (node (node (node (lf 9731907717) (lf 3375461) (lf 9731907717) (lf 9731907717)) (lf 15637733541) (lf 16174948497) (lf 139104127590605)) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446957) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 10404368998033204142098) (lf 12080119860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996946589) (lf 140202833862815) (lf 141304224751857)) (node (node (lf 53330676293657) (lf 15302418532) (lf 53330676293657) (lf 53330676293657)) (lf 15638143175) (lf 13208337187768711561254) (lf 3457325))) (node (node (node (lf 112709673787525) (lf 3309935) (lf 112709673787525) (lf 112709673787525)) (lf 32438747488291) (lf 46734814781461) (lf 140203907735787)) (node (node (lf 117108257235077) (lf 10201071640) (lf 117108257235077) (lf 117108257235077)) (lf 3959840803) (lf 1810525) (lf 17114833147)) (node (node (lf 51129237069837) (lf 12214362166) (lf 51129237069837) (lf 51129237069837)) (lf 69823350956063) (lf 123710025212121) (lf 3326211)) (node (node (lf 3422904355) (lf 16107044943) (lf 3422904355) (lf 3422904355)) (lf 876623) (lf 16175145191) (lf 3277113))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 16913129596) (lf 11476983971) (lf 11476983971)) (lf 1794253) (lf 16175145189)) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (lf 102815948431523) (lf 1531274456545656852) (lf 140203773485231)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1387137825643986964) (lf 53332555767885) (lf 17114816731)) (node (node (lf 103914654638235) (lf 117659958689846) (lf 103914654638235) (lf 103914654638235)) (lf 105015911309471) (lf 123709890961617) (lf 3514795))) (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 138552827412566) (lf 125906229436579) (lf 125906229436579)) (lf 14832771277) (lf 16846282987)) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 122610110881943) (lf 132507192107241)) (node (node (lf 100615985488019) (lf 116558702215196) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 139103322218709) (lf 1153060609606910140)) (node (node (lf 6375596059) (lf 125356808634426) (lf 6375596059) (lf 6375596059)) (lf 1614019) (lf 15504023779) (lf 3195157))) (node (node (node (lf 188423) (lf 3211615) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 139653412798566) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 16711885015) (lf 1007715)) (node (node (lf 720660063086346376) (lf 116559775957036) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844155546) (lf 69825498701855) (lf 1153061709118554334)) (node (node (lf 18144022470681) (lf 2031680) (lf 18144022470681) (lf 18144022470681)) (lf 125907840311429) (lf 130307497435301) (lf 3522845))) (node (node (node (lf 10268844169) (lf 3539301) (lf 10268844169) (lf 10268844169)) (lf 127555161342116) (lf 6107603027) (lf 9298240007368015970476)) (node (node (lf 46732801122309) (lf 2031623) (lf 46732801122309) (lf 46732801122309)) (lf 11879702701) (lf 8255152219) (lf 140754200363224)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 1135011022429913260) (lf 9371954918370892693662) (lf 1157564759124345056)) (node (node (lf 88521223381137) (lf 16912449603) (lf 88521223381137) (lf 88521223381137)) (lf 14564237449) (lf 1071984270166999238) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 1925339) (lf 16712081641)) (node (node (lf 647215) (lf 3252619) (lf 647215) (lf 647215)) (lf 1053937981860438178) (lf 990910679573217476) (lf 9372022478413690945710)) (node (node (lf 47830836387863) (lf 126454038577176) (lf 47830836387863) (lf 47830836387863)) (lf 12148048020) (lf 53332555702301) (lf 2072701)) (node (node (lf 121508719730837) (lf 131953610063926) (lf 121508719730837) (lf 121508719730837)) (lf 140200551833775) (lf 9445746397716005191888) (lf 3227913))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 131956428636256) (lf 12148056197) (lf 12148056197)) (lf 15906611405) (lf 1941613)) (node (node (lf 5436219409) (lf 3506559) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 122609976533143) (lf 141303419363537)) (node (node (lf 7896026205551422750854) (lf 126454307012636) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362510361) (lf 139103053717709) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 138550948364346) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1613893) (lf 15504007331) (lf 3277079))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 16913465468) (lf 12282355879) (lf 12282355879)) (lf 15101206733) (lf 139104396091627)) (node (node (lf 14161207443) (lf 1105999) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 136904298930389) (lf 811059)) (node (node (lf 972865490711117960) (lf 126455380754476) (lf 972865490711117960) (lf 972865490711117960)) (lf 1126004372998013082) (lf 105785658228184424664121374) (lf 1148555359906676926)) (node (node (lf 35736342732825) (lf 1695939) (lf 35736342732825) (lf 35736342732825)) (lf 12027664488512300269574) (lf 1062975421309026468) (lf 3309861))) (node (node (node (lf 24740957921293) (lf 3457383) (lf 24740957921293) (lf 24740957921293)) (lf 127555161325704) (lf 14698586323) (lf 69826572574823)) (node (node (lf 117108257235091) (lf 17046683655) (lf 117108257235091) (lf 117108257235091)) (lf 16174686353) (lf 14967087323) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 126455917625396) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 53332689952801) (lf 3187075)) (node (node (lf 1008894837821505688) (lf 14227767375) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 972891882010476680) (lf 1071983720075411622) (lf 3506485)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 55528357404677) (lf 16644735060) (lf 55528357404677) (lf 55528357404677)) (lf 6241787981) (lf 1925227)) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (lf 26941055131661) (lf 990910679573102740) (lf 62129856716849)) (node (node (lf 84023517438318590189256710) (lf 139648178307096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4228309015) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 8117414157133615939732) (lf 12482773050) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592305) (lf 9445746397715736690848) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 778319) (lf 68726792478821)) (node (node (lf 11879456905) (lf 10470088732) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 999917878962077846) (lf 132507057660081)) (node (node (lf 2214797335) (lf 139648446742556) (lf 2214797335) (lf 2214797335)) (lf 34638576115755) (lf 8265136760400524181660) (lf 1720444884831944766)) (node (node (lf 14966595743) (lf 647232) (lf 14966595743) (lf 14966595743)) (lf 11953940561512599404548) (lf 13134568226422340206660) (lf 3522841))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (lf 8486322024707295297670) (lf 132505178579089) (lf 132507057823949)) (node (node (lf 46731190509587) (lf 14362001415) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622125) (lf 136903762026649) (lf 2056403)) (node (node (lf 50029725442067) (lf 139649520484396) (lf 50029725442067) (lf 50029725442067)) (lf 103916399599773) (lf 123710025195679) (lf 141304358969585)) (node (node (lf 53330676293661) (lf 14362894422) (lf 53330676293661) (lf 53330676293661)) (lf 14027382981) (lf 61029942616135) (lf 3195179))) (node (node (node (lf 9887797121270329483268) (lf 3359083) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 14698569875) (lf 69826438324271)) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 16846151899) (lf 8523833403)) (node (node (lf 18143888236557) (lf 139650057355316) (lf 18143888236557) (lf 18143888236557)) (lf 69823350956091) (lf 1585320401457348640) (lf 3252619)) (node (node (lf 1335331) (lf 15033172047) (lf 1335331) (lf 1335331)) (lf 1044953874766004360) (lf 15638257893) (lf 3473719)))) (node (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 125358687682646) (lf 12148056227) (lf 12148056227)) (lf 5167947789) (lf 109412288176133265261609002)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 11068532859376786243596) (lf 1540282755446358038) (lf 13577312605488510992432)) (node (node (lf 118207768879251) (lf 102265050841116) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 139103053766869) (lf 139105067049149)) (node (node (lf 2214846487) (lf 13893058618) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 7181475939) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3408215) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 139653278580836) (lf 1368103) (lf 1368103)) (lf 1827023) (lf 62129722662989)) (node (node (lf 14027202705) (lf 12080701492) (lf 14027202705) (lf 14027202705)) (lf 91277957943850287122169894) (lf 119311441764505) (lf 8892402629997261095088)) (node (node (lf 84122774184073) (lf 11543248940) (lf 84122774184073) (lf 84122774184073)) (lf 11585104751532957909034) (lf 53332690034775) (lf 140204578824415)) (node (node (lf 12819095703) (lf 15033172032) (lf 12819095703) (lf 12819095703)) (lf 15369674949) (lf 13134568224772871192612) (lf 3375389))) (node (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (lf 11879637129) (lf 132506252353681) (lf 139104127590573)) (node (node (lf 46730922074117) (lf 15301927012) (lf 46730922074117) (lf 46730922074117)) (lf 62125695672337) (lf 16711884953) (lf 17181909224)) (node (node (lf 10404369013426501148690) (lf 12080144436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971885) (lf 140202699612375) (lf 141304224751841)) (node (node (lf 53330676293649) (lf 15436636262) (lf 53330676293649) (lf 53330676293649)) (lf 14564253833) (lf 13208364209366475784230) (lf 3522861))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (lf 58827831894059) (lf 1531274456545771588) (lf 140203907735783)) (node (node (lf 117110136316053) (lf 10201096216) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 53332555817045) (lf 16980599019)) (node (node (lf 10477894764999764770828) (lf 13087719478) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 69823216705591) (lf 123710025212113) (lf 3350935)) (node (node (lf 87650737709102135901454371) (lf 16107823216) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 876635) (lf 16712016103) (lf 3359035))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 17046683727) (lf 15235080355) (lf 15235080355)) (lf 1925325) (lf 16712016101)) (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 119311307530437) (lf 140203773452463)) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996881045) (lf 68725987057749) (lf 17114816699)) (node (node (lf 103914386186381) (lf 123157516910646) (lf 103914386186381) (lf 103914386186381)) (lf 140200551866551) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 139652339056726) (lf 12148121765) (lf 12148121765)) (lf 15906513101) (lf 16040943787)) (node (node (lf 3288473609) (lf 3408255) (lf 3288473609) (lf 3288473609)) (lf 8707709976289488437388) (lf 119311441649815) (lf 141303419363565)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (lf 4362526773) (lf 123709890928797) (lf 1153060609606779068)) (node (node (lf 4228112407) (lf 126456320278586) (lf 4228112407) (lf 4228112407)) (lf 1630403) (lf 15772459235) (lf 3162391))) (node (node (node (lf 319495) (lf 3244383) (lf 319495) (lf 319495)) (node (lf 11745419427) (lf 16644964464) (lf 11745419427) (lf 11745419427)) (lf 62128917192721) (lf 59930162339885)) (node (node (lf 10403094675) (lf 524295) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 14564384921) (lf 1007699)) (node (node (lf 972865490711134356) (lf 117659287601196) (lf 972865490711134356) (lf 972865490711134356)) (lf 1126004373065261226) (lf 69825364451415) (lf 1153061709118554302)) (node (node (lf 35736342749213) (lf 16912449600) (lf 35736342749213) (lf 35736342749213)) (lf 125908377182341) (lf 1062977070778040516) (lf 3440927))) (node (node (node (lf 1187977) (lf 3359079) (lf 1187977) (lf 1187977)) (lf 1044931881714614408) (lf 5704933395) (lf 1957999)) (node (node (lf 83417800140907063963435012) (lf 2031751) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16174686383) (lf 6241869851) (lf 2056315)) (node (node (lf 102815008776339) (lf 117659824472116) (lf 102815008776339) (lf 102815008776339)) (lf 1135011022429913244) (lf 9371950412022486253726) (lf 1157564758855909600)) (node (node (lf 123705863938201) (lf 16913031292) (lf 123705863938201) (lf 123705863938201)) (lf 15638143185) (lf 1071984270166999206) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 55528357404707) (lf 125358553464916) (lf 55528357404707) (lf 55528357404707)) (lf 1053962173398220994) (lf 16712081641)) (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064430763) (lf 990910679573217428) (lf 1974385)) (node (node (lf 47832447000599) (lf 131951596797976) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 68725987057693) (lf 1711436586065690716)) (node (node (lf 121508719730829) (lf 16644489270) (lf 121508719730829) (lf 121508719730829)) (lf 140200551833759) (lf 8302034753247350751392) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3375445) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 16644833376) (lf 15369412773) (lf 15369412773)) (lf 15906480269) (lf 62129722712165)) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228259887) (lf 999917878962176198) (lf 141303419363505)) (node (node (lf 1253401) (lf 131951865233436) (lf 1253401) (lf 1253401)) (lf 171528109342772) (lf 121510330736797) (lf 69826438225983)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 55531042086981) (lf 15772442787) (lf 3408153))) (node (node (node (lf 1368199) (lf 3375457) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 17047683198) (lf 15503581351) (lf 15503581351)) (lf 16174948557) (lf 139104127639781)) (node (node (lf 945840594210685075) (lf 1695879) (lf 945840594210685075) (lf 945840594210685075)) (lf 16040452263) (lf 123709622493337) (lf 679987)) (node (node (lf 1269787) (lf 131952938975276) (lf 1269787) (lf 1269787)) (lf 103916399665325) (lf 105785658223678075989245982) (lf 141304359002361)) (node (node (lf 53328528777241) (lf 14227767363) (lf 53328528777241) (lf 53328528777241)) (lf 12027736546106338197510) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 24740957888517) (lf 3506535) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 14295916691) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 17046757502) (lf 99516339626131) (lf 99516339626131)) (lf 1080961229026328720) (lf 16846135515) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 131953475846196) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356244535) (lf 53332555735073) (lf 3195139)) (node (node (lf 1008894837821505680) (lf 14228774996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1044949476048404616) (lf 1908841) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 1335431) (lf 1335431)) (node (lf 55528894275589) (lf 138552693194836) (lf 55528894275589) (lf 55528894275589)) (lf 7315529805) (lf 7449976939)) (node (node (lf 1302663) (lf 3391869) (lf 1302663) (lf 1302663)) (lf 11068262641749675245580) (lf 1761367) (lf 62129722499121)) (node (node (lf 84023517546408279781031942) (lf 94568469331996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3691307031) (lf 123709890978005) (lf 208915598770268)) (node (node (lf 8117414157133615939724) (lf 12482797626) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362592289) (lf 9445746396616225063072) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 131956697071716) (lf 125905692565637) (lf 125905692565637)) (lf 909391) (lf 59930565189677)) (node (node (lf 14026940553) (lf 11543085063) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 999917328870719638) (lf 141303419117745)) (node (node (lf 2214797333) (lf 98967589650476) (lf 2214797333) (lf 2214797333)) (lf 34638576050203) (lf 9298167940976811278492) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 1695808) (lf 10671579287) (lf 10671579287)) (lf 14295867589) (lf 13134568226422340206628) (lf 3195163))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11879637157) (lf 16175079633) (lf 139104396091597)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446959) (lf 16711950553) (lf 1859795)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 140202833862871) (lf 141304358969569)) (node (node (lf 35736342700049) (lf 15033172035) (lf 35736342700049) (lf 35736342700049)) (lf 14564253893) (lf 13208364209916567371846) (lf 3391789))) (node (node (node (lf 86321394720901) (lf 3457387) (lf 86321394720901) (lf 86321394720901)) (lf 58826892337187) (lf 8043744303020015894674) (lf 69826438291503)) (node (node (lf 117108525703317) (lf 100065759117336) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 14967070875) (lf 8255266875)) (node (node (lf 15944730714125) (lf 102266795671606) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956087) (lf 1585320401457250336) (lf 3285391)) (node (node (lf 2885984291) (lf 15034081376) (lf 2885984291) (lf 2885984291)) (lf 647245) (lf 15638257893) (lf 3178809)))) (node (node (node (node (lf 873787397950718084) (lf 3195211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281699) (lf 126458199326806) (lf 15369281699) (lf 15369281699)) (lf 6241755149) (lf 16040960235)) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (lf 103915728511141) (lf 1540278906820018198) (lf 13577312605488510795824)) (node (node (lf 100615985504407) (lf 10469507100) (lf 100615985504407) (lf 100615985504407)) (lf 12752183462) (lf 121510733455517) (lf 141304224522429)) (node (node (lf 4228128799) (lf 116560715481146) (lf 4228128799) (lf 4228128799)) (lf 581699) (lf 6778806307) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3424599) (lf 13221798021) (lf 13221798021)) (node (lf 56628003266595) (lf 131956831289446) (lf 56628003266595) (lf 56628003266595)) (lf 1958095) (lf 62129722662957)) (node (node (lf 7674638256168252833928) (lf 12214255623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 15101272279) (lf 9445818464107209818288)) (node (node (lf 119307280507029) (lf 11543273516) (lf 119307280507029) (lf 119307280507029)) (lf 11585104751532957909018) (lf 69825498701915) (lf 140204578824383)) (node (node (lf 14966579351) (lf 15301640256) (lf 14966579351) (lf 14966579351)) (lf 14295801989) (lf 13134568226422339960868) (lf 3391773))) (node (node (node (lf 10268778629) (lf 3424613) (lf 10268778629) (lf 10268778629)) (lf 15637815461) (lf 8855446076609906966672) (lf 130307497500845)) (node (node (lf 46732801155093) (lf 15436144742) (lf 46732801155093) (lf 46732801155093)) (lf 62126769446929) (lf 9150593986187843240088) (lf 17181909208)) (node (node (lf 87421711769747) (lf 13087703092) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971869) (lf 140202699612319) (lf 141304224686305)) (node (node (lf 88521357631641) (lf 16107724912) (lf 88521357631641) (lf 88521357631641)) (lf 14564335813) (lf 131407277777063) (lf 3457327))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (lf 58827831861283) (lf 1531274456545771540) (lf 132507192058031)) (node (node (lf 99516339626117) (lf 13087473688) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 53332555816989) (lf 16980599003)) (node (node (lf 10478164982626875818004) (lf 12214460470) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 69823216705583) (lf 123710025212065) (lf 3416479)) (node (node (lf 11208532131) (lf 2031695) (lf 11208532131) (lf 11208532131)) (lf 12175328519692063703106) (lf 16712016103) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 17047347326) (lf 15235113123) (lf 15235113123)) (lf 1794243) (lf 16712016101)) (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 121510599237829) (lf 8855513644349823500462)) (node (node (lf 7822230220957683957892) (lf 123155503644696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12617949348) (lf 53332555767837) (lf 16846250171)) (node (node (lf 121508719730843) (lf 125356540198966) (lf 121508719730843) (lf 121508719730843)) (lf 140200551866543) (lf 141302345474209) (lf 3383707))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 125359358771296) (lf 11611185285) (lf 11611185285)) (lf 14832738501) (lf 15772442795)) (node (node (lf 5435957257) (lf 3441023) (lf 5435957257) (lf 5435957257)) (lf 1433647) (lf 122609976631495) (lf 132507192107217)) (node (node (lf 118209782210711) (lf 123155772080156) (lf 118209782210711) (lf 118209782210711)) (lf 3691421721) (lf 139103322218701) (lf 1139548160517701820)) (node (node (lf 6375596055) (lf 131953878499386) (lf 6375596055) (lf 6375596055)) (lf 1728707) (lf 15369789603) (lf 3211543))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 138554572243056) (lf 12282290339) (lf 12282290339)) (lf 12396644407632502292496) (lf 68726792233005)) (node (node (lf 14161191059) (lf 1105984) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 136903762043033) (lf 1007667)) (node (node (lf 972861642219094152) (lf 123156845821996) (lf 972861642219094152) (lf 972861642219094152)) (lf 1126004373065261210) (lf 69825364418591) (lf 1153061709118423230)) (node (node (lf 35736342749209) (lf 17046683712) (lf 35736342749209) (lf 35736342749209)) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 3359011))) (node (node (node (lf 1253513) (lf 3408231) (lf 1253513) (lf 1253513)) (lf 127554490237064) (lf 5839151123) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 16912449543) (lf 86321931657363) (lf 86321931657363)) (lf 11879686289) (lf 6376087579) (lf 8523849851)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 1135011022429847708) (lf 1843297) (lf 1157563659344281824)) (node (node (lf 123705863938193) (lf 17046683715) (lf 123705863938193) (lf 123705863938193)) (lf 14564335753) (lf 1044962122311188646) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 126458065109076) (lf 55528894275619) (lf 55528894275619)) (lf 1679437) (lf 1974505)) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (lf 1053944579064422562) (lf 972894631594852500) (lf 62129856946257)) (node (node (lf 47832447049751) (lf 16644243480) (lf 47832447049751) (lf 47832447049751)) (lf 103366241058964) (lf 68725718556749) (lf 208915598884972)) (node (node (lf 6936696433977169445004) (lf 138550679928886) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 860289795624386718) (lf 9445746397716005191840) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 138553498501216) (lf 15369281669) (lf 15369281669)) (lf 663631) (lf 68727060930667)) (node (node (lf 11879456909) (lf 10200743943) (lf 11879456909) (lf 11879456909)) (lf 7449485359) (lf 999917878962176150) (lf 132507191877809)) (node (node (lf 18143619768341) (lf 16644276252) (lf 18143619768341) (lf 18143619768341)) (lf 171527438237720) (lf 139103053717661) (lf 1720444884832075870)) (node (node (lf 10805829783) (lf 548928) (lf 10805829783) (lf 10805829783)) (lf 46734412128261) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 1630343) (lf 3408225) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 139654889193596) (lf 15503646887) (lf 15503646887)) (lf 132506252353741) (lf 130307900350637)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 16711885013) (lf 1666398938913718322)) (node (node (lf 32437673631771) (lf 16644407340) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665309) (lf 123710025195735) (lf 141304359002353)) (node (node (lf 35736342732817) (lf 14228676692) (lf 35736342732817) (lf 35736342732817)) (lf 15503909063) (lf 1892455) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 3539303) (lf 42334217805837) (lf 42334217805837)) (lf 25841543503907) (lf 14698602707) (lf 69826572574767)) (node (node (lf 117110136283283) (lf 85772107743256) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 14832853147) (lf 8523833451)) (node (node (lf 981886983952621714) (lf 16644472884) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356244527) (lf 1585320401457348688) (lf 3219847)) (node (node (lf 1008894837821472912) (lf 14362001487) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1044953874094915720) (lf 62129454243941) (lf 3359031)))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 139652204838996) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5436448781) (lf 7449960547)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 11068532859376786292772) (lf 1540282755446358086) (lf 62129454063665)) (node (node (lf 87421443301523) (lf 98966515908636) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579116744491030) (lf 139103322218715) (lf 141304224768189)) (node (node (lf 8117414157133615890572) (lf 13087752250) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 4362477601) (lf 1859683) (lf 3211535))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 16644866148) (lf 125906229436549) (lf 125906229436549)) (lf 1712335) (lf 68726792478765)) (node (node (lf 11879587985) (lf 11543830572) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 123709622509781) (lf 9445818464107210014928)) (node (node (lf 10330320810210796666888) (lf 100067101294636) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 67624193450027) (lf 9298154428528259072156) (lf 141304358887615)) (node (node (lf 12819095707) (lf 14227767360) (lf 12819095707) (lf 12819095707)) (lf 15369609413) (lf 107598382910851810972958756) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (lf 11208532105) (lf 15101206673) (lf 139104396091565)) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605713) (lf 15101272217) (lf 16779067602)) (node (node (lf 10404224882845128286226) (lf 102266661453876) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021021) (lf 123710025162911) (lf 141304358904033)) (node (node (lf 53328528744465) (lf 15033983072) (lf 53328528744465) (lf 53328528744465)) (lf 13356277897) (lf 13208364209916567371814) (lf 3440941))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (lf 58827831877675) (lf 1744981) (lf 110620845065368920025317422)) (node (node (lf 99516071190661) (lf 102264782405656) (lf 99516071190661) (lf 99516071190661)) (lf 3959873587) (lf 9224371956933029675162) (lf 8255135803)) (node (node (lf 51129237069845) (lf 12214337590) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956079) (lf 1585320401323032608) (lf 3293443)) (node (node (lf 2886000675) (lf 15301640271) (lf 2886000675) (lf 2886000675)) (lf 745551) (lf 16175145191) (lf 3211577)))) (node (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 131955757547606) (lf 99517413499043) (lf 99517413499043)) (lf 7315496973) (lf 15906726115)) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (lf 130304812916909) (lf 1540282755446259734) (lf 13577312605488242360368)) (node (node (lf 118208171548823) (lf 13087506460) (lf 118208171548823) (lf 118208171548823)) (lf 12752183446) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 7181492323) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 16644882534) (lf 56628540203047) (lf 56628540203047)) (lf 1712209) (lf 68727060930605)) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 136904298930391) (lf 9445818464106941382832)) (node (node (lf 119307817394327) (lf 13087637548) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559979) (lf 69825498701911) (lf 140204578693311)) (node (node (lf 14966841503) (lf 15435874368) (lf 14966841503) (lf 14966841503)) (lf 15369543813) (lf 130307497681093) (lf 3440925))) (node (node (node (lf 1122437) (lf 3457381) (lf 1122437) (lf 1122437)) (lf 15637717129) (lf 1728595) (lf 9298240007368016167116)) (node (node (lf 46731190509573) (lf 16107044871) (lf 46731190509573) (lf 46731190509573)) (lf 11216124826914795126800) (lf 1794139) (lf 16712007896)) (node (node (lf 102815008792731) (lf 12080242740) (lf 102815008792731) (lf 102815008792731)) (lf 139100905906333) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 123705863954589) (lf 2031683) (lf 123705863954589) (lf 123705863954589)) (lf 15638077637) (lf 127008828350631) (lf 3178801))) (node (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (lf 10994736881380318601250) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 10201194520) (lf 117110136348821) (lf 117110136348821)) (lf 3557187605) (lf 68725718605909) (lf 16980598971)) (node (node (lf 10478164982626875817996) (lf 13893025846) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 96114251522628260181950494) (lf 123710025113761) (lf 3449251)) (node (node (lf 11476967587) (lf 2031823) (lf 11476967587) (lf 11476967587)) (lf 1695949) (lf 1908967) (lf 3244351))))))
set_option maxRecDepth 524288 in
private def p2488235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cd6074830a964b2d9c1854b198e0a0d2a58bcb2708aa0fcc1e3840508521b0435d8757059a17843454b0b879e12c2581c6e70c861c3a576ca8f0b79216e26883bb167a087400e80eb08da123a3e0c36b069509fe05380a50146026c0128023004e0084028801f0f8209fc30888e48fa7144c2dbc6ed0e2109fe2f681090c1e17fc3048611147e28dc4ff896f04fe16642db85b9129e216c42e885f0efa1dfc3c0884f0f7e20cc54081490fa60b8c04c81e1145a141c2bb4a81963e2ba23e9c22504c227844ff8149028e03a400e82450132078458b8a2c8f830c540a68109014e028c0128023004e014400f87d30f822ccc4f0896f04fe0894133826b05d229145818a8109ae2ba45768a2c950328dc57589e1028e2c9c07483c9003a092451f85990bde176454085b896072c94183829f0b8d2bd636287108fb32d7459347d39192013402788bb11ca0fec57584db164d1f060288021004e008c0518109029a1f0459989e112de09fc52f80e9028e2cd406647c1803e014401080270046026c0518109029a2c0c0528053010e020c01280070006000413382bf05da1f042d88b33129e27fc4f0896f04fe2c645758a4b06160c1c0748351003a26a41248155147e166457a86450c6a0ff440e876f0f4e044c24a846107a22c9c26b87d28f832ccc4a78a3713c225bc13f8b250b8e18ac328829b14961f6428987810f820602581c26b04d207f40268b5716062dcc59c8b7509b6135c5748a2d08c22c2a5bac269009a09ac0a380e91396297a5b9c26b045a2ccc4b74b0395f6258c581814696e3014c5b7cb5b11f12db65b1890296d70a6c59f870e96d3220c44d4b6794be0c145794b658c222d8e26786de96c30eec2e4426584320b8c122826496bf0e2c18d4b5d87e20fbc1da845c96b72cac4e14b5995fa27125a2cb4510bd2d5e2688b0716ab00744e5c3a3074a0fba1ffc3ff139610dc21c83c707d92d4e44887a6961327845848a1296a32d045164b4f90be220c4194b4d90aa22725a5c2c1169306c404c40058f6a02940518083004a008c013802100061f9c272851100092d1e1238320800b00140ad829505e21f645a2c3030f021fa25a1c43708720fc25a0c5070fcf06043df877f0fce20c418186cd09011f0e3c287c2967f226c44187d8967b0eec57b85c890fb21f459dc89710b52ce6135826903fa08e259bc21b060d2c66321851316320a6a59ac4d708be1f4e23f87d314592cce26d86de8b6f29142db8a3e96632cac5094b2f8efa2cb642785769657136c594c6110dbd2c9e1f883ef08420f1a592c6d50b4e007407480cc95cf2b9c591c50716192c863bf885095ef1b542d38af7091d2c7e230847e963b136c58dc6050dbd2c660c087d911061f0258bc50703012c563d38b1391221ed23eac8970fa92c460778af2961f03a41844aed8a0e2bb4586c577158f2b1c4174a8f951e216a585c47f0fa7141c3e94b0789a22c1a584c4d1003a2c1e075814695cf141c24145538aa613da3e9c8310efe1f463df818084ff25bc5758a12800b021400287d304fe2b9a18ac083010a014c18a87d0960b18443ac86e296072bac10d80e9139f273c00e4b0188aa0fc257fc4d515fb1d6c3714afb89b613445094af988aa165257bc0eb00392bce23680cc8b6f166431e85ef05362bcc2db4af5853616ec579c7d715e3223442e4997932e230c00e4aef8efe20c42414aed88c21202575c0fb09a2051a574c4db098a28821fdc609045a099a13fc3fb02aa09fa573c81d0f6a021c04180070006056c13b83fc8fa300140018001022209043d588770fa12b96450839895c7204c44787a495c3181c36d4adf9576213256ec1b902d52b6e451887a95b319b43338ad7811a0ff43cb8ad591222072569c31d064206ec0944ad18a4a1232567c52f0e49214e42a8852959b134c36f4acb8ae62b2644a8ac7912e213a562c46909612b0e545887c95832aec43d4aa981de0c22450caa9114121a64468868957f046418f4abd8a0e074c2b94abb9146228255cc307061203bc52f4ab790d222344534ab58dfe1b5a559c5a30bea17923f8c8a7111a1fc2558c24f063a179c2f485a9059e1a22557c49b155b229c555c88d10792aa645188048fdb1e143f64aa788d212b2442c6cf0e222214552c8a311252a8e54887ea954303ac236848c953f144c3884a9d83d2026254dc8850d9d1e2604680550f2a223c3c4479f81fe0c323bdc08d0ef61e7a54cc50d0ae52a5e1018252952b0bac0308268952729ac44c4a918f0620d2151c2a5054607fc1474a8f912e201a546c8071517225c44a4a8989a61b72543c22d06152a1622d8590950711cc36b4a8190b229fe45188648fdf228c3f74a7d840216ba53dc18102fa01b40a8814f001202343b688910f2d29e630686da8f2706040be807302a21e4c3b8c0090ee61dc253bc88310bd203e3c2880e94eb225c4174a738122024c1c74a7180120ff43b8888b103d29be067830a94db148c3904a6b8efe1f9a534c45b05d61afa3bcc0090ef61de2533c6ed0e1d29960b183488fbf023416f8795111e1f7a531c225060d29860f381df0131297e10d822b003929762fc824f04d11026204801c847f08fc33685d694b71104285857694b313f429d857294af0eec2454a55860e0c2407480f704360072529c32512dd2946192832911e5) (q (ReplayFast.packedGroup 6 0x1b625ccc36b06392e5e26c86dc972b04941904b9381ba11fa5c8c121063d2e3e26281489043091c18e477587fa1dd44104b8d858a080c1474b8b836a05ba5c4c3bf0b912a760f08a9c970f04841904b858bea098a5c1c6e70a7e14145c0c73316c61c4241cc34506861c240da816a9003228c41c437f811a0dfc3cd887710012dfe05b809896fb08bc1e285c88a9f153c23784ac954b2a943fd4b7b8c461b5a5bcc2e501312dde07c848e96eb01741de83ee96df183c360481b816e0b0c04c476b8ed6206c1fe4b6d8cd614fc39a4b5b85ba2d6622286a096a717fc1e84b3d8dce1c3a549c2f106062a4c38741f18c3a1a2416782c9068907ae0f5809103e106e60dc84f50ac12c96230849a962f08ec1278a3f0b32175a58ac6f306752c3616682c304d12bf6376836d10631c4454683988f072264140c88d1061008e011809900a7057c1c1834680470a043c1400180a6000401188f895030b2c1344a558776171240ec5a70b8d0bbe40e83fc81470bdc1b6833c804b0d745b7402380a6000401180250136028c01380a702120bbc487482f863e23d23ffc34d068d1e0e1c0834485df18443c18b6d116223f4308847705de1b7c5b388ef120e2dbc1ae89110a0a2c3458447838c222db4479890111622ca458488350f061fac1818a5105e223d447b831f0f4a1fd61c180988faf0d74184477d905e0dac3be880707311ef617883028f6b0e1c1c480988ee70bc457e476f8ea213962aa8746852b0864130417b81ea14bc234848c810714fc3994021873200161b5831e8003001408480a7014a028c01180270042014400087b516b61dbc595810902f61ef43be880707320dac1898294800300045ad4003870a0c7a000c4e5021201445a984e5165625bc509805102122c5451680a7014a028c029809b010a020c0128023004e007c0018001064a04444c687a90ee61ffc3eb8ae9150220bc41a877d0f06201c42787eb073215d4181853f05e20dfa3ebc9e111ca27fc0a4814703ba039c04c801d048a0c823d2c24b07020c6a3c3c611162d13962728b5a8eff2d644dd44e58ede001408480a50146014c04180250046009c0108003000205ec3de877d100e0e641b5831302221e943b587f5065e2cf45948295863e26320abc6d5091900160298a55014604240a68157000a23bc45888fd014a00940108b251206139441788310efa1dfc40387d716e20d3c1ac88f711e223e43c3829496e32dc45b9c0ed06112dc645888fd14be0c1a5b7c309060e03b452f4b678c222cb626a86de964b2ae407f8b2494ab04240ab8051004e008c05180a7000a1dbc3dac0f30286051c0f284db15f623944f08a2d14aa2a041ae882f14961df42828b2c8edf2cac49744e5800a014c0418023004e000c0008b1f02261e9c3b787b502b213a4272848082af014c0ab8b6e96c72aec4494b5d84d207f41354adb8a0a15da432cadb10c92b9e125809882af014c57388f3121e184436f84cf02ae240a5abc74d0db12c26261847f08c22412573c005021201445848611125e2b9c5a9c4d101ea051a5a8c2e504d12d06174822904d52c26002810900a22c24268814701ea2ccc4974b1789b61b8a58ac4d703ca0522584cb3315cd055e00280530106009401180270006000419281110f4e1dbc3da815902ae13a427282f109022bf6551830295cf00140298083004a008c0138003000225bc52981110f4e1dbc3da815902ae13a427282f106061fac42a8a13106a1202519c21d04cd217610f858087ff225c3de400580a600141ff8611121d216e31586ba8fcf19442e34787866a0e623c0c2250dc30ba41354615871a0c7a2dcc429084e1c822c4c24f04cd16061ad830687ff014c002890f00a6001405380a30046009c5b182ef92061b7c26a8ae7120d09fe14f82ec84cb1be4390400584fe028c0298083004a008c01380210006000400285ed0bfe18243088a3f146e16642dc885d10be1dfc3c087bf0fd2060418184e505de0bc40ad8b1502210016010802700460094051827f167a05c4084809b00a20014027809511ca0fc40a481ed0b121b8a002c0510042009c0118025014609fc5b88b3d02e2042404d8149000a07b40d8831f07fd001600f8051021200145ab8021004e008c01280a304fe2dc459e81491396216c5a182fd0136078404c8265048a2ce4160831b07ff1b7c003c325131900160288021004e008c01280a304fe2cf45a181090136052400280070452099c13582bf0132078436f8b5114250c565a183ef07e20edc22e4007800a04240288021004e008c01280a304fe2cf40a382fd003e05c408380c7002e05244e5831500a6026c041800300020ffc59383c915fa078404c82e304d22c5c12683d1092a044c3d3876f0f6a20740038b09095e160437040078146021c04180250046009c010800700061f9c272851102b60ff417883030fca1fa43f587870f021e0c432885f106a11fc3648a330b7618b430a85db147928ce51a8a330cce176a57ecb3d028e0bf40b88107002e2d045ae40058042009c0118025014609fc5b88b3d0146014c04180250046009c010800300022d9c3f38b530a2600144a78afd12a12d9e17e801f02e204240288147020e005c5aec6df16112d4e05180250046009c0108b4196821b7c5164b3d89b6135c5a88afa800b0c940028b530221) (ReplayFast.packedGroup 6 0x1b4c246495d88b61d5c360493f8ef6212a48fc2e705c630d247ec219048e0c8418e811d0702026403082e704c10596075811902ca050c3d2806101312386614852d02c20064383834691bb1c2427b48db8b4a1b5a466c38516312326031845901790d0e0af83830685154e235870902ce14542a948b38b362a6a451c59d15350596236811702ca033244bc019111d1f661d18490862b0c543ec402386a6008a448c6ed15250076470801c91132364444488791d2221a441c8b111052206472888090ef22fc43b4875918e21d2439c8bb10e5223e46889ce90e32354438486b91ba21aa42ac8b310a9212646d8848907f23b441f4829916e20a2446c6fd16a510e621c8ad4881b233420648039196200a1d2c04f07491a9616786a49117013454b43d188720f42023c431008d0f2e21883ca808f0e7402343cb873a0f2a206c8c90819006e00d840c8023004420640198032103200ec9dd003922264eb801c910f279400e488391fa0072440c9e1003921de4bd801c90eb26c400e487392ba0072438c9d3003921ae4ed801c90ab247c00e484993b2007241fc9e9003920a649f801c9007272400e4407880e00721d2c3a500390e9e1d3801c8803100400e43a3874600721d4c3a900391ee640187b88f1b200c3c6408d90920232004c8490011206643b88289023222c43847cf91161f3a3d4c88b0f511f76445881885df2244177476d91221db23d1c8910f451e4644887908f2b223c3ca47db90221f6a367c88d0d9d1e8644b87a08f93215441f479d91061e7215dc88305751e6644187988f8f220c44047c5910621aa30dc8a30c3507ee45181fa8d9f222436747a1910e1b3a30dc8730c351e7643a861a85771f7415d41fb8f8e07ea3ccc7c903f506ae3e281aa815b1e84056408d8f3a02323cac79501191dde3cc808c80131ddc00446a58e6e187435286888fb3272c3ec4b0989b62c221d0c3a117a107c621e81f095ef0ea457b4b2793962c9a3c4c0410f112dd63078bfa96a711ac5f04b4189a22dd256ac3a516a519de3018b4087f7019c1fd4241808a0902088c0430221090e0228242889310bc22443b387360eca2a6c4350ced152e219854c8a9310cc2a443cd8866152a02ac04100a9011e02383cc8797011c1e54447885e111a08ac0430229044e021811290370e1456a445d887a206a21bc43708b904a602581288257012c0954a97858a2a5a343c43d0d0d094e02682528ac310ec2b04475874e11d2344c43d0d1129f61d48a7c8b5f0ea42d74565887615922afc43b0abd158e21d856287a30e941e8468b887a1a2a5fec2c917f906e621d81b898af2f343884c5588c2043424d4bd3879e2f4a3cdc79b01192b56382874a87fb0ff456a88428edb1db400447fd90221ff23fdc8a30ff52d2e05b8b4a98a7169c1044c51824a0c7a5c7c121171d313e2aa8455097a162a54dc8a315350a0e1418344989b0eac23d4c4b85ce0262624c4570b19311e02d8148988b093c2ff82689887049c18f4c4189da13ac3a34c3f8aaa1d2a61ec22704c130ee4df8c39849e0c8261bc121096530d604c831b8096013418d4c33975626fa618c16b068d30be2a3854515ad1f8643b87e0985b08a42e6479b90ee1e6a615c53f17e930a627684ef068d309e4d089ad0a7e267a612c22704d50f1e1d183c6981330241e383f2984717dc33d86be984305c429b4c1f80ca02f260ec6e70e21306e08d84ae9833118423e4c17887a10e42f44ae7863e0c7408e8ae6982b0f246064c138072041a608c0670291303e033814a981b0eac1f44c0b809a013c2f44c0987460e941f446238e921d1c21e8623063a093c3434c0787160e3404c4c0580c202f2601c6490b4a171a600c38d023a0c7a5a6c63f106b20d45a68714893b118424e4bff8c8618fc51a4bfd8c4a0a2a5fdc2eb17f301941344bf791321c325fac6e70e651da6447876900112056445881497e7093c2f2873706392fc603382688f17222c3c54bef89b6184403383f2964304340e6849b0ae620f6590883c965f12c4259846f0ac12256597889497db1bb45f5c50d0e21208e41183fc97d31b7c36e860b0ec52f9e26a8b9b8eb62e6a5f2c32913212f8e297848c97c3146c27b4b4986420c7c1658b4897bf12bc1ed84b497bb092c18e4bdb8a0a11843768bd997822f3a5ebc47f169e16ca5eac4db0c222f4e03383ee97a3167c2d08a70979f141423e4bcd8d8a11f25e5c75f14f12f2611685c8978f0d641834bc588c22f0e23e8bc1906a215444e8710977f1c4c5dec78308f92eee25f86dc9773130c5944ba18e1e2da656186a09573091c569485f96d2217a3d9c6390e1d1ebe44687ae8e2f1be44f488ed004a285c5d08bb30e2e2ae23c2c7850f652ede26586dc97671be4526861117652ed619589c68f2f1e5c0464bb38df21b6c5264bb181f60c225d3c0ff06112e762248a5f811a20944478794804b1be44e38ba113d21bfc4d688ed149a18445d380250db61b7c06789330e2e1d643ad84c3060e29245188a25044a297c28381d308c2254c061847d05b22e745d7c837175b203c1cc4bab849e0c72531c35b14c52ea63ac8a78974f1b6c38b8308903f207c1fe4ba588c211ea5d0c6f912e62e845264ba3824212c25d0c6f9138e0cac5958912973f184436d4b9d86d60db418f8990971703245c54b9b8c22))) (q (ReplayFast.packedGroup 6 0x267423a891b06ce137c28981cb052211f441b82810f0a1f0c44c813703021c4438a809d813a107c03986e9190533ae36a8b2b11ee0cac4ab8ac713560c8418f824f06d6269467589a10eaa1d7c4d689a70dce2f444528a8b167a18ac31c89a30c0e08b42e34ceb965623dc19589570642091c69e8ceb133934f62368d0f1a160c2a675cb2b11ee076418f836b08be2b1c4d58d3b1336230c2828b83135a1d4c60389a70c2201946758577087e0fb41d5847b106e0a04407889907321a5438a4ceb83b2215c427880f14ea0e6463382d9123633ac49c486590ca213a69dcbb9133d34e65458b3c9a6f13645944d3589b22f82259c12109661ce418f4ac98e1a2b242b74ceb86b233aa41ec83d092d34ce2578321059606fc1c84c9993422b1c4d589ad0dce2aec40086df0986133c4cf8c27133a11840418c990935341e185820b0b6a217e42f871491830fac1d585b289c71a8446089951332202444c87150e1e15a4271856d0d8a126c56c81a50731324e34989db0dde1cc25f3c801155621344538c92965f12cc59781bf18852b1e30886df173e1d344d68d07134a1d644d3866b13262f9c4d084db0986133c47b899f184e26740ec8329065611844ba8957155e091c699891b0a0e319c56385729a670d7465c8308955f0c74190836b02122abc39a4d3189860f42683cb9f0e9a1d644c985fb0dbe136c47b83291a0e25d41ed824f04d20c7419082c103760e42683c99b0652341a3c7c7950f1e01c2697c14b018604aa696cac708f534ae3358b6d0e5e0de43778ad69a5311a42454d278b521b5a692c0f9091e00cc0a34d238a3612325bbc3bd16ed276e22289da9a431b242dd4d1f8d821adc161868a9a3b2eb442b4d1b8bfa1b6a68cc63d0d35219653a847c8bab21942ea4d178d8a1cba68ac6fb0e45127e2b5849e9a27118423e84971a2329d441d4d0f81de04044cb4d0d95821cba685c22b0436265a684c74d0db9341e55889749a0b168c2f34d038922170c39347e78c061f9a680c4d1091d33fe4ba86ed131d33f60e0814a99f703645dec513177a1f4a546c2d90c7e0e64546870e859b0b2c166874497771d545dd4cf7858a33da67cc161068d33de101828a96f30bac5bc4cf5844a0d341834cf382fa06040d080730f221e5a678c23b1731275e60c89d699df11541f947f38f8a1fca144c289041133b61dd85c90daa123a561cb3d15861a6a675c3070612087c65c4ce986b20c24183821f19b1339e53b889b0e1d1cbe29f872e8bc7200455d84970bc61cba577c0d90a262bbc3e94c5585ee20042308c55183214ec54d847b01a2036c2cd83ad114533966658947060e0c2410f8cc899c71184282870d1126226444e88010502214c23e812f01ba25ca670c91901fa21da66fc12508e22c2a0ebc44503ae2b6a0e1c14f038605f256cc6a10d3611142208ad8825f1414230853f179e126c097857295df2bbc44c4ccd93e6333266ec92b01da21aa0d3c1d90a0a15dc23d84110891066e0cd81a70ae5336e286892299b303f4076888e99af0be42ce87a099ab19e4380874299a703b407e880299a316ac12885e48ce719cc3984ccf91d6279c56b4ccd91ae275456b4ccb924e0d644a34cc9924e03b407e8888928310bc219856e927b0e7c1cd847a916b250445a893d15ad331e23786d6998b0f2c2ec45cb8b4e172a15bc69b0d420adc52f8446912f27b444b4cc38ca21c82660c9e50caa270265fc44f0b2132f611d85d6997711542c84cb981da03f44cb41d183a215da65bc0ed01fa220a65ac4fb0ae532ce1ae891c8d3f10bc21a869e9963104c2088482995f0e9c1d486d69147208c3b5877910260be445183b2995b10bc219857488ff1104281856e883311f420c847e8c2f185c39744e1873e0e6c23f419f88c6138423e419d833a067c3994cab886a10cc397437d8de60df43378730995319942f24ca78d9e229a652c231061d328e1b98c5e98b71bcc3358c5a9943040c1854c9f89aa2f8264ec039193703b44434c9982120012302c60509861b7a64bc66b0e5d325621f8574992715d434987349923166c2da4c8f88c613ec23e472993fe1ca4392864b0caa1bf44e94c8d8b2e16d2645c66b18be2b06560869a99131bec3268726912f004444b4c8786ba1c92642c29b052e01c413b8c838ed61e3a640c915128e32044a249e5936a2792640c46118cd12b625684b098ff200455d8a9b137e125c39785970bc70f2433285e298fb0ddc1bc877698f711243b5882493d3196432689e898f31bcc1b9808293d325844f44c778c3a1a1a63ac31d064206ec639c0c3025131c60ec81cb124d31be53a8c6698db29d42414c6b8b6a21f643e869a895b049c2b084ac98d303b443a4c6781b2141c23e4c6581961b5a631c6f3010531861ea85c498bf1bcc5e84c5d8106260a62dc72f155a125a62cc4fb0a06208a614c8a117a12fee2618be18bf61b7a5e8c66b0e612d4e10086d6806f00dc0cb4b19887e1a824e9c01113a52b5629e854315ad07ee13985a103f52a5e232847c95271d344e349e980360064008887293cb006c00c801110e9278601b888093bb03f4076888093b7110456b49d995761cc24ebc4c31445225e00d889693a7006c00c8880939f1d6c4dd49cb890615dc1d5843f07e5186630c8ad6939314340e9817c936306d4064812a92f7) (q (ReplayFast.packedGroup 6 0x257c4b1896712b225ac29f8083072e0b7416a866b115622a456f877b10a61f1462c85750b3e1a5c2eb4d7b8de60cac17889b7137e273c2308b6d1af622942e485970f4133fe36f8cff0db535ee19582f1136e26f44df84610b32329c5e847f193720cac4b2410d821a0dec6bb87f1010510ee3088b9f087635ea6c1ccfb013935ee34689c706560b644b98953060e0d6c36f8cff89aa1d8a21dc61105a209ac02f82631ac61d543a68d7b17722d9421d8cff136e26ec4dc89c50a0a0c2c0678d819832246c14086ed1132027438a8cf50c7e24ea67fc32905b210f44c18981130a263c49b846119ea27c604e8cff19f6246c48c80cf12ff0d64187443d809a091c1258c0706160c1c04c831f0246040c1ac8828887710f421d89ed136a280c4f889f5065225fc185881b019e2f6c04e4d7b9af635fe4b0832b136935ee6b8824b009a35ec04c4d719ae20c9c4bb4d71865635c26bec873065621d26bdc2471af6185409188749af701341958d71048e092c60388731ae602626bcc50d039a138a68bca8b16052c862838b2090db14fc3358d7510da21a43e488a71a2e126a6bbc2f706f60c5a55bcab71aeb16642f785d6864f256419388f89ae7048c18f4d7194a225526b4c93705b2262a6b2c6111a7d358e3088d5b80ca09aa0acc79b0f6e2b5c0ac86f5067926a61a889a906e6270a6acc53f144133ae0da812884f7207c13d877698c31544381874698af094419049d98dce19ac59e8ac311260e4c4ec47eb8fd629ac548889918ad1a962d185e70bca1a946304c4b8122320c2f445658aca163260bc5e70bd21ab46b44bfb84c602cc13344a5809e0c8425283db15a6099c134800d002e0b9c11c40d7849e2fec06b8d5a9817093c2fe8c0b09b62b4a06bcd590bfa1b7c1278c17001a004c00b8321063a06ec06b8ceb0bca0f6c2d1826704d208e41608c4a81af093c18e8321023206ec084801317f635642fe8d1b182e1cdc5bd875f0eb22de452e80511aca358c06b897312b225946b7897081af035c482891311f224446b7c53f1adb074c3738d6b8a1a138a06bc1cd01ae04dc3d68a8b0656271c4e28beb8dce2faa5bdc31d059e1cdc19080cb1ad22dec3444d698b520c7439b86889acf168c117821d074a179a6b2c8ef123a0cac48b4d63920e35864dd832b12cd357e024824f0bfa305c67585e70da216ac190831d195e06ec1678059013135662fe86df1a36093c60b8321063a012c0dd8d591aba129467585e70e6e0b3c36885ab156202646578b7900b229726aec24f1ab70c8402585fd16662b4a6acc24f063a0c840dd804b0bfa1b7c68d8c1701860c2c18482251aae355413483db19d6320c2fe824f0642012c60b8d1b063a030c18582250612355c6aa826903760e0403280989aaf1d341c283669aab093c18e832103762de416080c30612346c1c88351193e1d8a696cd2d0add2dfe4ff864d0cb2274a0d6c1ad16fd354e4ff86550c96274a6a8c5ff079e17a2663c703198d353e111830695f3132457c4d4d979a1c326a5c6c90b65352608e83229a8f04645834ac5824212ec5624d4580ce09826a1c11d029106be0a581af028d0aae15782ab0bad350604e89a89a7f019c1354d3d84ae0fb269dc6bd0e92116c2ac80989a1f183c35f4a7980ca0fb204ec09d12ea29e41948992912b225438a4cb985a209a2423c6e90c6e1c3a36cc7550db11dd63ba88470a9532662f78ac095eb2a2c53a850515ea2f3a613c1d917b314142b94a5f834e150452f4adf8e662b7c2b94ad181fe2b425cbc0d101b61db2560cbd10cd62b025b4c0f509252b2e3358ac795761cba53ccb2b11ed269e3a98a78934b1d545cb49a38b46169c129483d907a15ba4d0c5410a762b5a4cec1090641027604e8b9e93372da438a49998c7e1c524cac0b907d5255e1bb837915ad19be31786e90e1d19a6337866915ad246e230850517b1230e23080dd179d138e5658710883f00bc01c8266806700cc01e8266813b264c69d8b2b11ee2b1c4d5832b12ae107c04e8321063e091c12584e306d60c1c18580cf1a1e32e44ce891b06ce144c0e58c19106e0a0440787c311320e640c087110e2a0b4403486e50c561b5c1508627051d027659588f70656255c56389ab1a7626544cc81091186091c27183070616033c6878cb90186267448d83670206144c0e58291003e30644168837050220043c287c311322c9409b817d03021c4438a84e70139138e59588f7049e26941958957158e26ac69d820b04b2089411689391346190c2cc899b0ea61d5469e89a713420e4c2f785b510b22bc4400887f09c5266e2cc8ac7135626b459e889311322bc42da85ef134e1d7c64c48c3965623dc69d849513362b1c4d588c315a60c7409180c306d60c2c1058225045a24e44d18643190633ac4d28d3d135a1b9c59e889315762fd45e88c270ebe269a69ec599158e26ac32187530eaa269c4d082d90bde07642da8a8f951e0e62675c5fd0bd1320e39b8bff859e0e424cdcac71356266c46183d10872093c64f8b2907b60c74190826904ce2684267836b03760b44112822d03b226745bc839912722ffc282880715161c5220fcb2b11ee0cac4ab8d3b092a230c20f832119d6093c1e8441f88be2b1c4d58d3b092a2cac47b88c3132a266408480cb1a162ae44cb8307061634f400f80cf01fa) (ReplayFast.packedGroup 6 0x14146c6809d070a0c7412789bf192a26f430282290fe224ec5a688c2992b18e45da886115e22a4444c8d4c8d8f0cac3638a9395262712363c32b16ca26dc06e868d0c22362c10589c50dbe2ee44e787f10a7e11846af89bf1a6219ac6cd86c706d62db445288ab14ea1f244298b1f164a0eac0998c9507d91b1e29f80dd063e0424592884115561fb4453872f0d8e0c0a434c66b1aea21b44348109114e367618f836b16d9366e12b8aae9abf184436f824f04d20f6c2f48b7b1abd1fae49a832b191a1fac688c9c10eb22712646c9c70ea627023f5c93506561fac5e0c75f13811fae5b2832b136e26ec28286e704162f0428280dd179e1b343f5830297cf344459240a5913e22643c28281026e120c05283b10f1124d65b28963126a25b45e587590ea6259c4b8897312b20e4c3fa8ab797721fc249acb6512c632344b889590e9a1d6c1c9839705b22ee44b98967126a2594114853f08c225a45f3849b02120c8411d824f156e25aa646cb6512c6082c3088d9912e61d544b389590a0a0e5c16c8935045225a431c8715113222745788853176a2b6c4b58697191a2fca6ccc70b0d1a18443958cfe9b2f2ee44b2412f86a604bc6b84d93914a2a2c386412f86a604bc6c983291b2b2d944c04d93825e35a65b289b698d3123424580ef074504be30886df021a08945cf861105a2362c1a984d5098604bc56383291ad21d644c74ac7928227144dc8461152625dc29f8c69164224724a0c9cf145d04be112822b0436364c6ca8d9108c2089411685051b2e1c4448d88931132227406c88010502214c097893d12822f944d38d6912ee23144de891d18aa2b1c04e4d978a0a1bb4373809d069e2f944d38d69137a24ec48e8643106a319a6b4c3291ad12f965f289c69b27364c6cac983065226e26c9cd8f1b23261419489ba9b1f0c24067891b0dca1bb4657809d018a031c1a383490dae189c163828a9b1b1fac3de4ac79ae2086c115834f158d362e024804d04d136264268d8790022c926c2c32b136d35e650b8a0912461b9c29f8d7899c7141460e4c699ae2086c115835d158f31a418443538c222b1c48983531222336e3a686da86a72b1c4898353134e24321a9cac712262404458810d05a218441a9890b11f2336c47a824f04d20194603831c86a70434563891316ca240c47c820b19b60b6447a88f10452089c10c8909110618e45da8af111321c3c38a86e50dda144c04e88ef070a0d4c67c4ac7958e0f9a5dac6391af92b1e0868b9f158e23d46718bb5122111e6386889915e216ec23c88849afb16642f785b499c71d6447c890d19b7294416c822511e12b1e5638cdb12112b1e0868b6512062e7c30886df04522b1c47889110eb223e416c890c99b72d944818b9f19b624443ac875b177223e44868907120a0e4c1cb84610a7e2f9c24d8109064208ec127890b156f19ac55b8b6c99b72d944818bb58c221b7c563c4d50986241c48288f907262e0a432c8650ae516065ae8252887714fc4008abb164a0c4c041410d8c221b6c0868b2909aa241c26789030c220b4413583e31772241421d890d04c608ec47c8393072e0b644788ac71216093c47a8a5119ea0c2c2c0809d019e2f6c4884ac7921a23e416c88f1158e1d344888505176a242431c87151126227453f88531aea1a4c56d4bb58a0a17242e685970c561c54449889d14fe214c56d86970d26175a563c90d19fe244c3358b6d11521f146ba89090cb6173221dc10d1796241c5cf87530eb2244c47c8911072610ec4fdcbb9120910ee5c183e796ca240a16ecbb512e504360868b650c220b44135805f04c601346b186df17721b6c26a82dd07ce1d4c3ac8a07142e289451889c7149e0cac19489731322091c125830b107e026406780c312360c7c376838301390f9e02689c113f62924194898b048e092c603831f003a048c04c42dd8c221b6c168826b0dbe0f9c26a8bb9021a2d9402f82631ac60b7421d89b7138a1b9c4dd8ac71372326e18580cf12352b1e30886df09aa26ec5b289b70e562ee467f895913721b9c3958ce30c561aec4618665158e20b23fac6e70a7e14140418adf114a04d453a8c1888770e4c1cb832b065210ec3f8897112c62e0c4b3443b8876288c4e888d313de282450c89830dce1414123824f06161c442718871143a033c0768893113e226429e8543124a2aec3e182810e62060424182af0ce2027c20d8ad68877013464d809d060e0c2c1a78103018635f421d86e714061fd44c7443b8876336a6bec04d13ea26143fac24b0fea0c7a66dca0b142a248c29f850d15bd326e3798c9b1302282c50a8247061614fc56f888f01da336a64dc6f308c210ec517898519f6091c664830a887714fc5c18adf131e141c123830b193624c216ec7591382287c5088a2b07260e5c19583290a7e25b44c5824706160c1c00e80ed06a224b404e85070de62b7a086cb650c220b44135805f04c608ec346843b0e561b7c36d8cff09aa0b745dc8307061616041a8835d013a040c37980c31afa26dc4dc89cf196614fc08681cd0a0e25dc0028ade9afb0e4c1cb82d9128625144a389150a7e31662838ade85bb18441688d6304c609ac21d86db0dbe13541f1868d0e5633fc5b2805f009a08ec6b88d7f048e092c12780991afa0664091831f06d60e0c5dc809d0fe21bcc6bd895b1172)))) (q (q (ReplayFast.packedGroup 6 0x1ac642480ed1251186629f87d688f314fc35881d90652263c3eb819c882f1bfc1a88346833b24641ae819c86a708ac187419d92322dcc183830904363382085c6110db6042c0ce8c8d1a222f044dd853f11f204cc6b442e191322bc42dd413388c211e409a813317ce2f3a0cec10b177202940ce82e1082e243446f89f914920ca43aa898b16ca28ac50881d908c214142a6820b045a089451a83531299153664d830b0dda1ac404e8539070a206c67a831f063a030c1238ceb17fa233220bc19d05c2042c0528bcb134e244c50289e7146207645b28a1708c214142a68c9b06160c1c37686e90dd6033c04e8af5179e0d3c4278837126615dc3e18181082e028463d454d8a0a11840ec88eb140a082c11682251476254c1a9c6430e2a227c44c889d101e1f6c140885307320a6c14b8bcf18ce11ec5ec85770566028406d83ad0a821e3a0cec19d06a624343ac891086a7184436f819d0c222cb41a981d9021614fc26788790a9a1d6430c83070612086c115801d01da24b43ebc507055918661a8835d013a24b4379837318b11536052854c8be323a407680fd1572221a2a6c329131e076429f82ad0a0e24c42a68bad08c2076429f8611106e210442b88ad164a125c2ba8c79021204c41e4843f013a0c8458f834f075634f4183454d86d60dcc18e809d048e0d3c1838c9d06110d4e517875914550676085872b014a184438586e70a9a17c43eb8329165a1d8c4c288d913aa27d44f988d706a62d94105821b045608945058889128e11843218b0316d6224c44f889900d22aec40787db05020a5c0ce839906d60dcc18f831d013a030c0918257049609541848099069e11640f580bc833b0e540ea8135033a1ccc398819f08320ad430c47d7921a2f2c48345f18dce14fc2f887a98a0a2e0c39ac39509c51ac60ec84788be30f9c19485f106a636522f8c72b1772086c115822516ca223c4a18d790c8603b459e830911260d3c55d8c7901391536085854d121a24245e5822d120e0f9c3738c9a8a9b042c2a6822d146a2f2c5b28a27141a076429f84788a9b0ca4085835313162f2c4c281d90a7e365423cc50505590d4e3738bb90c221b7c1858b6509aa033c1a988d9141611845e18513124e0e5e66480ed15710d4e06786e703b214fc48d81a71ad6248a0d3c8d101da2ae466c410b9772029430889051372287c0868bcb0eb2269c5b28a191446289450481d90dce14140858a1b045a0c2c067871115ea226440387ad05020e64241836b07560c7c2e681090d6204dc028826a82172ee450f875914462f2c50c8505134e289437389b903b227bc085830b019e1c442718af51132150c40387ad109e0a041cc857709060dac1bb83b1063e042409b812f814e1e22086c3291772260a085c22504161b9c5b28bb9143226e4504894511a627bc0ec85050c862c0c2718b6b113e22742a1880f10a60e642bb83770142105c5ce40a58c2204341058353173e04bc1888b650fd6086c11586df045a08945dc84d51186042c50c89b9143e282450d894511a627bc43883970eb2269c16982d7017e288c51286e71606141432184e3113222742a1828110a61ddc3ca87a9104a04540d380a50d9a1b2423c410b8c221b7c26a822d16ca042c51389bd146a28341c98759134e28e43fa8a3a8217184436f84d5044a2d94105854d021632341cb82e10e6a269c50888df13f217c44a6473592a628144758a170be3190c16982d708c2141438a8899113a0a044298a5f17b10b861708759134e293a170ca470e9a2922085c20b16ca089430886df09aa1534115821b0a7e042c38587591a2221e400e8397055a141c49680ed0fad0ab62b9884d109e200453a8b2502623062085c72b0c221b7c26a87630c220b446c586df044a082c5b284d50a9a17c42e78d310456086c17e8311021620441b582ad07260c7c18e832d10ea26d4091824b0ff202643f0809b05c1042e29f8611044a08b4115821b16ca0b446c58d1110f2280c4738a01110e25441c9839705a60b5c49a825704961cd445587c910a62c942ba85730216104c5ce47358a7e318c39a809d0cca2a4c22c809918670e0c6b94a938d760fb44e7c429078d24d629f8321063a2dd40848123164a02645558381114e318c04e45f18a7e2d9416886110be2204443c8461126a1d64520824f14ba2abc1ed894b8cca17a249acd5f147921e650a87591421204629f87f517ea250c68b88a48be30dac1c98c328a9b27cc46b8a0b137628ac4a383930eb2269c16982d7145e28c43218b030dce224c44c8abb15e21cc439985450a8e1ddc046881110f224d42f88c910a9924d62cc86710b760eb466648c38c221fac09786df09aa2ee40868225045a2d945cf82d10d1a357c49a88c312963254549872b0ec6353443489cf05b2251a6a6c9b905b22512434c46110d12a4e6a682d9152535364a8874d12a521a629f88690cd608ec5574c95936e0b644a1493585a22e7c09787eb0d1a357c30886df09aa2ee40868225045a2d941058934969b17bc2cc8639169a325249ac8c3126a252e4df82d9129524d631c85990bde2ed44308af11522226449a89b7137226ec2308505179e2d360678d06926b18e416c8715128e14144a148c3937a0b644a447eb825e2d945cf8353021a082c168893506561fac36389b701ba36644e387551376) (q (ReplayFast.packedGroup 6 0x26e44d788c5136626dc4bb89c708c21b6c3aa89bb0a0a0cd419c80d9123a0d641a7893b013a18fc37682f70e2a221444988990b2e0a0423d8c5507562f244de43398a0a360219ac307118e086c11582251b1d069e33585ef034d04be097870b0e56042c346861119fd09fe5b9827f166e222213fc0fd06a504d629f8132825f04345dc861112ee2d9436d8b29136e13544a08ac7138a26e429f812f19660c1a097c461164104360858bb9014a0ca40868135025d069e31c8ac2826b18445b286db1652260426a8a0b03b204d450781a7142a1d3450b86b1060e08944a1866b041608b450685990bde18f463541a78c221b6c59484d50d1a1c2c3b18b65026a283c50588cf13d627345dc833506d60c7c18e81090476091c125827f141a18e42cc85ef0672069c105822b176a223c42c8af10186200453f889910fe341c6ba866f0e1e2d6c28482b90d8a268424d41a7860e0c2c0d380c306ce04a46758705119a06f45fe874a8673233c4f58291044a33d4674830b013a248c06780c30dda0dbc2868bed111e2e8444f801f088a110419bc7c319e509fe5dc8611045a0c1c18580c3111e04a402f803b012209ac13f85cc866b184436d8b2909aa1a34385876316ca282c1cc880b0f8e201c545880510020cd404e8cf5070a250c18f863f151a042438a86c5093614e42b4881b0cca1a7219ac6ed17da2a344918ce9128504d630886db16ca27b4468868d1772093c06b8d5f1aba0c746748d5506d60e144a1874d013a0ce450a412f96ca2822086c10b17720294308812f021a1b6c59484d51432076419a813514460cdc12780d7063a0d3c1ac836b013a251419cc6ed15190cde5dc8b2909aa286430886db03b20cd409a8a230a0a23541e88a1d066e0c2c0678af5100e1eb4427839915b60dac21f831f063a04240618247026e21c4028803b07d90cde105822d169a286a09ac74d026a289219ac309060e00e4105821b045a08944388a1b128a030c5b9863d063e035c1b58339143904d61a8835d013a035c37983730c622872097c4770652042c0528611025e1b6c594874d026a076419a898f1406153419b8951044a0e5c183830b06b2033c49880d70a0e29042f88a390b9a0a7c6b1826304d6017c21e45f193c6280447389d70bde0ab441985410a761f1c56c433783b2184436d874d165211843468bb9052218b4105821b045608b44438a390be20c243eb834f013a1fac3fa8a411afa166442c8863101e1f6c1cc829706660cdc54d47f582e20a444f18a01140623a40ec86110db611841278d5f16f60c8418e85e905822d2c176810901920dac1e4809b015e06441cc84f9100a201c4eb847b10021f5406d83ad093214ec64247eb906e20cc4078a77073235f41b58bab14811f5e49880d718ce29044198a771af917c62f880c312620c7c1b587d68c5b184436d874d17720c1c18585f11aae0c7c18e80c3048e092c443812900be0244176826a8a9b04bc30886db0e9a0cd44748329131e042c5dc862b0a9a0a4431e8a39045a171c2e683070616169c01d83a30be2030c6ab831e8a9b18ac09786110db61d3419a89e31402239c5018329131e04d40ec8b2908ee042c0528951044a33d4183830b013a0d6406789310a0e0e5c2e68a390c5a275c15688370502150429d880f10a20e642bb836f13b50e5e112830b165218441f1803b04d6099c173843c866b04d409786110db61d34230832902162ee40528335072e18e43f5822519ea15344f847eb865224dc4a4822d0a990e5e052810b065204bc30886db026a0cd428281d90eaa11845dc8715113e226444e880f0502214c1cc8bcf08f62b6c1b580cf075610fc1cb809d0dda1fac1128c9a8fd702940858329025e184409a8335177224dc45b854d063a093c12b877d87a20fb21cbccf506120d3c64043358a0a0764230863f0fc21c5444c889d05022bc4429893d179e11ec0eb8cad15b6309c06780db082214ec19a809d0616082c116839708f30d3c18443979232035c4958d7d12510cd6282863f0e2a227c3ed86ed190a082c64d4135825e184436d874d0eaa1184194810b0d1a2ee40528479130a23644fa8a2f0efa0a4431f87e1124e0d3c04e86ed066a0e5c44f8a29101e093c6af8d5d06420c741608b4b05da03b4064836b015e0e640c8813509f22f0a3f0c0d90a2620d423e439791b20cd444c8af10f62249c3f0839706151f86105822d1afa289a3d8c0d90a262f0a3bec947199633d46c143358e221c3c289863f19c904be194810b0d1a0294308812f066a11e45948cff09aa0d441ae8985013a035c63886f306e628a4318cc29073111e659484d5130a0c1c184820b043608ac116822519922224513894702e2072c061863d01ae0c7c514836b06732a3c6be433596ce28c2097c46102161a34052861103b211e45f28cff025e0c1c184821b045620fc07680c312660c7c3be8c66825f28140ec835106ba0d6c04e893301ae254c06c850714861f5c1b5837106de0c7c08483350f7e0ffc3d78281109e04dc2418577004e04ba19ac8eb140a05f40c0815102aa0cd419c806b00de01b466787890742199c318879d0f6204da3ebc1d908c20e64637880688f3042c0ec868d17720294308847919fe1864358c351013a31e41b98ae48c330c1c184821b045608b430c86b110d2337406b8b731ab9) (ReplayFast.packedGroup 6 0xe62239c63f167910f63638d6287cf032467543979b0a258a1a9c96b065626fa19cc10b01ca35c20e6c10b01ca2d9c6b0412f8cd618e42f7812f0d360dac43d831d14fe08ec6ba411192d20cac4de410b8c22042c59689068217039408589130222073419c890d12120d4c485824f16ca240c48088b10c222ee436d86df1abe241429f8461155e199460585e9094a0c8418e8123058202621a9cb6512062ee4434890486730394086c10d11e90c062f7866b1a1907360e68ba91221073647c8b651206141408589130dce1c4444e8853039a27ea17fc59914fe1b9c56b87770c6619c430d87cf0bb607dc120422986ee19d439841cd8a0a14fc5c183950ae5044608589130c0a241429f8229039a23d45708b6512060bfc088890d0eb223e43d48910822318440e688f50216244c1148b6512060bfc302890508c21b7c570853f0602093c485866b0e5e22b445288ab1152203c3f68a751516214c3e38ce302222442180caaf063a19ac352890a85ff18145b289030c221b7c57086e50dce1bcc3788911013a1d6417f824f0d4a0c7217fc90d11f22414230853f11f622c445788ff12160f443358aaf04aa096c15f824706020c9c2e683ab077e220c17f847b1a5a20b42228441157634ac1bb8b6c864f196c2df82ed01760fb2180c9010dae17242e383b7077e19344418473003108a6308832f0216244c30289050a7e16c407288f311f623fc5b286db1206118411487e5100a20b4426887b1126338c488875911f22434528847f11ea357c485866b02221b9437986ef0de202743b58813155e092c123888305fe11f423d80e307650bfe27c850711de0bd61ab81610e4e32241a4865b0515044630886db0eb2243408589130cd6039447c8a5111ea1814482853f16ca240c479847f08c21b7c2d888fb115e23fc052872f114a22ac45387c9164a0424088850709f623bc17f8b0905e600b418184f905e20c7c04e836b0dfe0d5c1cc87270ada18ac34e42f38766204c3b5859f0d9e0bd4179876885ff038c06a82ff07421e82088c47d08f6066c07180d507662b8c08842298c0a2d94481810b1226241429f88011576073459288f5021208a4488800517e908a630886db0c0a24143ac890d1abe367448541cd81ca04365288326821703943088b651206269c4868b9f0e9a23e44888a510a0a23d40858af111321c54086863f0c7207344788909077e08a419c410b81ca2e7c47c8a5111ea2d94481874d1222141447989a7121a23ec45780a50c220c0408585b10c0a2414230832f0672082c114821d11e2220c31f80bf0e2a227c44c87db05020a6c14b847d08f600ac20d826d01c20ecc47788130ed209cc04e8705070a05841a54339920222c430882631ac6091c125809911060cd60918614865f017c117826a82170c040728b9f11f2294447a8b6512061d3448888f3134e24344848639065e357c485810b1af90c060728b9f11f2294447a8b6512061d344888505134e24342b3810d1126227c44c87db05020c04197cb65120611844fd430181ca23e452888f50e9a244448688f316ca240c052861108fa11ec06780e106020bfc1d588ef065e24245da890b049e2404458831d070a301c62584a50dbd0cbe308890d1222073448088b1065e08a4117821d04aa23c4441829b00d20c8418e80c9070a2d2c1b1818e865f181445886110b9a17242cb85a307a22a6c376809d070a0c7412d83ed01760cb62128436839b18ac31f863911e230b4484410d920222c430885b70e2a1c4404e862b0c7e18e4372838511e2242418e831f123e08a42e6824702460efc657410b8a0a0c0438a8783179d03965dc810d120a029430880e51226042c4888aff120e14fc0e68309019e2cdc65b88ef16ca240c47c82b588c209be0e9850710c9073647c835d0d62074c477410b821a042c5b38906825f1b9c31c8c988217043407289131772241408583e70a7e043c5558b2502122e0c1b58313105d043e282853f0dce226442888a70e1a15bc347872e81cb2ee40868905021602943088b650db623e448187550e9a241c4888505025e23d4072810f0502226438a87110c7e1bb44788cf50139043e5dc890508c229bc5e740e58a0a118447d88af11fe0bf4105821b045608b41128883121223c405f86390e2a224c44f889911362274400880f0fb60a0457887c710a60a6c14b8bcf08f62ed401583ad01ca205c023849d092e0c4c087839903a615ac0ed869d056a1e3a072c7a30eda0394137827503a62a6403589a0825f0bf4188832f0fee07340978b70839b141423088fb11fe23bc06b81d3121607341858c9b019e1ba43758bcf05de0a044288a5a839b082c1168b4d121104be282846111f622bc1ac834f11e2027431f86ed0e26326c44f88990416086c11587db05022dac441829708f600ac05f82730ed904360858bb905fa0294308810d025e0c4436f832d16ca13543fb81cd137226bc4628397136e26ec28283350672033c06c8b9706162474105822d044a0d3c4de893b013a18e413986ed0e262cfc14b41cd8c2204bc36f84d516ca0434085868d17721cac4dc8cff136e26ec1a983070c32086c11581cd10ea2dcc48e43538a7e32cc1ae83510a0e073406b809d0ae626fc3798acb109904be0868611025e0d4c1cbc9c719b627121a9c12f021a042c5dc861116ca))) (q (ReplayFast.packedGroup 6 0x224c55d872f1002118429f849711320a0423d889d10a6020c15c8b25034a10d402185730ade02a43bb87dd008e10443ca88250cd61122316c39b11450ade34f82b68c371d5c69d4619886a19a2302c42f13b517d621989a08be310cc61745e388662b5218acb4306290cb6117832c86731b5419c45d582162d222e8c5f51acd0bce00a82f283f70be40fd443d85ce10f20c9c60903250cbe304832e8b8f03fc66c45b793fe274a21cc04f08710f4602783d089ab281c00884d48b3f135c677456d81ee15ae115830a825706bc095454d8a1a1c52284c60d0ebe1b8a27dc09100c204ac0a444d5940e006c00c883e896b284c2348a20865b18241df8193065a1732252c60904d510f60328c3c87b312d41ec84ae87b70ccc4b743b38c1217121d0c5f51a090e5e31f8a388717042c569435384960e0418e43438b560ea219cc48b091a00ec06183a8866704b40024327842218f46be430180b209aa17acb6318bd0bce00b8ab8836f06dc1c842dd88e2049425a42ad84560404185429d864206ec18e410d9ae2043212dc705070a1d120f8c6f90e8e1d0c1678687080a102c30e87210e460d7429941d78c7a08445a28d7c839b175434c419588da0c2c099c21b04560e9a098c50d03a62252088c48f091a0eac27c885f0b65042e025804d064104161318bfb05d90396125838b0639037631c8ce71769036e31086d6814b0b9c02c8c24804711b406184908043030c18f40058c220394085800500421b6c3a682dc8043001408580e50c22008419580a505ba008c4dd40a58c221b7c085800501ca0b74261810b00420cac19c8b6501ca2e7c3a98397138a1fc406e80a50266246c29c80da814b0e141cb809d01ba2f6a010c00501ca18444b889730046259c4d380208047135436c402181ca365c072896d02160ce45b289630a0a00144b9895f1172256c052849512b2076401080230e22036c29c813281b71b94376874b02220272011c0a50672141408581d900421184449889f113222744008a7f101e0a044298bcf08f6309c0eb8adb0262034406d85390a8214ec22080230dca1ba424e874b05de1dac40f89db0cca205c4098771008e0ecc11e8d748047184419c85390db614ec08581d9092a039405280230e9619940828111863a0c7c127824b07ce1a1c312834a820b150404e839906de26843bb862f102a1dc41d9859d04fa186a011c6d10e0a2fcc04e835307320e8445186cf0c5e199c199861a80430dac1c2809d0dda20c2002c10b01ca35c4085802101ca184400286e712e22bfc4b38bb912ca14fc45d86f3013a1b14372872b16ca1b6c36f896312b21d640ec82ad09f2141c48b83570e4e07c4011809300ca044405d80b7015e065c0ca80c5020a302c01d877c82230d5c39386110db61d644b68b6512c62bfc4b38bb912ca357c5ae835310d225a432d8c8913d20a2c532402386ae184436d875912da2d944b18aff12ce2ee44b2853f12c222ec01181111abe0d4c434866b12d22abc644824b048e0a2c1a1809882230bb41608bdc80430014373810b0c220cac19c8b65136e00844dd84d50efd008608580050dce1bcc04e8bb906561b1437280e50c2235fc4e288c70fe21b6c36f853f1a2200841b58383070202640328111017607341278c170d4a12920e6c7f10656231c1a983d116da0fb445283ab14ea2e4a088c32b087a3442010c31f02120f9c592834710760d5c53a8c671239001608580e51ae2042c0728ab702160734072811112b207640528b9f16ca0e5c308853f08c204d44b8875912da00144b4830106a619ac39788ad1156203c3e48b25021200844ac419380be0efc1f64005822203945cf810b039a2d941cb813512e21d644b686110dbe118429f895903b222ec05280051afe16c415684f90a0e245c0c9886906a5064e24a8611049e2abc3328c0b19a217a400683db063a0c841338b4b07ce030c11c829d0325044605280e5021607345cf8b65072e00146bf86110656231c17a89c51a222ee436f87590fe214fc23082f3013a096c0888869137e093c557831d0cca0e0c1c085e9094a026212dc7f108c214fc19588c706020d4c1e8866b0e5e2abc452824b04aa096c53a8b930756172419385cc85e72d941cb82f517721fc4230853f0656344430882f105e626f418083530cd6316c39788a5115229d43d087c71726165c2e883ab0d3618ac2e24301849e168c6548aae85e70bc45b28397000a0bd45dc87f108c214fc1958d11118e26cc46289af01ba35fc308830112760b8c17380990a1220b45c983b109f60bcc0918c3a8a132a6c2cb85990bc626fa180c2f10a7e084431e8303060231fc3f244fb865626cc46289af16ca0e5c3088d1117721b7c3f8853f08c20bcc4df824f1816199455742f388c20374335872f114a229c53a87a117261064647859905e50bd65b28509072d0016002809d0a1218446c58d7f05ea0cac68886c704c6358c135824b048e026402f8c3310e90bd65dc87f108c214fc308895912e207643ac86ff1abe25b41a9866b10d21cbc55789691156092c123832f10a621cc2b984f90a0e0bd448b40058a122ee43f8800512b231e4456880f09f500165dc87f10c221b7c6c58d7f16ca0cac4e28d110eb21b1c6af82631ac609ac12582470132017c1f188751af6048c0024509826a2ada27dc37303b2) (q (ReplayFast.packedGroup 6 0xd344a844138826296456b49e1824211a4699831e93b71bfc09084690642042c65782051569275e0908147028a02c42ea49638a5e0d7c4bd8726831f0d5c0c7417b82f614bc4ed897b06be275a2b1c563125d256e29e8cb492af1afc522403789b600dc526491d8432098417182e7013100de26d8036922706c448983909113092c1304445843608ac4444037806e28b2196c3bf123a0cb445c832e806f00dc4e142b5843608ac4474037806e2bec2688ae90a7e11144978abd109a2aec63c8d41056a255a222c44512af011c52548a1875608b453784828fb30c2459b80e901ee21c215ac35106122cdc06780e901ee215415a888e806f00dc4e1413f80b603c409f4037806e2bea378c3a70fb111fe03081e3028500de01b82879496011c57441dd86d62e4209fc143021f07744b1403788ee043c03388a10212012c08c811d027a04fc51f8ae90a7e158c592892f10022aac42688a718f2350437f835708fe02641258381068a0a1415e82871102098428f803688ff14fc47189df13fa026c4648a4516da325c23f86f09193019c30788b911922d744f0826a8de31bbc37889569143019c23b8ae90a7e158c49783211142091c4ad43c586360f1419145e38e6208a433885e29377141c0e98adf0d8a26ea4eac9d50e49245e024891693cf0b3c2f248118a0e2042041c24f1732020a4f1c1c5039e1dda4ebc9d70e49276e4a28c791271275e39389d58cae1d924e9c1c90ae5043e087824f09b60c8408c813d139b271c185472f81d203dc44044978a7e318c5568b24821f136c4e184d109b62934516810f125e2ba429f8562821f131426d8a13145a239412780670bfe09a4087894b023a07744e98142821f136c5108461149a14fc472824f148a1cbc1e484971556229c0878c79149635041ab87590642228455780af027a19940cb85e50b52147a397c5e70bd216a439748a1827e2732363c0e701e221c22e2c8a118f1158e4b78a1308c226ea0c7c52f0d8e1bfc3b280530e4e158c6a9846b0b8905860b0818e93a7039c0788c57110127360f185d4938f086c1158880837311c409281b90199270612785ab043618c24d7cb37061226bc18346fb8df6349a018c031007a0fb24dfc0ef020232ba4dec12109762b1469283a49377038413749b58e021c0c00d49af807222024d0c0f900b6052a4bbc251110125ce067814292db093c1914653815e0642324c6530c9216da4b5c7030ab61d0a4b4c11b028d08be117821d11010ede1db85c892cf082c2d98d6507560b4458c8bee92c7078c04c49618ea61d54515473f8da60c7c39f84ae92bf078c4adc14304f703c4073888084f3106c015827b0ee209e413e8ad6929722e452e4295887a0b9c14a8880928314bc5b449358a4216da1e0c703078124c604c887d1885248e085887d10f5247e1238a32923b08bc03a803e8967131c25986dc9227024c0f6405780ae052a031c0631225245e03180989227078c0a5490b80b6311c0a3889500720982484c4f90a1a123407a892e92030f244a548fd98a2220247cca6910f917ae37c87510e8517962f584390bc914c634085a90bd5147e28f85310b6d236e38088da91e712341ea849091d3168c36b48e78e0219e43a543c5849602621e0c3c50782238620688df8032006c1d148dd8e4a10ac28d85b691b3149c28b85b691ab0ef424948d18e0a1b5a467c9c10c963302462c04b009e12c2461c67f01311fc629c84e28eb31fc43ac464f8fe2193a0d6c7f1035922ee3f88b2e8c371fc430d48b98fe22de2008c7f1002100663f88018916f1fc447041658fe20592451c7f1123d06963f881a480371fc400d48958fe22d2a43ec7f1180d1ed63f887b490f71fc457348798fe230d22eac7f10ba921ce3f88a9c8cbb1fc455840998fe202621e1c7f114c105be0c7819709de05ba0dcc1b9095d08d632e823507861732432c5d11709153e2fc86d88773093c2ff84bd19be0f3c2a785e70b5216ac2db83b91101217e245803b0919112e28d852b0b6d02d605a80bb04d10ee61dc844b07d120d601d83ea895b0efc1d14339947e28844c684b514260f3c19c8aa7095a13cc36b4831809e2d52417ca13125e14bc52544138ae6104c2ba43398b561b541e784b916162a9c256804b09d60ce240bca3f0c1a28f240ac5af0dad1fc64ff8b2b0fe1204e26c8b9a8fe300144ff444586ba1fc20e8c44503a1204623080e108f91fe62308c4c8fef08ac3d147cb9516307210bcb330009002600487cb042d1fd61ac87f181e60c223f5c45f09351f5e5728c5e8f53118429f826e8f4703dc187478f845a1f9a3c1c11906411dfe1a883088efb12441f0848c8ed70b5c56b476986a20c1a3afc2d90c7a0c9c2f7887c8eb30a741a980988d3f1a7c6be425184a20c72397c2c30d111b6651b8a450c72292a363c6ff159d193e327865d00351ae662e898488571c8c21587248d6323ac3aa88d68d4b29345168757148903460688a968d3f19ac43e44258d7e109435c4699892218042b746758cf21af2337c22b10ed058e3848163068d19a62388c1a8cb71e6c3d581148c9b28ec1ba89868c67144c5e24631853a0c7410482c7072118be26c85088b8b058c46e456f8daa171215bcbb30a361c82144c42f1925011602282b682cb004c0b241a5802a23f2054c5ad0511011e28286e70e22) (ReplayFast.packedGroup 6 0x2f4c21f83c913122b242bb82290a7a076c17f479b95e20a04690847a8da7131c22186d3064a1cd602387d912c91b4e192858192e22cdc3fb8b0f110d110e4c780471305108601b89c3131a104e4188a5286f709dc0a784128003110c0008037160a2f841bd83d100ce18445ea83f1084210dc04980bb0b0202d2221c4db00010dee5dc80019426270c1bd87350eca1f8c418892f06a20d6c6a08001129d0ebe16882d904d6183c5224113938e0c144b440ad9aa2099c51f860f17a22912000c6f30a0e074c1ba8adf0a7214fc5108669138e02b43f78000815b271c47189df13fa1eec402839905a20b5c16982d9148a1b4c440830b03e6033c53d40018a0e1bcc1ba81d315be14fc2a1853d05ee238c4ef89fd025a1fec19e8b1502a209c413982770f4608ec6bb81130f4e1eac177876d0f3601bc1d780df00020b5c2218c6d01591e8e2a1853d11c6277c3d18399101a214c2bb8605148a019c30782668f470b446a2476594a61cd224bc54313a510ee2bb82af01190dee1bd8a12856b2cdc587888f056a1e8a1bdc7650e6a21a44ac886d19660d442838993098a0dec37989b900ce14fc230849708762b7c084882d038225cc23e486d966e2c3c3fb887490d31cd41ba8a530fc624bc0e9850710620d446a086f3098a356456f4831966e20be39783088fc70d740798b73138e0c3a3b2c7350ebf0c944e1473596561c9a10cc227043221da393c03713191b4e02d860f04d519be1a88b370efe15b407488768c63086c33744938b562ad2083c35d020e14bc369846b0926321a2b1c3bf0b99153e3bf8345060e03a407b81ff10ed12b607b8ca485bf17ec59942898dce1cd43738b80811b02ac04682890fc60b7a249c7271aa61d92233cb27007a0fba22ec6f31a810f5e1118237110108ce119830687430dd41b98974868718445664037806e2ca45268053806e2ca4029433f80ce0774099405380ce014c01b81dd02660cfc127810b053a252c2ff865d0b12086c11583a4826703ec0a3830b0ada012c10d81330746123a026c1dd07de2c9c1fd891f077e01341d1433f806e014c0ee810b067e0f444ff8343145a288451f8a37142621a4522434393fe183c0bd8b27045609aa19fc12113ae22ec5a38962865b091c41085a70c620cfc10441dd81d204640a3417b91720bac08e85d51a85055e30686e080a700dc5948052810718340bd4053945a270c0298761006e239452586e703ba093c2568321144204740238083142622945458b3d183a2fac27c892f01ea124c0ab85e5065a10e41eb826908ba052a196c3a10a9e179a0eeca4b03ba0f44510853f065a35b4497432d9496011c50980f5181e292c1a1811d0232011c50980f50a7e1b9c47281c103c6138c04c84f906a6124c6a08c79114a2a2c59e83bb065a1b621a1c0470686284a0eeca3f0dce048423381dd125e019c0e98beb0292224c44f8abb101e2f443988399148a1994168860f137a1afa1a1c0f5028a11fc2ea418f960e03e41d240539386063c01b8053021612b4510892f0a7e074c2b18a210a7e093c190810906862014426831d0ae613e41278321023a0dac1cc82d1188a018409d809902ae279a1a1c53f10022aec24d86c50105063e01b8053021612b4127870b02e20c845108109023204741a18a13105e03d40c781570bca2ffc18e43438a7e093c230849b1556229c63c8d410eb22abc03081e30cca052c2f280f1068512b6127812111762e544b68b4712160e92233c9d701ce20c2196c06706590d7e335875e865b183c45c8b4106590b1e03383bb0c120fba0bdc8b904d105de4728a370c120fbc48f84ac820f03d45f1405392de00dc083806700a605ec16383d1021628fc510892f06be042408c811d03a614fc2cc88e313be27f44368d410de60dcc1788c7915be22b445288ab0a1613f440787ed0ffa1e844298399067a2c542338575029e05dc15480ab15ae0c0c3cb827d042a1db2436c353013218a4522886d13ea08ec42c8295064e253a314c60f13d90d7e0338b47028e2c1c1abc0f911010cb65ae8b54858f288429f856282f725bc0298121006e0c8411d810711760f244eb810b147e24bc2cc806702422d1c4898a1303ba05245c888950a0e033c4dd8539095e117c23883a708fa00e4416826b14fe17b42ec405380ce041c2d8810b006e27ec418805301ea14bc4a0835f00c606bc0a5848d12f6055c1de83b5013207042358caf04960d4c43d801b0c620dac44a82c7059e082c59c86290bda183c3158941075603d42de885910c62aec407817b07320b64522405392de019c4fd8a3f1442284c2cc846100a6350437982f1194e31e2029c3530dfe0d5c4348053148a02640f188c8820f042c01b832d020e0f4451b89ff80ce182448f83f107de0efc5aa8119029226f605c85d4820f00dc4eb8107146d244e0908469160e26f2083c067024205240858b9112262254083832f160e276a083c60900ce04840a486ff1722175444a80b9065e09ac1f981070b82031c36b432d821600dc1968a36906304844eb88bb168e03c41d2432d80ce27ec304891f16aa20c407883d1035e0cb24fdc11901ce051a418c9d7117603c4073883093eb19ac53f8abb1aea33c45b649f1870202624f6c45907e122ee09088ba93ab03a44b1c0f707490d7e07a835f0a5e258c4bd89d493d3))))) (q (q (q (ReplayFast.packedGroup 6 0xca41a189df11c627f44c686f314c60c2c183894f019e0d744978507092e2b7c29c853f0a7a288410c8a4505ba28dc109820d09860e644028807101a2aec1ff8853030215dc03780a109d5130e16982d70f2e29ec3b687bf05020342210c2890841111602380d70e560004002844186e610ee105834394961da46a040478e560674023896f05131cac1a1413593ba24ba023c72b0e16011c3b080d7087614141448329131a150c09a8a2113fa238c4ef81d90dce082c18580cf183a2bd444c88070f5a213c45282810aee120c21f8cb1005a110439883990d260b440558a450796178c2fc881688830dac1bb831d063e310c125810910f204dc04d87888877011c210c72b0841011e199870b0e5600040238411120908ce1a6823281af1cac23b834301ad010e021865a8823130c5f4402186d61934010884887971b9c35f86c10cca18ac6c9873086fb11c409284ae84ff1b9c402880715762a2c398870d0cca216a06bc0d7033a00044b7827f06d60dd41b98395121e27f44ef88e3149626346a086e70a0a04d42718c1d14421cb4449889918860c74410835314fe0a0443c823b049e23f4068809b147e007c63e87710fba16841e585da84ff1d84208842103b227f44718a4b0dce141456f8a8d183a150c5228893113e227455d880f10a61cc41cc85770cca0b4416982d7087e09fc1be86be884300044874411884207644fe89df11c6292c373850515be14f42a184108843000448888f10a0a0a2429e8543044a10840e98bc711dd108628286e7115e23ec47f8411983a224c44f889d1576203c429873108760e621bec603146d0d261ff87ac84ff1dec41585050dce15dc224864108222fda06bc42108820df4281827f02e2072c3378d911752298c06b8a2b128e28a416c8399100a201c55d87d518be02741a886ff0efe0c1c222822d018a289c1a4863d04da0a5a337c36b06ea0dcc4c2809d0dfe0d4420b866f068909fe1be8441124e0d7413f450386fa28b21d7c93f0a910df6210833308820df41a8835b06ba10840ec8001125e03642838329131a27f44d48d41129e1bcc56f85390a7a14fc10c8a21148a06dc18283af005e040c06180c717bd0ebe47288e313be27f4165823b049e28fc28183af0731140e3798805100e2aec0fd83ff045229ec1cdc06b03010b2e14e88b904c106de185822b0436271c47e812508e22e5406682cb036d0df621083330a05086637981d90a0e125c16c8399100a201c404880d15760ffc53a87af10a60df40c08483055e01b4035839b04321e2402181368cdf0c240628307021600e40ff8cae892f150c24b8adf109e29d45e645038882140c1b583731a82105c30cc77f018a26ba28dca63129d140e21081d90882140c4fe89df11c624bc06c85070652263453189af060e253c05f822d146e1ea45108b950476093c51f85990a3622b445288ab1152203c3e18a7510a60e640c0847d092e0b4c16b806d05261b343cb87990ed9146e283851b0732201c40683ff14ea214c0c08483179a2af420d806b0bc5146e28382d70a36215c42787c314ea06042418bcd0836178c56f451b85ae0b64283895b092e15dc275806f08221f42281c441082b2dcc4d74411882210543cd44eb8892209c41282ef0f2a1bbc3394441800200140ce896e884300041eac005121d0b7632886030fce173436a803b0206030c16e83d5095d0676000819d000a270a10cc73104321cca1bdc8470ed50d0e0008004855f140c22085768433150c30c419d80020014000832b121d04ce079897e80032cac0008a4c811b03e457b4001811a2ca4000408d89b60006516808d00022d944e1410788d6348a046c001006e02340ce81330432041c544421984321344525837501f623945108195185624243e588a4850f0654246421981f622fc4c78983032a14fc268848d09f20a22099c0fb097611a4247848d055e109c10c81890a6a13ac099421988d2123c1878aa9166e08ac46283a2833b00043b28a8900021d9404681078ec618345664007800e0a1a046c0010686000401b8219011a03ec0ce837508421dfc4fe89df11c6041c510892f1062350429f81d306b61bcc17b8c79129e22b4455880f0ffa214c1cc8b15067a0b5c169837a884303ec234848d0a360abc21081338cd2019c099442183661582157c0fb181d067607d866f033a0e844ba81d30de60abc4c186b90a7e22ac56f806715d61f2427c81090fd61232157c06715d6046c099408d806e0234143ca5312a908662688000811b00041a183250e4d00065988b2b0432000401b89c31496011c143898d1442141460e889315760dd45fa853d0dce1cc4033889d10a6125c44c8281127a32ac44f880f0842074c1cc857714a60abc4718113075e0232210c37500ce141460e889f101e10845298113129e24bc1d780f30b0333f41cc444381e6018c0d780988843294c1ac892e8433000410c89c50842011c4dc4219800208642c0873508432ee421042198002108401b86d3064a00dc4c785050886255460e8899113a0a0442982191232074c07080670c22272a10cc037088608644aa4443966e1fdc5878876843300dc221898f0a0a30744498899113a214c3d189370f0e019c3b181570432039c4b447a38a0a125c55d8b1b130e1b9c4be8979117a0844321879b07560eb43088bef17aa) (q (ReplayFast.packedGroup 6 0x11c23b868d09ae019c09d83fb045a182413582bf10e6094c2218149002e353c2d3819d0b9210a414f82ed09f6115c1f884a909561b5c2c6871909da14da09dc13b149628dc41885ef06b6253c16c863d15820d4422e413b8dce2f444528a8b021a2a7c239813a84a30b6468c403587aa011c3958477006a093c0858d3509ae17fc03383b9064216241348119023a174445c81cf161a1a241528099080a107c22b8c08839f019c12785ff04d2179466883a9063a107c16082a4809b093c13482d102161b9c31c8b3d1126227c55d880f0e620e6433281c10bca33440a5841f075100d602683d5003a011c23b81cf00ce011c26b8a3f11ca25bc12881210232047451083d102ee11840b08a4505ba1bcc6a08353006a091c48e835f129d0b762f7866b0b3223945e888a511522cec3d087c5064e0bc458b894f1a820a543ac42c580ce135c51f812102320f440bb8161021a2912128c8e5064205241258872839f042c5dc83d102721364308806717aa119c5938d6504ce00ec15f82a4809b0f540268047039e0b14127810b063a0c8414e811904a217941678099193e271c2ff8bfa858b34dc51f4173901e1ff43ed83990536278c0b9806d0ee20bec19e42318462087c44042a589ae21cc0a2814b023a245a145cc9f1441094636885ab0ada32ba09cc4d9163501361ea801d025e04e402641f9845a1da2026c477009a011a0e7c4c10242275c1288b4713a9069e28883ad08f5054e0e781f8809b173c525817b09ae253c0a981a700ce15b441882d907a20774026835102ee17b46a082758c7a322a128c4c10242275c5d1810b168e03dc07483a683f30b5c1cc41a7898204844eb8b470e5d05ee1ad885d105d04e609783d5003a011c09c815282c3183c580415391ca291426b80670c1e07744e3817b04d504e63738bd1114a2a2c54f8473027104362f7810c827724a43fa89488273253c3fa892e825f0f5469b8046821b18e44ec40f196ea042c18e829d1172026416786be81cf0b6431e8ac10d3e1bcc21d40c19606224c4008abb093a2404398409d8b322cf4449889914fe2bc42ec8c150b65008627f8710803b011c1ba80c1003a0084086898f10262632010c01d06d60f5418e836b00422e4418d8047048e093c12583d1006b21cc26b80671a86052c0a480990186115c41a88808043011c26c831f063a2e6c09081191042125c127888707a200ec5ea401d81820e4c1ba8047003a04344c6862f09b2262c58d86df130e17f40d38988803b03041ea801d06d60c6c0238035063a091c1258873157e220402d84d7029500761b58393008e1364010831f063a04640fe801d0072125a00ec4d90c5e2c6c127801d025e212201acb9114420c7423080cf0dce02740738034813b091c23080cf0dce220407880359786144c497402186d6011c26c813b092e0dcc04e836b063e047408c831d09b20c6c1c9872b004204e426c870b01e200d441c82c5013218bc58d815319ee0b9c1528c0508a2197a0a9c40b0e0e30c209dc36b008e136424b836b063e0474023870b02760da44518d6482770dac18f8119063a13641c9872b01e2008631788211636093c00e8021025f04bc43540c186ea0dac060813b074223d44c783510dfe153a09dc0c105ba0a441b9836b008e04ec0a98161161e342c587831b061200e4079821b110e102420386ff082e0d140b58097051505861b5831b06e60c140b08d0b02320c8c12b824b0a050586182831b06a2086c115853d110d054e47b89110efe0d4437f841700720d1406281ff110504ee060837302760c1c1b5837302a60c2c2b680e91042265a0a9c351061603dc0748821110d04ee47b87691221030616e839306ea011c37383d502760e8445e897d12f20304105822d0c62261c05f80e91606190c44f8b6b0fb601a414b815312320d3c0f2816082a71b9c1bc83770a2601b4037806b18fa1dc42ce827503f22b5c231888481830e54185837512f225f445e86e706f20ddc0238567019e03cc07b80e9123221dc28981f30e22224c44f889915761f0c140818102fa3064036806f00d631f43bd8771109611940a980c115ae152430b888482770f54128813b06122c3c0798445166e13aa09dc3d504a20b7418784c301e604ea128c3d506d6011c27482508a7b046419187a504ae140e439814289d30c1427444eb84562152274c4d7092d09461ea870b05ba0a44128836701e60c2a128c3d505ba0d3c261830b02770dac18d80f701d22154123831f023a04ec1308267117217b412844c387aa11141854497863621ec03081e90295111637385130e222264140836b019e03dc0748c19063e0484410887084a30dac42a892d04a218fc4ec892a884300bc01d8cee86f713a4232815a85bb0dcc16e837b084211144d5835b127111161a889e886f723c4531891085bb0dd41b982dd088a0dec1d0834d126d0dee1b9836b06f624e4112830b01d20c6c07b8997048e0c7c08e813b12390dee1b5834d069e2454373831f0232125c1bd830a892f04844a280cf0c65111647b834d11e10b7616e8421860e2c3c1bdc225043608ac41442dd86e623dc67a88f085130b4c1bd4047808e28b4395804700020ccc483421983aa1e5a0cec2231039011e395819d0002011c06bc00512dd011e02380d70e56000422282890842076410584771496) (ReplayFast.packedGroup 6 0x26341ba80fb150e1cac00084cd01f623940ca848d09f21b9c51b806702961c440e085870b0a224c44f8abb101e1cc41cc866505a204e452283cb0d7a17b42fc88170c56166408841398dce2a3413f894e80a72d9401783d5006e1cac4c083750002136415a862f02722f845088a0d141e17bc0868a1506a20d6c6a08943192a09d201bc02f0e560cb401b8a13067e13340294037865a00bc1a183690e5628544098036868700bc196834306d3134c19f43438e560b7c50780010c5e04e4508810d14190cb6017890316ca243a17fc32b12dd0bee31382070b5d0bd6422878b00a90b761ae841485170dac1b98d410516105a165c011003632ba160c5b315e222643d9411f875a18ec08f42a7921e20c44b741978bfe065a152c10b05950a2e1a886188433042c3ac40358eba00d209fc00b027d07de00a891c832f13145e9417389a22dda09dc0650c5104be25f8508824f01841304103929e05ec4b74073805601ca025c04b024e0262078c61f0b5d039e0e38218813b07dc1214047802214a40cb402f808e00741958329027625bc4c6809d005e1d74307845501ce093c07840e78eba1154307872b01ce0c2c078824b04aa05ca073c75d006a0d7423b860f11ca04b4182815d01ce04bc08142338b720f1a0b9c6bf0d82192c34540e78076039a097c09108aa1d7406180c7063e17540df8cbb0a4e145c38d871f00321b5c31086b681cf1154307805f08420fb425e83d0805f04ec00e832b12de0ca44c6809d14c6253c4fe88e313be04b4023872b08ee291416c80e7147e093c2ff865d07720c74190829d005e0f24510836b02121dfc184830b08c235041c8835d041608b424e86f3054e24bc51b8841107618f466b817281cf0cac4b78a63129e0b64385812f05b228dc31e85ef0d3e1104073412f845a0d0c183835d125e072c060c3730fad00be18e8321053a030c4e389af0ed20d741c88103058200bc130409d803a0ca409d898d065625bc023872b14961b9c0978a45013a2394116815d0616033c1838603065a27744978a9f0a2622641408c19144212f42ab842106fa220204ec13b003a04bc5228a4b0dce0ca44c6832b12de239451b809d0bf2093c18e8321053a0dac08488b904c6271c1128b95129e0304510409d803a04ec51b832b12de28fc04e823304ff08941854233827628fc04e8047025e291422a860f149608cc4a7415d8c1e22e4120824b04c5048e091815d0199090630788b91ab60262119c6e7003a04ec51f8b0311262aec114889915e2190c2cc8329131a0cac4b780470616082c10d89c7045616ec1d683b1075602fc55d8a3f0dce08cc1b587310e6619c429c8241097a0df2120c3ab0dce27f447189df11ca28841e884610a8a17c41f6862d0136095c3ac8d4084670c7447e819984ae0f441f6409d819e011c09d801d025e291422a860f14961b9c194898d065625bc4fe88e311ca0274148822505d21e0467a830704c601946a0835904960dcc497809903962a7c28981991126227c13f8abb0f860e641148181013e1f7a0cfc82111f9027609d894f003a04ec52586e71606224c55d822911322bc4140889f0f861e140678047025e291422a860f06522634195896f13fa238c4ef88e504661cc43998671033e02742e98241125e2774123821b053a22e413142418dce2c0c4498abb0452227c3e1880f0396144c0a9818102fa01bc0d182fe813b190c2cc86e7131a27f447189df025a16d42d9820d04260eb417788230f9a1de41208465013a1ec425e892f05e62772119c0cf06522634195896f13fa0dac1bc8395063e208408480c313ba04dc440892f003e144c1cd8788828b08941838cf506b23504577892e825f0074096813b14960ca44c6832b12de011c2b38145045a1824185812f147e093c1dc8c74825f0cac4b7822d0616033c18386e713fa238c097870f1126227c44c8abb0f860a046518bd1192e08a46a08379072a33d41a7894f125e144c0be81811832139c03583ae825f1b9c315863f033a253c4ee8233025d051609d801d0d1a292c194898d008e1cac51b86d9021a28fc12785ff07720c8432e8a2102120f2424e8d39107504be6a0812f125d04ee199801c825f2a7c1b982f48227354c2db85270e4102b6277816c806b1ca429385170b6e354c68a401d803a00d405683d5025e001c472804702260b741fd4113931a238c4ef88e5008e11dc51b813b14961f8c418892f06a20d6c6a0894f0de60bdc26b85ff00ce0b7413382690416271c233830502260b441e48145028e052c14582a705ca04241528461148a2014403863d10022a6c3ea829b0942166c037806b0be10b7603384d7049a0924439872f02950516439814b028a018408b80988277239402386e709ae17fc033813b125e2a7c44f880f054a052c074872f138e092413342a5838221cc1cc824d197104ee0f280f30295047e6a58480815b00d400e83d5025e28fc00388e5008e04ec52280ad045a135c033811f053f0f440b040ad8276291447280470e5611dc0568a4b00ce135c307845502c21d742cf83d1023e08ac4e783c7080a347a08fc60f00ce135c08f8266815b019c02384d7027623943738a37148a166430781610f02167c1e8894f07562c0c321889311322aec57887310b76199410580ad023f09ac15f88b910e6047c0a4413b91ca))) (q (ReplayFast.packedGroup 6 0x146c02f8115145a00740e5809f005e0d0c08a88e50e560a7c4d483510c1e350437980c1144214fc01b8adf05a213e40b0821b138e11b402e40c191ca06dc08080ef060a22040ae82470539027e08a83430972288429f868d003a072c01789fd13be0a7c4d48351006e183c6a082d105ae1bcc63c816115be22ac45489c7060a13e428584fd10a611b42ba849108920f8c4138a5d05de28fc2cd863504ee19c43ce405f822a0d0c14f8053822a28b4522872b00a600bc026801d03960c441a1847706a200dc6a080c10671014e08a834309722884017804d003a072c14f8037805e04544d48351073217146a04035803a045401783430a46132401b8a4500a61d7422a803515f2162c0d982ff022a2394182815c806f045400e82ff068613240178523003a072c08a88e5006e013414f83510732350440286f301822aec3988a3f0cca0d5c12783b90bc9013616c851a806f0454145802f803a035c1a1802f022a23940ad8343005e0454525801d006e28b40ec86e70972288429f804d15be1434497822d01fe0c2a026c343005e0eec08a836b06e63504026892f01fe03e41a783d708da22dc248404d822a00dc5168343097228846b78a4a805f007408a8a3701ae045400e8287005e013408a894f0686007401b8a2d03b2292c37389fd11c61cac14f805f06b23504112892f17da0c2c2868893113e033c08080ef1576203c3e1818111020e640e1809f138208a451f402f805e0454525801d006e28b40ec83430dce1cac5818893113e2aec407829f009a30ac546839914422914168860f02c2271c18281b8809b04545258037145a0d0c472836b06e62eac6a08a3f009a04344978a451ade28840cf8c4306a608ac120402f8686045401b8a2d149612e45108d6f125e04444a78359005d044608a8037145a292c1a184b9144235bc4978b0311262aec0268c791a8100de08a811112de045401b8343099223940ad417f89921b542d281a514ad056e1dd8609045a172467686d10b4e26fa01bc115003a0bfc08a8037146d017e1a68aa904620c1a01bc343022a292c00e872b0652263401b894f19ea0894185810101de22044e08a3f021a291430782e902c100de08a88e50686132401b829f05220d9c08a8a4b003a0d0c14f8b0311322bc444f87c3101e224c55d864300be0ca44c684c90dce0cc4026892f0396054c5468399148a0b44169860f02c2082c4e38305017e11b4246848f09f206941d586130b76056c66f8599147d056e4fe88e313be28845fa85450a8e1dec3cb8b1302b605fc037882282c30c2c131810101de02a6123888080bf045400e8329131a0d0c14f8a4b099223941b5837317560ab46a08a3f07a20d342cc810d129e29143218b0308aa183c0b0889907d2017c57883ab076a16ec105830b02ba03bc2a988810b6e091c0544369833a0f5c2b18880868704541a1435f90be122c1da88e080e71e4403943578daa16ac02e411586660072021c043022a09c43d3833b05f21db2017c02f053e284a1a1c02f1425035e096832b01ad0cb608080ef110108a65e882290fbd0b16323863710450ad627f846317850ab600e832b005e067c4b782ad14250a7e55489ae850f0ca44c641118656007207cc34f0f3d017642f8c68809b0d3c5d3403781fe0654568401d822203e4522804d0416243c3958001003a133447280370776180402e8af70b9100de088803712de03e4522804d0416243c51b8211129e0866033860f0dc1069628a893482cb03ac1ab40f9809a082c088890f006e1cac000801d099a239407c808d146e059400340f9809a082c088890f006e1cac000801d099a23945258067011a28dc0868a3f14a617fc2c4898c811b0eec3048b61011a33b2026c0370222001c088890f003a1cac000804d0a46133455088e501f2019c44081a5039e29140b28a370c12247a0e7c60f11722d720b2c111121e019c00e803712de1cac0008523099a2a8407c8881048e06940fb894f11ca05941af89e1147e073c5ff8976834b07846a141658222243c00e803712de1cac0008523099a2a8407c8881048e23944ed81a5129e0d7c51f849306a60a7410c846b10e6115c2b240f981f2235209cc75d1985013601b8111000e0444487806714961b9c01b896f0e56000400e84cd11ca013414f83bb0c120fcc22b81391a820bc41968b3d0e2218ac27c856f14ad04e6143838313e10136088890f00ce00dc4b78a4b0e56000400e84cd146e0ad409c804d1a820bc41968b3d16061b644a7816105d229744f083d0809b0ad4088890f00ce1cac000801d099a23941c1838110e602640b28149119204841628a450bfe013209cc111149604e451b432d8222243c0338a4b0dce00dc4b7872b0002007426688e51126227c55d87ed0e620c0c33280cf028e048408c81cf058904e6088890f0e5604e400042b58222243c395800106d604e609c8bab148a043451f4287899a0a1a14fc111121e0dd44c683731a820dac3958001003a1334472828790420c74125887302ca26844404275807a0e8a09cc4d700ce2e445d5829e80bb180402e83bf0b3d0076088801d14250446088872b16ce000202bc0f900ad0446594802f099e240a029c1070a461d746a9897b14d900de017872b07aa014c50988e501f6000426680371496148c143403787aa00bc0298a13006e) (q (ReplayFast.packedGroup 6 0x11e4ef88e313fa16dc2078ad680830dac00e8041008e1b9405089ad06da2644526801d01120c72053c3c30a522a12050c04706d60694372812d17560c7405080a7000a0f4423b84dd144228b448d80cf0616096412b822d08cd029e18f80e50e021c0c372812d00960494053868d000a1c2c3b38a2d0c46076428287f0814f0c6c096833300f3310c2db8a45033e271c45c845300f2016418580bd01fa07aa050c36b034a011c18f831d104200740208d410dca02840808bbb13fa029a080c68d01ca2eac09680e7147e288423080f919f604d418540f9841608b406e8a3681cf1d5436d862304b21564639830a814f0dac0d28047063e039441080411a820dbc38087030e162eec0258125033e238c2db809b138e26bc00f840f0616033c07e813506ce072c3e9851305220cdc44f407d8ace0c6c5dd86a500f902865b38567063a0394410831b1a821c04381870b0b6e2914352844f00fa28842308cfb026a24bc18585290786096412a85910e76109203eca450e061c042db882101ca0a3c18f85551886012c092807d033e1d2445c89c7135e05c403c805306ce1a8c150407d863e039438087031776310c02585b700ca291449788b908b6079c03e80bc81171d5c3a387450ab2230a023c04106d635041b68047003a2644526831d1a821bb4044c0891462076428287111132227414088530aee10fc0458a2508c2246c23d80cf07560c2c5d582590331022e3858410811300745b38a4c808f01046a0836d06e20dbc1b58333008d021e31085ae80f70c7418f87470e8a1b6c16681bd0bba157c305840b0d0d017618f874709461b72023cd410dda007447189fd131a011c49781cb01b21f4c289889f113222743e1828110a606040be8c1900d2055402e8a2d013e15dc2a580a1127d017651088e50ace04e402e815b0d1a08945d580e512621a1c173861d0c4a0a82023c98d1a821bb4385812d008e28b40ec850509c61c4429c88990e8e1d2c14087670d561aa4356867b0cfe015623b8053144213741e88461181a11ea029c8e5033e24c41158300808f26346a0812d00aa011c1ac817100a60894076830e808f0d6402340558dda00744a7805d144201ec346863f05b21c3c449889b10021f1c18e831f049604245d58b250a721d2c33286870d361884632805480f7159c47286a5148a1d1c3a28c610cfe19e42ac83c30b6e0264227807d00bf22e460f405d929e159c24a84e502b604e43ab86650c7e0b64387889b0f8e1a6c18f812500ab17b45d580e5147e1a1c2f7861d06d228da014c6ed0e1e2264140889f0fb60754073879100ba0a6402a802880bb1bb413b8273172e0172029c9c705e604d4187404798a2271c18780fd033d01061b58041086627f402389f303b2014c49080d9013d014e4fe804713e60074502870511960fe41fb83f501160224043834f19f20d1402988b50506029c657405383b232b44278a8b0a0a232c219809f0e2a033c321830d13ee07fc11b8cae808f00745028705086610c423b805f0eaa27bc023892101b2144c68940478e0a1d141a7805311960d3c0b18cf9068e0d140af82c90c4a02641e1828300f6334c0238802818b13d456e40a781fa3292042c665103501c6287812e80ab143c20d847a80a71c140b18cf90e8a0d1423a8bfd040e1b5a014c299052e00a40384041872a0cc41b5801d025a03e41488329034a031406c851300a62bd404f87ad109e06a42bb831f021204dc02080a706fe0ae41598055000a277a02ac51301b22bd442785770f5a04dc053809f010a118460c853b0fc220dc16287c30f1a06040368054810b036400e80850c8e18dc08080210ee9040644f88990f860a044e48bcf191e13841bd87b90589021628980d90e2a1f8444c889b0d8a0e7c364846305021e742a58cb107f9014e096801d06d603e41488329034a031428980d907260cc402986e50e0a1c1c384810d153e23ac26a863f113e103c3e1817d03020684042806b06fd014e28980d906d6014c2308c190f621f8441688370dd21bac32388010f8605f40d0831f0212058459240538a2603640b8829106620dac02981010c7e1c5444f87c302fa06040d0806b00de0dfc042c1a10a261c5444d87c70fc20dec04288190f6d04060888003063a040408a834b036a03240b584f50e8e258435241158c4a33da080c11502b5031618d8101036e0d1c1a28309063a03141018cf7081200e418341b7869e001449741a586520ccc4c64085810a0ae4223869c82031c143838709020223b44c8893309aa03b441080fd080105fe3a38539164905861e6849d10860e74177415b945a30fc51041398d4a1394510412f8c8e1c5208ac9610e8904465128a31149204bc526410d8e0a28c45248bcb149904063828479126503e60968cf50181035e28980d9153e1b943ff814d02fa1efc1408bcc818300144a7409f95ea213c5ec405f8eaa139202ec2b508322b5a029c8e311d6235c35888d30e0a1392010c6eb004100de1228208806b1bf428b8138805f183c0338780803b0454017898d06520072017c01d01ae04541a1829f022a00bc1a18035006e0eec1ae892f00a6194430085cd14aa0c142d2844b0d3100de1dd8523099205fc52b846b16fe0eca01ac115003a0bfc08a802f068600d4497835d053d00d608a8a37003a00d406b8115005e) (ReplayFast.packedGroup 6 0xc7c3a38745037a19e404c80790abd011e51f8029006a28b428381a501ca239406c81cb008204b40af80a1013e201c433884f0a720e642bb8047148a188c34b86930d2a0e1443e87e11a821b2465e807c808f00a401a8a2d0a0e04b40af81cb01b202844278577087e0104403839905a205c40f581a501ca239430786c10c561f8438a8461113e28843e18931030201a460f4035834a0cac4b788e50052072c020801d025a00d45228073049e2eac61c838510fa04246a0809b00fa057c0128a63009a030404388d904ca18ac1dc8a2118ea0c2c105822d0cc2100c22885ff014e16443a0846101b21d0c2f485390792126441d8a75183214044208aab0fb60a6c14b817904ee09c40d58046810f1a042d486fb0a621d0c25385e480fb29140d2832b12de072c0b8804108ee04b43768cfb151a11840608a21044a10f45ca8ca080e700d42b381a5065625bc07288e5065200a400e8477025a01cc0af802500fa21f40438c770e8615542a883d105e62dfc07886d708ea115c032800d018e032c119830b064209641f64087834a239409683290656159c014896f006a01cc0af801d004a01f443e809b070a350453180c1148a013451f89df13fa238c06c872109f2149c28b85b70c26021c06c81cb008220dc41987c300f606040e1815102aa01b40378ad714e219b406640878a2e149c2db84f9183211f4510845f0aaa1b5c31085ea80fb25bc4108087063d01ce52289fd11ca238c06c81cb0082144c03e838510fa350404d86ed0fa62bbc546889f101e1f0c1cc818103860b5420d807280fb039418f8623021214e42aa8a2117ce306201ac1a511ca00d433d8bab0bf223e201ac8e5034a007403e8025011600d422d82eb1aa619d4089407d8d1a277c4fe88e511c60cac4b781a5005203640e58041003a04b40af851301a218ac03e838510fa350404d86ed0e262efc449889f11321b3423184650ff61f0c140833b0302070c13c848280fb0c7c084807d08c230645df882d0dca20040bf407d8ace01f451040d180522394195896f034a05c4068838d10fa22e408640d191ca0c7406882eb04aa0ba404583070e0a0d9a086c60f12b9034607288e518c2186c33c85b7089e2dba03ec1390e0a01f2066c271047a0aea053c895016209a2045c87d011500d605383d111ca11dc28b80350aa231841328cbb0e860e3443e86a30d4e02c41f6823300620572053c55519aa044c28b816a805304b400280a7034a0cac020812d12de24bc47188e513fa277c097841502be0d3c1ac8d4101821bb40148767145a1a340ec850509c61c4444f8899113a203c1408853073203442bb82d705a610fc08880cf0616271c0668a2108c2297a014c12d06560694097815f12de24bc20a834f1a821bb400e83590182277c4fe88e3014e01042b386a5021a2a3431f81c70e1e227c3ed802911ca03941e184150aaa24c425e813506fa062c4e64135897a3122053c32b025a029c0af8005025f25bc16e892e814f04b400280a7034a010423b812d05fe24bc47188e513fa277c516841503b214141a783591a82030437684e3151a1c44522889f11322274407828110a60e64068857705a20b5c169843f0222033c185820b138e08b451b86430f3603341d584dd0c1e308c1e883e8819b0394498809108e204940668183030a017a088c6ed0e22226414088930ff60ad45e18cb10d9a0cf40d18158814f04b400281a506560104096896f125e238c4fe89df082a0d3c1ac80e51a82030437680a7148a2a3431f82d9038e1c3c44f87db022200a61798a21026a11841858029041609c414b411191ca0f0c2aa8931022219944b587430e0216dc29484510b210446387889b0f8e1a7421f84bd0b25029e49788e501ca0f0c05382f3025e04d42948519031a0c2c2db81630cf2116c175811114d1029e4728555014e24c2097c8e5197615442ac80991172116c097860f00be19e44ae842d0b6d06660d8838e82d71d5c627416391ca16dc43e8701011505861c2831c8223097c05e40a78eae23941e18a85014e14642db8701022104be3078a6882231d0c33c81010a5232fa086c94f05b21a92073c07100420a22050ca4b15ea28b2039c0730f2d0106096800500820074526407b839603640be405d8ea2157a020c32b07b60074096804102be00940d2839506520dac18f8161025e0d441ad8d4101820dbc1b8802700ba043403d4027863e042418e801d004a04b449789fd13be238c06c8bab01ca091c043850701ce02843a78a450222215c42787850f8629d409b81810906009c03587888223141c55e8a590aee14e4302874b0c261a1a050c0a10e8e213429c8d8681cf0c7412380e501b2238c4fe831f02120c6c51088fd1262007c04d877b1096039c42b87850f1204da073c0d9003a2af42a5878909ce044409b408781ce28b43a887470e8a15640948c7301960c2c36b822d010d04be1848307025e030c4e3416186ba04bc20a415f800a292a097c74d025d056e27886d6825f1d143928c4108561c8c30e8100822b1894164868682230d240444101881a0402073c76f130a0174516407b8e9a0c7c03d831d059a039a086c74f0e8a1d1c03d86dd0db615e435187208203006416540a18e8e14e42b98abd09f2321c4974079863e049403c405d8e9a0172044c50702f90106195804107b5)))) (q (q (ReplayFast.packedGroup 6 0x9020aec00b02b90656005819483d7002c4ff40838016020a0ecc00b137d06b600581ac83ab002c45c41c780160e8a0e1c00b075106f600584068373002c5aa41b7801610220dac00b074d06ae00584008353002c44a41a3801621f20d0c00b0f69067e0058af68133002c04c412d825a065e0028880831f183c22c8a78822b173c17d40e78b9e0452050c0a101cd063616f80e681e3173c078418b9756039a0c3c6fb01cd061655980e6830714c4073417f91d2039a0bcc19701cd05ae61c80e682c71794073415f90ca039a0adc5d101cd056668d80e6829f093407341478bc2039a0a2c24901cd04e61e780e6826f19f407341358d0a039a097c68101cd04ae2d580e68253093c07341278bfe039a091c5fb01cd046e2f980e6822f17dc07341138b9e222a088c5cf04a504362f480e6811f179c073404f8cf6039a024c5df01cd00d62e78a7c802b168c07340138b9e0f42005c00b00260434472808f009e0124308831509b60012009c8e5002a002c009811110ea007401a883e8223231c00a80130016223c472801d004a20fc4d288b0821b0434476801d118d04364d388e4821717b41d585b30bfe166407340f9890e12240a540e7818228fa021c2470085036e23484bb091903663a7826481af053c19e40d1848e049c49140cd823211fc49140c7867a2a9438740c18c22085a058c64f0b95028603385ff04cd01c603384bb02422b145a3818f028d008642380710042207a04fc471023612c204ac50d1331023638080db0e89022e1de83b511bd021e0468609058e2df410e83a4800f001c4e1407d8daa16b41af407b8c8a0a6c20d85bc80e7116435f406b851a0822031c31d16ea21f2000c6e316ae1d6c000405f801a005c08b823901d2050a02cc24703ed015600e893a80a304ac0a3404181fe01040858051032a1242028c10b01fe0c2c02080510446170413a846d00bd01465b280ff06160c241ae810b00820ed4028827501ca01cc0ca8123091a1df404c84b909a20f8c26483dd00c6093c12a8055017a0614579806b06320064473805880c70c8413483e70ca501461da810b01fe0c2c00b805103fa021c1c6887d064211a424280630251017e24888db07821b5a020c04101fe042c0ca4041974e061c296851d0a4a03fc020808b002e048c00c8af30e0201ec092830b0dae0154310874b00be121c594807c8117022c38086d70b5a15ac08583a881172d942db4041974e0d64296851d08ee236c02085b680fb03fc2478ba7030e14b428e85250a5e021c01e810b00fa0e8c00c8af301ca1c0409280990dae0f4402a813b0ece18843a14087936a2d4a02fc38d002621f407f846d092214b428e80190e021b5c31085250a5e123c00980730972133c2af87430ece11645d3818d00bd01f604a8123074501ee3808d2680e703fc18480e502160c2c1ae81830312043c1e181950456086c24684910de22bcc0918005024a07bc05b80b107c20ed41348319049e015402c806b11ce0062035c70309ed01663b3862280ab157c279840b1029014e2e086d680a307f418e404d83d20002025c55b1119010e10e82628083269c303822d01ca0c2c08282470b8d00d63aa8bb680570b6412883970d3500a61258b5e804f0164113803e804b00740968025000a2932012c12d000a00d401480d90396010400e8477025a238c47289fd13be0694188832b12de012c516850700a21d3c5318a45018201341cc8805100e202440687fb07fe29d43d7885300f606042418bcd157a15dc0a681a309ce01ac01583ab0a7210fc012838510fa35040328151004e125426e83f308720faa013c0430a960bd409b4025839601041cc880b003a00944b7831102e2105c18e874b1a8208ec332802704e20aea028ca2d0a0e06944fe88e301b2072c020812d02be1d9c050809f0d1a201c3d6884f0a720e642bb843f0156014c6a0838510362eac354805080a703643e986ed19f6224c44f86cd0ff61f0c19d818103860aa414987de80a30b4451680d90396027c283832b12de03944ef89fd11c604b418f805500a604241408a21026e22642a0805101ce1e04060404b825a00a401a875102be1d5c0d288e50096093c5d5838510fa01f46a0404b825a00a401a875102be00742b386a50eae0694195896f01ca23940e58041147e012c1c2873910fa350403e86ed19f60c6407c8a8d08be11840608a2105ce01941ec826a8097144c195896f13be27f447180d903960104096831f00e61b3436286c908c6118454f8a8d1442224c44f80c10096067c3fd8a7f101e1f0c67a8145014a026c00f839900f606046a085ed0556053c20d833b15ae09f43c940738a2603640e5812d08fa33ec3f082811a8218fc44c80d70181011e0fa833a806b0694195896f01ca239401480d90396010423b812d006a28b42838047049e2eac61c829d070a21f46a08073148a01f40af8a63009a0e644038a7500ca17fc2418105016a0eac4e383f3024a1372039c67b0bf222e405a86be808f00a401a8a2d0a0e0694195896f0396010400e8477025a011c0128a63018201cc52281f105b214e468e857280e7239423b812d00e619443258d53010e21f404584dd07a204ea045c8e5071a331c53e815c810f20843a380f102b501ce472812d0e4201cc1c6887d117201e622c8b6e80e71a3407288e51882) (q (ReplayFast.packedGroup 6 0x5644eb814103ba11c45c3812900e2175405c81e30136033c11d8083036206a40e080cd009a0074594896f1426293449780030e7e1ce43a085071a82014c51b811f0bda17bc4ab411f8b320bc447189df0792176443788670fda1f0c53a8b3b0606082c108820f042a05743c9811f148901fe0108b870252056409085d503c6026c4eb8141019e08ec04181b103520704066804d003e03dc01c826b0bda096c61b83d9079218440ae832f003a12d44b789df11c629344978a4500fe28da12dc08302b200844eb81210baa078c06781b1019a013429c825b174611bc17f84b308be12d4137892e84b7020c0ac81a90042275c0a0803904d617b407b801f170e04a403881210baa078c04d80cf047606c40e080cd009a0f24308815d065e007451b896f13be238c5098a4d125e291403fc5990006141c2ec8d4110de219c17881d700fd05660108121182103360108121058e03142ea839e818b01840f4814881072e44010407f8fda1f0c53a8b3b0606047c041404d804204845a3804d10ea016c5c7807f00722e440d48d6513850136010812108e2314403384c5009a12bc39c87871385020e107879280a71824135805307e501fe26289d680430af417483830042091c1118161053a267c03f8a210756286c0418a1f0582288c68483e119b501fe0108247057a058414e88210256058c6418159144100861c182bd00421e0c0e3803b044607c4133826107c2052c0d4831c80430af44918091070603140e381f105d2286c0948599047601fc1d589d1077a05745048a1f0bde18f42d9885915e229fc44c83a900421f7466240c5825201fc148838305d20af408c8229019a248c30a8061040e100c0b680c504b628240ae8a1f166a0e8212dc0eb15e5031612c8b33144101fe1c182e9057a251406282290f06033449180e500c20b9c1038405085201fc0ab82a304b208941b28cdb1441081e0068d47078d055e202842900fe081a062c94507060af411181f1038e0314130843d047a068c6a440c5928a0af4111838300760a340628925021e04fc0a580e787c20292062c2e91436251415e822302ae287c09485ef0b3208ec1c183ab02e20ebc0628355144618e42d9885915e229fc44c8d750e2a1994510850d04a6096a062c705070a0d141a380c501cd0ebe094838307560ba450d899f05820ea61d48a22858317bc2cc86390dda0b021d4c0011441055e0ab8a20874703dc03b802687070e8c21c8382819b033415e43a784ea094c36e43a3857a248c1d18129016a2fbc51043a380260e0e5ea8a208647170c1ab42e9963a2882066c6c701990b8e19780bb03250af64dc801d14490a36171888881cf039c3a5881b0e022e32021c247043a314c02182bd03aa0ba408e83230706300c14643a192ca267c4928a1b128a03840ebc2f103ad0e7e03382bb02910e760b28a1287372bec6a08a2117b6292a1cbc1e903c202621cac29106c106863a18747034606841678198872707a415681fe85bb0ab416e439185ae0b4c190438d84fa09e455042c38576303a0c2c0fb02ff019c268814a82bf09dc138834282b704a40bf81850236057c14e846d0586075411e815b02090e06321871486ff10fc34788c0809b2e3c090804d0ba90df60a78b5086f708341a4437989a20cfa1bbc2790e410dd60ea86bc83cf079c04c437385aa0a2444b415582a205541a4436f8666284a1afc5970dad0d6e15583f0856b0ad40ff43578d821cdc35d40db81b62a8402841cd8ee20c82010c1cd00410d260e68a708687073456b4339839a321219bc1cd0ef50c860e687768493073453d418582520612122c2ad07d507360e689fc848308b459a41cd848228040e6832113d609045008249048a23fa12bc2570db90cc617780b905bd0906120861113f909064fe8cdb04810c865b289fc849b04ac0a2824c863709e439240c78dda031a0e6c1cd024507f626281fc83db159c0f643158ace14d2187c5670a650c362b387668603159c21b42ff8ace158217dc5670abd07fe2c981fe85eb16340ff42f38b2207fa177c58f03fd0b7e2c581fe85bb16540ff41e983d207fa0efc1df03fd07860f081fe85ab145c0ff42cd8b0e07fa165c51503fd0b2625b81fe858f13040ff42c5897a07fa15dc4d703fd0ae62c181fe856b116c0ff42b38afe07fa156c45703fd0aae22a81fe855315f40ff42a18af607fa14cc55903fd0a4e2a881fe851f15540ff428b8a4207fa144c52703fd0a1e29281fe83cb07940ff41e783ce07fa142c57903fd09f626681fe84f3148c0ff427589b207fa131c75d03fd097e3a881fe84af132c0ff42538eaa07fa127c4c903fd093609c808e849300944d942458dbe10cc218842f09a6131c26c89eb13de07fc28284611079073621a8431085e17b4306860713f227dc31c859903990906502801d1365000630884db000102ae2bb8573015617d20cfc3bb09a2067a11ec2e705c602620ffc1ff145908a608c80028447018449142178c1e34fa103cb8d0541080e213842307e5070e2d381c283ff0ccc595890683fb04e404f41f7809e1d0a0afc12902fe11b40af408789a2021a050c129014104fe09f811d013107d60a78098811703ec06d4037850a00da005c00b0115043e005810e80c7002c03141f1801609d2043c00b010d029e00580a6839f002c0e741ef8016) (ReplayFast.packedGroup 6 0x9aa018ca45138600745268021092a000c1a9816100d2248c08e8083025100a622c8030803f009c4a789c3003a2934010849505b200fc00f822902c201a44e3822f0252096404f8a37002617bc193863d15e221fc58c8030803f009c4a789c31a8200fc00e8a4d0042248c0488061003e005c08c8783063e257c094836b125e00a451b822d013e0d8401c81e9018a09f40a18a13019e02040428a4a807324bc00b82d9003a29340e98399100e29d45458811012a284c1ce8a4b08da2bcc37c80ad1a0500a600b811912be24bc3c1823b017e00344a7820b05b2238c4ef85b10c7a17bc11c872f028607040f48399100a201c4068a7f03f61f5459d88531aea0a6c03d8a590cce01b41a4401f93860074526892300c2009c4a78d41007e082c01089c7045e027c51b804d110207c400f80390052052c02b82c303160dac094863d05e2270c00e8a4d1246018404d82d90042238c4ef812715f602d41f681211082203c3f687db07320c0c14b81c901aa09c413981cc8053270c00e8a4d124601840108495005204a40c58127014d00a60f1892f0026075c0708029142501364a7822f146e18f44e1809f003a293449180611a82082c16c802110420dac0268d7d03ae218c067880f0b02015e16c8afb08c20162026c9c3003a2934410836b048e253c1178a370c7a350404f82f112460184048820b05b2049c13480a7015e013452583630dda22440638b6b019e05d40b7892e809b08044e1801d149a091c0108495124608bc04f81630cca208439b873d025e1d04093808f0792018413480af014e02d45a3810906d6253c51b863d1a820bc404d820b05b2277c02b81710a3e0bcc0358303019e05fc0c88a13029a2e2c071812109be210441d87fd0fb62cec0268339075a16ea035c7e50fd229ac40087c710121a7424f839880af3504178820b125e0d8446e8a131826038416183031546204201fc027007e02844a789c300d2350402b801d149a248c03082d9004201d451b8077110201ac08c809f063e257c1b5892f06c203840408a4b010a074c5d78810810b1be412f87250e460b545bf408188c22ef203bc075146e270c00e8a4d048e033203ac021092a004c4a789c300d2350402b8461003a2934491806105b218f42cc85ef00b225bc0358b4701a202ec18580cf027a0fac1d58bd680d72cd444040699386007452682290152058202cc63d04220c9c43187db0536218454888590b32026c4ef82f103ae2a6c07180e10dee0ce41d6841d08f5015e4e1801d149a248c03080e5129e008424a8a1300ae099c130878302c210e405b88811a82016457d817f02ee0cfc06781d7013d0166095818300d5015e50989c3003a29344918061048e351c440403f804e016c4e1801d149a008424a80a1002600fc15d892303d2091401dc03b029500fe4e1801d149a248c4e18021092a0284009805b001e253c16c82e3146e18f42cc85ef0052284c02c8069007e03dc13d809f125e0c9c5a78810807f026c02d89c3004200fc03a80af125e09840e9805680d311841d5803b0b66050c42c886115e204244008a9110fe126c23d85690d41016604d89c300b600840e081e3016e24bc1308057847601a42b6896e805313441de899500ad009e04080270052220402d8227051a0e5c10c8a4500b213440b283bd035e00fc03b809880b3284c02c80210102220411380a1004e016c146810f125e07044e1801d149a248c04d8295047601a44b78a63095a0e8c525834d07560b046a040698bde11842cc801d149a238c4ef881101c201a4416826f1a8229fc29c80851ae9016601084950102220411380a10026016c51b81770c120b8c0c98677057608d41804029804e04644e1801d149a00a4087892f124607a403082291a8200845838a1300b2082c112809f102203843b940599386007452682291246009c05c8059023200a4087892f03d201845838a130a0e00842308d41092a1e0c09482e7013608ec30a80bf03820a4447189df04d607bc2f68609148a28dc2cc80690206292c1cd86ed01be037444282f9001101a623082f110220384416828104de29fc54d88510a8214ec2eb86f5055e19b41a14059804212543c1812900260b9c03083eb07e207ac103825902ad009e04089c3003a29340108027023208a44918d4100c20b9c4af8143029224bc06780e9073a027c02c881103a6141c41b87ed0f861ef40c0820b00d209ac1f28c048103270c00e8a4d04460502013c88100b6089c14680a5125e09ec040813f0296039c01340a59386007452689230042016c4e182e700ee029460280bd087e0f7c0e983a3004e027c1ce8b231021050600b8247052a248a091c29305aa0bca090c3c9133a127202cc12103d2078404c828d044e092c02c801d02460f140d18783107d0486090801d073e048e08c811d01320164146822711020e9c41f41218576031408c809100b20b9c0908129087a09a40db81ab037a048c2db4121818a046404880590242220405ec2e701790486010849500260ab430883f0817b01dc15680bc823f019c15d835a819b182410e8bfb1245027e595896e8107004c01ec18f007a07ba03fc539157901c63b880df0491014e0c781ef08b20754191404d8d961b0c19e4021804213140108121168e01fc0268ba3013e06d2026c02100fe04845a383a50cd2))) (q (q (ReplayFast.packedGroup 6 0xccc4e1406b824e2fc202cc06b010d01361b880d6808f0304471403d8526031201dc0c113bd00ce12f80c4805b00b4509402f869e02fa016c36f015d009e1d380c480470a3c062401f818228da00eca21004e04e4093872f00ce2ba40bc81af007602f40fa803280130294525803d00fa021405f8d41010200b450987d3005e0294525803d010a350400f898d05ee270c1b68899050201f405f801d148a020417e89df11c6002451b8023005a284c28988a0805b03ec1854023804603ec50982fd13be238c0178a45014a292c00e803d00fa02fc4e180851a82007c4c6836d05ee002451b86ed01aa0314067872f0b4e01346638633144100263768639058203743d980c7005a224c0a887fb008e002201ecb0f01520c1a00ec081003a1cbc185401d803e263402c80830256292c05380bf00de350417b86ed061603ec4e18a13003a2a7c44987fb067609b401e406f810602c200ec01d018a0dac1b68d41010a1c1405040659a821bb426d8afb08c2019400f898c80cb0bdc367405b80ca112202ac29b052e01bc0af404181821d7a01ec1450411005e00b80c50073030406a40178072005c14480d88073195400bc01701be1be4131810105260b5417783310341005e06f8017052600e432a82bb015900e600b828501b1005e37c8263002e0ae43a186a701b1005e37c82630e8e1be413181f701be1c2c060868d016e024c02a80b505e607a40d48039007a26dc04880750082005a01ec4770df2098c0fb805b058a024c009803c80ab015401282bb07a9015605b80df04c6015413e81e906e60bca02ac0df04c6030404680551425023605b80930df2098c0fb80df0182195404680ad024600e400b8a1300830c6c1a0888c802f1be45398a13063601042358017072902de06f80c100a61be413181a105e502d616a828913c9016e06f86f904c6016c05b80b481bf098c33c86f90e86192c33c80d90c96098c14c82a106e9035600e89c281a303fc05f40cd83ca02fa030c06100da13ea065c0f5017d021e1dd808701d611b468040c581822932061c287017d01ce3078072817f030449740418592010205ec12700ce009c0fe81b881771bd445940698a7632d2026c04d00d102e618580f3011d015639582b700aa02b2048c6f9011a0dda025c04b04d100f60488079031e00f44e740ad803602b205bc6590512099205ac2d513c902ce23280d308f902c60428306815f2cac48140ad803200440cb405f8522017a011c27f004500be0178022815308c401140a78266008a052c17b004502861418022813f0a44331409b85220bb2047c29106cd023632b8022810b0d340114083843e008a040c225004501f61ac802280f729141998b2b121901de0e3848e80eb271437c88cf06ed01b60a480c3029501ae36a8173033d01a6058802280cb0cdc4154063845a0eda02ec23702362e2202dc2631985016642e802280870aac0214057818225ba02ac52b01b1014e16a82890b6d0136110802280972d740884043872e07fa020c2791a520a3c12f8aa707a60b7a01dc3f1164e0fbc05c803a8073077c0f3403585b62d62018c003131900a603384a4802f1b5c13c825f06ee005c0ec80f10b7e124200bc017040a0e2a013c1270499008e01388f1129e18444a7802919b6008a014c93b12a200d40188599129e00a400e89530f0e1d4c566894d128618e42f785050e2a226444d8af10f8e259c6be403592922c744a74031831a253a014c94f04ea1b8c1298022804f0ccc4a7402380aa254a005c18102fa01b403781548007008c00f890f13860cac4b78025142600745268247065a15ac185812d066a089400f890f13860094509832b12de0a7c00e8a4d0082002c11689c7060a11b401383670006234406481151199009e23680410df21dfc36b8035081618840b68b1106320494046805d0e95008e00f890f13860cac4b7801d149a03940128a13053e0104011800b02c20a7404c806504c209a4112822d138e0c141b38b9508da1be436b8035081618843be82790e3a0bec3a140238016007c48782d113860074012832b149a284c4b7802300820a7c03180e5053a0c740b0892f148a08f404c836b06ce072c4a780b30176009c51b863d0bde00a4185820b04ba271c5ca801307da0eac54785bc80531be40b0829d008203bc63a81d902d212e4234804b0dae16b4225807c804f182411681048047091c12a832d0615002e00f890f0252009c34689c3003a00941958a4d142625bc020816b03160a7c14e80e502c200a411e83670df2056c4e1801d024e04144e383050196061c22588f3004604341da800b1906198415b402993860074526818b034604a40938bf8804f291409489c3003a018c526401f803e29140138129022e010a013c0271386007c522801d149a008424a80130072019c3078043049600c4600860f03aa07bc04c8029167100c600f8a450c1e010c123824b004e00c40108495002600e44e1801d149a30040ae804d03aa02644e3822b08b2063c08c89cf06ae0c7a026c9c3003a29346008165008215ac14f8195061622041b3811915e61be40b686d7081600d2021c9c3003a293454a8922807f183c08f4039807e092c30189c3003a293449180390122014a01fc60300861e0c117888100b60a9201cc603138600745268923063e01841758119045e) (ReplayFast.packedGroup 6 0x2cac01889df11c620c41a88d4105ee0db41cc8805100e203440087d514ea214c008801d08c201045d2806903a20abc05980bb07620dec02a401185b2074c1b6839910161f1c4038b3b07fe201453f87fb05ee141c31e85991afa17bc11f85b3041a084c1288035075a199c12480d301fd003e0dd81b10285002e008807b003600040048067001600b457d80fb030a041c0d7807500f203aa005c07b0c1e019c004801b0e2e0044060800310620d440098d41008e00ec00081d308ee002c01082e503aa0014088800f046600bc22686af0d66035439080b501d100be1f980cb07d90086283860f00ce000c10b804b060a271c0498097014e03ac07680d500da050c21f853915d204246c48570801700040048507003e183c033803105ee000c00d803f03a6006417281d5035206ec0a4800502862ba408880cf08c207cc23e882d106e02ec3e1800a80332a040254013809e01dc06e8a73037e075404c814f00d5001601f80670c1e09a413381d5138e017c0d981b101b1000600280010026038c1848b370031004e0718b2b10610006082805706560f540028013000200c2002c0c1000601bc00f8009007e041400280c10062294c06f8021176206540c284d1017e1232010c105018200ec0238a4b0062294c06f807b005a14141c08893113222743f787fb0502214c010802f1a820db417b86ed067609c413b80670c1e011457e82d104d6271c0288a2115d225a2028cba5075a02aa022cd4105ee0db40e081db0392052c0a1832115d2019408487cf0b3201f418b40218182104c0184005808a00c40028021008b0c44022805116ca01ba028c0fd008a034401f8105176200bc6a0836d1656292c3768a8d038205fa022c105005a00941ea801f005a03f4082803f05b218f400480df008a00bc6a0836d05ee2cac52588e314ce1414376889311322bf43f787fb0382076c0e480670676052c0a1827104e62ba4084832100ca0c5c3e785990485011607e80df0611010e056834a8083066c2a08b24807f041402180c100570ca40184021965600c200dc057064a0304018401981c20392008c0a1014a2912006c09d016e035a004c00d00220414004832907a90026188800d001209e4009808b0035004e082832500ad0026006800900230044018400980120034188806f002302f412b4009801a09f406080030012010402b80fb10620654246848f0186019c00880f9011e0e5c166803e801b004c082802d004a0f5406080330e2e000c4c6800d064a015c1538351022900360098105005a00941ea80c1000626340198717064a015c15383511a820bdc1b682bb00ce00341198019004200ac082802d004a004c1ea8033010a02c400b807b003e0e5c04c809b05860e7c18281090376351406a823b0cca0c5c3f98d74805700cc38b80dd059e036200cc0670576030400180c701ea0acc0868018801b003407b805080330e5c03380c1024e00640a781a904d1008606080330e2e006406e805303c2043a00cc0330e2e036406b80c700a5004e082802d004a0f5401680b100260b1c0118669092a008406081051496010402b89c7004e007403380cd005601ec05480ef00320452015c513003e166432182d90bde26644cd8893113e226444d8a7f101e2bc43e385b300560eb4332808d018a0f241b585d90732054c0e28044804f024405c8830802703c400980c11495004e013807b0152004a013c105003e190c16c802700ae0304510898d08c2033428983811126227c44c880114fe203c57880670206042c0e0839715fa0e646a0836b0122045c2f68b0d0189045e00f838111361f1c01586650189042e03382bb01821a3432182c300da03d439784fb138e025c04d826104d608ec0a285ed087216646ba808d1335040e03382bb0a72031c07a81c105660e6418984a107920fc408583ea81eb019c15d8d2f073d009e0138040816302c408240ef83d20ad2004c009000d02c601680250087010c1ea40af804a0f52021c0f1001203d201fc2a9015e02c406a4013855600fc009804301de03b200cc0230122006408180d8822b008c00c80d9059e06641c7810f83760e7a066c0cd01be0b0a054c0bd0d490046145801080a70aec05480b7072e026402982dc821b004c1f54043812e010a072c0e5032d041606089c282070b3c080c0ad0131010e063804281ff0d240aa86f7067901de02780d68037093c07d8067071a014200cc02301b90046165827d01f6004400d8019036a01da07ec0f101eb030400340f381e20304037c06f121d0106020898c81e3030400140ef826e051c5ba80988197131400940c384fa032c061848c81db0754687408f82e2023a075c17103d903a60b8830e81cf05c418a40bf831202fa072c0fd017d038e1ae80be81c303b405f40df81e602fa062c74b018903763a180c481b31d1c06240d78e8a031206ac7490189031e14c80c4817b094c06240b7825e031205ac55d018902c634180c4815f0e1c06240ad87120312054c1350189029e33f80c4809f013c06240a58e9e0312050c74d0189027638080c481231c14062408d8d220dfa021c2bb0085021e3848a8280e70bac039405d802a0172014c22d0051021615d83928107045c1be407985d601e2040c0c10c9101f6158809c80eb03046a9406f834a01ba004c0c10011018e304806280df)) (q (ReplayFast.packedGroup 5 0x2914025800d0026006e0478040801b03f401c8091148a013c006802d003600c4008802b039e001c0b38042809703f4025804f804203f2009c027007600d4009404d80c203ca025c0df01e500160028c2080930e5c0794029805203ca023c08501e5009e01380f2808b0aec07940078226001a020c83101e500ee2b680f2805b1cbc0794011802203ca00ac507002900ae03380f2804b120c00ac0050059001e0608003000a284c4e18025121e001c09380150022009c0058145001e00ac0e34005800a03ca006c00d00f500064d18000806b070c000403181020002017c063000100ae02e8000805300a400040278482000200ac015000100865438000803f0da4000401d83f2000200dc19d000100665bf800080271e3c000401187f60002007c5c9000100363018000801708b400040098c120002002c059000300e40828001015e00b45b2800c8003002c00d8001007e002400f80050c7a003c01680fb176206540478b2b1a02024452583ab06160d7c2a6820b05c1003e01f800505b2002400f863d0d1a002c00081d30a0e2cac0188a4b061a153457e889f113a3504407885301220e641b5807f01b10016033801b0016000401f800900f603043078003000a00b457d80fb1762061406d81af032a023c075820303aa073c0b9809116ea04ec073800f0372012404340058012007c01f800b0182292c32180010a9a227442988990502227c3e1880f112620043fd850d006201ec30780470076019c00d81d308ee00440098d410122001400c804f003a118455e81310082069c29c80c506d60e640a982d300b5006603d860f00ce003c0ea86b5035e00bc3fc8ae8801f0304001807b0c1e019c10b8269009600644e381130126025c1a580eb0192050a002c01b007e000400481d30076011c06080310016292c00f850d0c86153444987fb113e1f0c0098d4100ce01ec00780051061003e048804f00ee020c0398100800b006c01f80010012074c01d8047018200c40058a4b003e1434321854d11261fec44f87c300263504048806700f6183c40780110006008417281d5000a003c0d78113098a0d2c4d881ad02850086060800300f6183c03380190041004e3768afd05ee0db419d80a3009a0b4c16b827302a201c41c8401194961434001803103a6033c397808904362d740a6802704ce0b440a2811315fa0e643e08d408017002c00680a1173d003601583d4801700fc00582d90012007c31e801b0002074c0338011005a2bec07d8bb1018206540c2837901b606bc3bf80311a021c7422580eb1a820eac1858a7306da082c00683990bde2bb2008c2d9003e18f40e984770a0e) (ReplayFast.packedGroup 3 0x1e200fc07e80c100061a34020804b000a023c07e803f018200e40008033004e00240088029003e0afc04d8019007a011a002c0fd018200fc01c80010016009c01d8035004200b401b8049003a012c001868d001200a4022802f003e026c04f804d055a102c011800505e9000e00080fd018200fc0258a45002e003400d40018182000c082803f01fa004c16c804b002a074c4c680071a820db41cc880700160024008802914ea0afc000800f00420eac0678024800f00e401f810501fa024400982d90096074c00e80211496033c04a889f101e1f0c1cc89c906d605341a580070021004e00180fd007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2488235 : (runProg 6 (evenMask 217) (s2488235,get4 s2488235 0) p2488235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h59 h60 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2488235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),Z4128,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 Z1890 101),(R u100 Z2685 100)⟩,⟨⟨Z290,Z3829,Z290,Z290⟩,Z1051,(R Z2142 u58 58),Z2843⟩,⟨⟨Z486,Z3950,Z486,Z486⟩,(R u28 Z1302 28),Z2336,(R u121 Z3142 121)⟩,⟨⟨(R Z678 u30 30),Z4041,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1590,Z2471,Z3335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R Z4144 u60 60),Z897,Z897⟩,(R u101 Z1932 101),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z338 7),Z3880,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1125,(R Z2196 u59 59),(R Z2885 u64 64)⟩,⟨⟨Z529,Z3969,Z529,Z529⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2366,(R Z3205 u122 122)⟩,⟨⟨(R u7 Z719 7),Z4058,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2503 57),Z3393⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3724,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),Z4160,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2025,Z2770⟩,⟨⟨(R u1 Z404 1),Z3907,(R u1 Z404 1),(R u1 Z404 1)⟩,(R u71 Z1163 71),Z2256,Z2911⟩,⟨⟨Z583,Z4006,Z583,Z583⟩,Z1476,Z2389,Z3257⟩,⟨⟨Z758,(R Z4075 u96 96),Z758,Z758⟩,Z1755,Z2577,Z3455⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3782,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1017 84) u92 92),(R u57 Z2067 57),Z2802⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R Z1207 u20 20),(R u37 Z2278 37),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z631,Z4024,Z631,Z631⟩,(R Z1547 u96 96),Z2432,(R Z3313 u96 96)⟩,⟨⟨Z791,(R Z4098 u60 60),Z791,Z791⟩,(R u100 Z1858 100),Z2639,Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z859 u89 89),Z4132,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u101 Z1899 101),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u7 Z315 7),Z3837,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1067,Z2161,Z2856⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2343,(R u121 Z3150 121)⟩,⟨⟨Z694,Z4045,Z694,Z694⟩,Z1595,Z2481,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z4148,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u101 Z1937 101),Z2748⟩,⟨⟨(R u7 Z343 7),Z3884,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1132 7),Z2211,Z2890⟩,⟨⟨Z541,Z3974,Z541,Z541⟩,(R u28 Z1400 28),Z2370,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z725 7),(R Z4062 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),Z4164,(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2034 u36 36),Z2780⟩,⟨⟨(R u65 Z424 65),Z3914,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1171 71),(R u100 Z2260 100),(R u57 Z2926 57)⟩,⟨⟨(R Z597 u92 92),Z4011,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1498 u89 89),Z2404,(R Z3262 u123 123)⟩,⟨⟨Z768,Z4083,Z768,Z768⟩,Z1765,(R Z2591 u122 122),Z3483⟩⟩,⟨⟨⟨Z247,Z3787,Z247,Z247⟩,(R (R u84 Z1021 84) u92 92),(R u121 Z2093 121),Z2808⟩,⟨⟨Z469,Z3936,Z469,Z469⟩,(R u84 Z1221 84),(R u37 Z2294 37),(R u57 Z3110 57)⟩,⟨⟨(R Z646 u69 69),Z4028,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1552 u96 96),Z2437,Z3317⟩,⟨⟨Z802,Z4102,Z802,Z802⟩,(R u100 Z1865 100),(R Z2645 u123 123),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z4136,Z882,Z882⟩,(R u37 Z1906 37),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R Z2168 u122 122),Z2865⟩,⟨⟨Z514,Z3958,Z514,Z514⟩,Z1341,Z2347,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z700,Z4049,Z700,Z700⟩,(R Z1603 u96 96),Z2485,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,Z4152,Z907,Z907⟩,(R u37 (R u7 Z1971 7) 37),Z2757⟩,⟨⟨(R u71 Z365 71),Z3896,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1141 7),(R Z2220 u123 123),Z2900⟩,⟨⟨(R u28 Z549 28),Z3978,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1447,Z2375,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4066 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,Z2541,Z3436⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,Z958,Z2052,Z2790⟩,⟨⟨Z444,Z3922,Z444,Z444⟩,Z1182,(R u100 Z2264 100),(R u121 Z2939 121)⟩,⟨⟨Z605,Z4015,Z605,Z605⟩,Z1533,Z2411,Z3293⟩,⟨⟨Z773,Z4087,Z773,Z773⟩,Z1817,Z2597,Z3503⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3795,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R u121 Z2106 121),Z2817⟩,⟨⟨Z477,Z3941,Z477,Z477⟩,(R u57 Z1242 57),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨Z652,Z4032,Z652,Z652⟩,Z1556,(R Z2457 u44 44),Z3321⟩,⟨⟨(R Z810 u96 96),Z4117,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u100 Z1869 100),(R (R (R Z2672 u20 20) u36 36) u60 60),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z4140,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u37 Z1910 37),(R u37 Z2716 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3876,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1100 u30 30),(R Z2192 u44 44),(R Z2880 u64 64)⟩,⟨⟨Z522,Z3963,Z522,Z522⟩,Z1384,Z2359,Z3193⟩,⟨⟨Z705,Z4054,Z705,Z705⟩,(R (R Z1630 u30 30) u64 64),(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z4156,Z915,Z915⟩,(R u101 (R u71 Z1997 71) 101),Z2764⟩,⟨⟨(R u71 Z369 71),Z3903,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R u100 Z2251 100),Z2907⟩,⟨⟨Z573,Z4001,Z573,Z573⟩,Z1463,Z2382,Z3247⟩,⟨⟨(R u71 Z746 71),(R Z4071 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1751 100),(R Z2565 u58 58),Z3449⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3775,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1000 84),(R u100 Z2056 100),Z2796⟩,⟨⟨Z453,Z3926,Z453,Z453⟩,Z1197,Z2268,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z621 u5 5),(R Z4019 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1543,Z2418,Z3301⟩,⟨⟨Z777,Z4092,Z777,Z777⟩,(R u100 Z1852 100),(R Z2618 u59 59),Z3531⟩⟩,⟨⟨⟨Z286,Z3824,Z286,Z286⟩,Z1034,Z2126,Z2834⟩,⟨⟨Z481,(R Z3945 u96 96),Z481,Z481⟩,(R u57 Z1253 57),Z2329,(R u121 Z3132 121)⟩,⟨⟨Z661,Z4036,Z661,Z661⟩,Z1563,Z2462,Z3327⟩,⟨⟨(R u1 Z828 1),Z4124,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u37 Z1880 37),(R u84 Z2680 84),Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4129,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1891 101),(R u84 Z2686 84)⟩,⟨⟨(R u7 Z304 7),Z3830,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1054,(R (R Z2143 u44 44) u58 58),Z2847⟩,⟨⟨Z488,Z3951,Z488,Z488⟩,(R (R Z1313 u30 30) u58 58),Z2340,(R u121 Z3143 121)⟩,⟨⟨Z681,Z4042,Z681,Z681⟩,Z1591,Z2472,Z3337⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4145,Z899,Z899⟩,(R u101 Z1933 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,Z2203,Z2886⟩,⟨⟨Z531,Z3971,Z531,Z531⟩,(R (R Z1392 u92 92) u123 123),Z2367,(R Z3206 u122 122)⟩,⟨⟨(R u7 Z720 7),Z4059,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3752,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z4161,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2026,Z2771⟩,⟨⟨(R u65 Z415 65),Z3908,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R u100 Z2257 100),(R u57 Z2923 57)⟩,⟨⟨(R Z593 u92 92),Z4008,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1494 u89 89),Z2392,(R Z3258 u123 123)⟩,⟨⟨Z759,(R (R Z4076 u60 60) u96 96),Z759,Z759⟩,Z1757,Z2586,Z3458⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3783,(R u100 Z185 100),(R u100 Z185 100)⟩,(R (R u84 Z1018 84) u92 92),(R u57 Z2070 57),Z2803⟩,⟨⟨Z460,(R Z3933 u60 60),Z460,Z460⟩,(R u84 Z1209 84),(R u37 Z2284 37),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z635,Z4025,Z635,Z635⟩,(R Z1548 u96 96),Z2433,(R Z3314 u96 96)⟩,⟨⟨Z795,Z4099,Z795,Z795⟩,(R u100 Z1859 100),(R Z2641 u123 123),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4133,Z864,Z864⟩,(R u101 Z1901 101),(R u100 Z2690 100)⟩,⟨⟨(R u7 Z316 7),Z3854,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1072 u69 69),(R Z2164 u122 122),Z2858⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2344,Z3158⟩,⟨⟨Z697,Z4046,Z697,Z697⟩,Z1597,Z2482,Z3353⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z4149,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1939 101),Z2753⟩,⟨⟨(R u7 Z344 7),Z3885,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2214,Z2893⟩,⟨⟨Z545,Z3975,Z545,Z545⟩,(R u28 Z1406 28),Z2372,Z3211⟩,⟨⟨Z728,Z4063,Z728,Z728⟩,Z1712,(R u121 Z2529 121),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z4165 u60 60),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u100 Z2048 100),Z2781⟩,⟨⟨(R u65 Z428 65),Z3919,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1172 71),Z2261,(R u57 Z2927 57)⟩,⟨⟨(R Z598 u92 92),Z4012,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1499 u89 89),Z2406,(R Z3263 u123 123)⟩,⟨⟨Z770,Z4084,Z770,Z770⟩,(R Z1787 u36 36),(R Z2592 u122 122),Z3495⟩⟩,⟨⟨⟨Z261,Z3789,Z261,Z261⟩,(R (R u84 Z1022 84) u92 92),(R u121 Z2096 121),Z2811⟩,⟨⟨Z470,Z3937,Z470,Z470⟩,(R u84 Z1227 84),(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨(R Z647 u69 69),Z4029,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,Z2444,Z3318⟩,⟨⟨(R Z807 u96 96),Z4114,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u100 Z1866 100),(R Z2646 u123 123),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z4137 u60 60),Z883,Z883⟩,(R u37 Z1907 37),Z2700⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1079,(R Z2169 u122 122),Z2869⟩,⟨⟨Z515,Z3959,Z515,Z515⟩,(R u28 Z1347 28),Z2348,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z701,(R Z4050 u96 96),Z701,Z701⟩,(R u28 Z1611 28),Z2486,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,Z4153,Z908,Z908⟩,(R u37 (R u7 Z1973 7) 37),Z2758⟩,⟨⟨(R u71 Z366 71),Z3898,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),(R Z2221 u123 123),Z2901⟩,⟨⟨(R u28 Z552 28),Z3979,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1458,Z2377,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z740 71),(R Z4068 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1735 u36 36),(R Z2562 u58 58),Z3439⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,Z969,Z2053,Z2791⟩,⟨⟨Z447,Z3923,Z447,Z447⟩,Z1184,Z2265,(R u121 Z2940 121)⟩,⟨⟨Z606,Z4016,Z606,Z606⟩,Z1534,Z2412,Z3295⟩,⟨⟨Z774,Z4088,Z774,Z774⟩,(R u100 Z1845 100),Z2600,Z3519⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3801,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u121 Z2109 121),Z2821⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,(R u57 Z1244 57),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨Z654,Z4033,Z654,Z654⟩,Z1557,(R (R Z2458 u44 44) u64 64),Z3322⟩,⟨⟨Z811,Z4118,Z811,Z811⟩,(R u100 Z1870 100),(R u100 Z2676 100),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),Z4141,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u37 Z1912 37),Z2722⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,(R Z1102 u30 30),(R (R Z2193 u44 44) u59 59),(R Z2881 u64 64)⟩,⟨⟨Z523,Z3964,Z523,Z523⟩,(R (R Z1388 u89 89) u92 92),Z2361,Z3194⟩,⟨⟨(R u7 Z710 7),Z4055,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4157,Z917,Z917⟩,(R u101 (R u71 Z1999 71) 101),Z2765⟩,⟨⟨(R u71 Z370 71),Z3904,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1151,Z2253,Z2908⟩,⟨⟨Z574,(R Z4002 u96 96),Z574,Z574⟩,(R Z1469 u30 30),Z2383,Z3251⟩,⟨⟨(R u71 Z748 71),(R Z4072 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1752 100),(R Z2566 u58 58),Z3451⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z1002 84),Z2057,Z2797⟩,⟨⟨Z455,Z3928,Z455,Z455⟩,Z1198,(R u100 Z2269 100),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z625 u5 5),Z4020,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1544,Z2420,Z3302⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,(R u100 Z1853 100),(R Z2620 u59 59),Z3534⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,Z1038,(R (R Z2138 u44 44) u58 58),Z2837⟩,⟨⟨Z482,Z3946,Z482,Z482⟩,(R u57 Z1254 57),Z2330,(R u121 Z3136 121)⟩,⟨⟨(R Z673 u30 30),Z4037,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1566,Z2463,Z3328⟩,⟨⟨Z833,Z4125,Z833,Z833⟩,(R u37 Z1885 37),(R u100 Z2681 100),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4130,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1892 101),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z305 7),Z3833,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1060,Z2145,Z2850⟩,⟨⟨Z490,Z3952,Z490,Z490⟩,Z1331,Z2341,(R u121 Z3144 121)⟩,⟨⟨Z686,Z4043,Z686,Z686⟩,Z1592,Z2476,Z3339⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4146,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u101 Z1934 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z340 7),Z3882,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1128,Z2205,Z2887⟩,⟨⟨Z535,Z3972,Z535,Z535⟩,(R u28 Z1395 28),Z2368,(R Z3207 u122 122)⟩,⟨⟨(R u7 Z722 7),Z4060,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3753,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z944 84),(R Z4162 u60 60),(R u84 Z944 84),(R u84 Z944 84)⟩,Z2031,Z2772⟩,⟨⟨(R u65 Z418 65),(R Z3909 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),(R u100 Z2258 100),(R u57 Z2924 57)⟩,⟨⟨(R Z595 u92 92),Z4009,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1495 u89 89),Z2394,(R Z3259 u123 123)⟩,⟨⟨Z761,(R Z4077 u96 96),Z761,Z761⟩,Z1758,(R Z2588 u122 122),Z3463⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3784,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,(R u84 Z1019 84),(R u57 Z2074 57),Z2806⟩,⟨⟨Z461,(R Z3934 u60 60),Z461,Z461⟩,(R u84 Z1215 84),(R u37 Z2285 37),Z3105⟩,⟨⟨Z637,Z4026,Z637,Z637⟩,(R Z1549 u96 96),Z2434,(R Z3315 u96 96)⟩,⟨⟨Z797,Z4100,Z797,Z797⟩,(R u100 Z1861 100),(R Z2642 u123 123),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z871,Z4134,Z871,Z871⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2691 84)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3861,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1073 u69 69),(R Z2166 u122 122),Z2859⟩,⟨⟨Z503,Z3956,Z503,Z503⟩,(R (R Z1339 u89 89) u122 122),Z2345,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z698,(R Z4047 u60 60),Z698,Z698⟩,Z1598,Z2483,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3707,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),(R Z4150 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1941 101),Z2754⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,(R u7 Z1137 7),(R Z2217 u123 123),Z2894⟩,⟨⟨Z546,Z3976,Z546,Z546⟩,(R (R u28 (R Z1416 u20 20) 28) u60 60),Z2373,Z3231⟩,⟨⟨(R u71 Z733 71),Z4064,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1729,(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z4166 u60 60),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u100 Z2049 100),Z2784⟩,⟨⟨(R Z436 u89 89),Z3920,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u71 Z1174 71),Z2262,(R u57 Z2928 57)⟩,⟨⟨Z599,Z4013,Z599,Z599⟩,Z1531,Z2408,Z3291⟩,⟨⟨Z771,Z4085,Z771,Z771⟩,(R Z1788 u36 36),(R Z2593 u122 122),Z3500⟩⟩,⟨⟨⟨Z264,Z3791,Z264,Z264⟩,Z1023,(R u121 Z2100 121),Z2813⟩,⟨⟨Z472,Z3938,Z472,Z472⟩,(R Z1232 u96 96),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨(R Z649 u69 69),Z4030,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1554,Z2450,Z3319⟩,⟨⟨(R Z808 u96 96),Z4115,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u100 Z1867 100),Z2647,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z4138,Z884,Z884⟩,(R u37 Z1908 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z327 71),Z3874,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1097 u30 30),Z2170,Z2875⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,(R u28 Z1349 28),Z2356,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z702,Z4051,Z702,Z702⟩,(R u28 Z1612 28),Z2487,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,Z4154,Z909,Z909⟩,(R u37 (R u7 Z1974 7) 37),Z2760⟩,⟨⟨(R u71 Z367 71),Z3901,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),(R Z2222 u123 123),Z2905⟩,⟨⟨(R u28 Z558 28),Z3999,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1461,Z2379,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z742 71),(R Z4069 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1749 100),(R Z2563 u58 58),Z3443⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3763,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R u84 Z997 84),(R u100 Z2054 100),Z2793⟩,⟨⟨Z450,Z3924,Z450,Z450⟩,Z1191,(R u100 Z2266 100),(R u121 Z2942 121)⟩,⟨⟨Z609,Z4017,Z609,Z609⟩,Z1535,Z2414,Z3296⟩,⟨⟨Z775,Z4089,Z775,Z775⟩,(R u100 Z1846 100),(R Z2615 u59 59),Z3528⟩⟩,⟨⟨⟨Z284,Z3806,Z284,Z284⟩,Z1030,Z2112,Z2824⟩,⟨⟨Z479,Z3943,Z479,Z479⟩,(R u57 Z1245 57),(R u101 Z2317 101),(R u57 Z3123 57)⟩,⟨⟨Z657,Z4034,Z657,Z657⟩,Z1560,(R (R Z2460 u44 44) u64 64),Z3324⟩,⟨⟨(R u1 Z817 1),Z4119,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 Z1873 37),(R u84 Z2677 84),Z3581⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3663,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z894 84),Z4142,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u37 Z1914 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1113,(R (R Z2194 u44 44) u59 59),(R Z2883 u64 64)⟩,⟨⟨Z525,(R Z3965 u96 96),Z525,Z525⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2362,Z3200⟩,⟨⟨(R u7 Z713 7),Z4056,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2497 57),Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z930,Z4158,Z930,Z930⟩,(R u101 (R u71 Z2000 71) 101),Z2766⟩,⟨⟨Z386,Z3905,Z386,Z386⟩,(R u71 Z1158 71),(R u100 Z2254 100),Z2909⟩,⟨⟨Z576,Z4003,Z576,Z576⟩,(R Z1470 u30 30),Z2385,Z3252⟩,⟨⟨(R u71 Z749 71),(R Z4073 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1753 100),(R Z2567 u58 58),Z3452⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3778,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u84 Z1009 84),Z2061,Z2798⟩,⟨⟨Z456,Z3930,Z456,Z456⟩,Z1202,Z2272,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z626,Z4021,Z626,Z626⟩,Z1545,Z2424,Z3304⟩,⟨⟨Z785,Z4096,Z785,Z785⟩,(R u100 Z1855 100),Z2627,Z3540⟩⟩,⟨⟨⟨Z288,Z3827,Z288,Z288⟩,Z1041,(R (R Z2140 u44 44) u58 58),Z2839⟩,⟨⟨Z483,Z3947,Z483,Z483⟩,Z1288,Z2333,(R u121 Z3137 121)⟩,⟨⟨(R Z675 u30 30),Z4039,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1568,Z2465,Z3331⟩,⟨⟨(R u65 Z840 65),(R Z4126 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2682 84),Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z4131,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1898 101),(R u84 Z2688 84)⟩,⟨⟨(R u7 Z306 7),Z3835,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1064,Z2154,Z2855⟩,⟨⟨Z491,Z3953,Z491,Z491⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2342,(R u121 Z3149 121)⟩,⟨⟨Z688,Z4044,Z688,Z688⟩,Z1594,Z2477,Z3341⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4147,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u101 Z1936 101),(R u101 Z2745 101)⟩,⟨⟨(R u7 Z341 7),Z3883,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1129,Z2207,Z2888⟩,⟨⟨Z538,Z3973,Z538,Z538⟩,(R u28 Z1397 28),Z2369,(R Z3209 u122 122)⟩,⟨⟨(R u7 Z723 7),Z4061,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),Z4163,(R u84 Z945 84),(R u84 Z945 84)⟩,(R Z2033 u36 36),Z2773⟩,⟨⟨(R u65 Z422 65),(R Z3910 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),Z2259,(R u57 Z2925 57)⟩,⟨⟨(R Z596 u92 92),Z4010,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1496 u89 89),Z2401,(R Z3260 u123 123)⟩,⟨⟨Z764,(R Z4078 u96 96),Z764,Z764⟩,Z1763,(R Z2589 u122 122),Z3477⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3786,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,(R (R u84 Z1020 84) u92 92),(R u57 Z2080 57),Z2807⟩,⟨⟨Z467,Z3935,Z467,Z467⟩,(R u84 Z1220 84),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨Z641,Z4027,Z641,Z641⟩,(R Z1550 u96 96),Z2435,(R Z3316 u96 96)⟩,⟨⟨Z799,Z4101,Z799,Z799⟩,(R u100 Z1862 100),(R Z2644 u123 123),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4135,Z873,Z873⟩,Z1905,(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1075 u69 69),(R Z2167 u122 122),Z2862⟩,⟨⟨Z512,(R Z3957 u60 60),Z512,Z512⟩,(R (R Z1340 u92 92) u122 122),Z2346,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z699,Z4048,Z699,Z699⟩,(R Z1600 u96 96),Z2484,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z906 84),Z4151,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u37 (R u7 Z1962 7) 37),Z2755⟩,⟨⟨(R u71 Z363 71),Z3895,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1139 7),(R Z2219 u123 123),Z2895⟩,⟨⟨Z547,(R Z3977 u60 60),Z547,Z547⟩,(R (R u28 (R Z1418 u20 20) 28) u60 60),Z2374,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z736 71),(R Z4065 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1730,Z2537,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),Z4167,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2051,Z2786⟩,⟨⟨Z440,Z3921,Z440,Z440⟩,(R u71 Z1175 71),(R u100 Z2263 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z602,(R Z4014 u60 60),Z602,Z602⟩,Z1532,Z2409,Z3292⟩,⟨⟨Z772,Z4086,Z772,Z772⟩,(R u100 Z1799 100),Z2594,Z3501⟩⟩,⟨⟨⟨Z267,Z3792,Z267,Z267⟩,Z1024,(R u121 Z2102 121),Z2815⟩,⟨⟨Z476,Z3939,Z476,Z476⟩,(R u57 Z1239 57),(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨(R Z651 u69 69),(R Z4031 u60 60),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1555,(R (R Z2456 u44 44) u64 64),Z3320⟩,⟨⟨(R Z809 u96 96),Z4116,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u100 Z1868 100),Z2648,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z4139,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u37 Z1909 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z330 71),Z3875,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1098 u30 30),(R (R Z2191 u44 44) u59 59),Z2878⟩,⟨⟨Z520,Z3962,Z520,Z520⟩,(R Z1367 u59 59),Z2358,Z3188⟩,⟨⟨Z704,Z4052,Z704,Z704⟩,(R u28 Z1623 28),Z2488,Z3384⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R Z4155 u60 60),Z910,Z910⟩,(R u101 (R u71 Z1988 71) 101),Z2762⟩,⟨⟨(R u71 Z368 71),Z3902,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2250,Z2906⟩,⟨⟨(R Z568 u44 44),Z4000,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1462,Z2380,Z3246⟩,⟨⟨(R u71 Z745 71),(R Z4070 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1750 100),Z2564,Z3446⟩⟩,⟨⟨⟨Z178,Z3764,Z178,Z178⟩,(R u84 Z999 84),(R u100 Z2055 100),Z2794⟩,⟨⟨Z452,Z3925,Z452,Z452⟩,Z1196,(R u100 Z2267 100),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R Z620 u5 5),Z4018,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1536,Z2415,Z3298⟩,⟨⟨Z776,Z4090,Z776,Z776⟩,(R u100 Z1848 100),(R Z2616 u59 59),Z3530⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,Z1032,Z2117,Z2829⟩,⟨⟨Z480,Z3944,Z480,Z480⟩,(R u57 Z1248 57),Z2325,(R u57 Z3124 57)⟩,⟨⟨Z659,(R Z4035 u96 96),Z659,Z659⟩,Z1562,(R (R Z2461 u44 44) u64 64),Z3325⟩,⟨⟨(R u1 Z823 1),Z4120,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 Z1879 37),(R u100 Z2679 100),Z3582⟩⟩⟩,⟨⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨Z895,Z4143,Z895,Z895⟩,(R u37 Z1915 37),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z337 7),Z3879,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1117,(R (R Z2195 u44 44) u59 59),(R Z2884 u64 64)⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2365,Z3204⟩,⟨⟨(R u7 Z714 7),Z4057,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2499 57),Z3390⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z935,(R Z4159 u60 60),Z935,Z935⟩,Z2011,Z2768⟩,⟨⟨Z387,Z3906,Z387,Z387⟩,(R u71 Z1161 71),Z2255,Z2910⟩,⟨⟨Z579,Z4004,Z579,Z579⟩,Z1475,Z2388,Z3253⟩,⟨⟨(R u71 Z751 71),(R Z4074 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1754 100),Z2573,Z3454⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3780,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,(R u84 Z1012 84),Z2064,Z2800⟩,⟨⟨Z458,Z3931,Z458,Z458⟩,(R Z1205 u20 20),Z2276,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z628,Z4023,Z628,Z628⟩,Z1546,Z2430,Z3307⟩,⟨⟨Z788,(R Z4097 u60 60),Z788,Z788⟩,(R u100 Z1856 100),Z2636,Z3545⟩⟩,⟨⟨⟨Z289,Z3828,Z289,Z289⟩,(R Z1049 u5 5),(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z485,Z3949,Z485,Z485⟩,(R u28 Z1291 28),Z2335,(R u121 Z3138 121)⟩,⟨⟨(R Z676 u30 30),Z4040,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1579,Z2470,Z3333⟩,⟨⟨(R u65 Z843 65),(R Z4127 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 Z1889 101),(R u100 (R u84 Z2683 84) 100),Z3609⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2488235 ok2488235)
