import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2106016 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 8523735143) (lf 17046683727)) (node (lf 14027202705) (lf 106115691372719) (lf 17114718399) (lf 14027202705)) (node (lf 1286173) (lf 1695943) (lf 3342667) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 139103053766813) (lf 100065759117336) (lf 88859811084653856798556166))) (node (node (lf 10000343173) (lf 11437512784544503578662) (lf 1007699) (lf 139654889193596)) (node (lf 5704425477) (lf 12953460897) (lf 3449251) (lf 5704425477)) (node (lf 12819112095) (lf 14698569875) (lf 3424613) (lf 12819112095)) (node (lf 128104447402121) (lf 15101305049) (lf 139648446742556) (lf 128104447402121))) (node (node (lf 1122313) (lf 12416639129) (lf 7986798679) (lf 1122313)) (node (lf 84022336846697872777953286) (lf 116561924366530) (lf 3309863) (lf 84022336846697872777953286)) (node (lf 123705863954589) (lf 103367511432038939215151174) (lf 3473779) (lf 123705863954589)) (node (lf 130304007577765) (lf 13208400242012121219142) (lf 138550008840236) (lf 130304007577765))) (node (node (lf 1302673) (lf 1024059) (lf 16980599019) (lf 1302673)) (node (lf 119307280507029) (lf 1053962173398220994) (lf 3522871) (lf 119307280507029)) (node (lf 11476983971) (lf 14564384921) (lf 3441023) (lf 11476983971)) (node (lf 16040452267) (lf 16846282987) (lf 13893107776) (lf 16040452267)))) (node (node (node (lf 1204359) (lf 483379) (lf 1144045712696983758) (lf 126458065109076)) (node (lf 10403094675) (lf 140200551866551) (lf 2072801) (lf 10403094675)) (node (lf 121506572230805) (lf 123159329751244) (lf 3490133) (lf 121506572230805)) (node (lf 100617059377319) (lf 121510330736797) (lf 116558433779736) (lf 100617059377319))) (node (node (lf 11074183301) (lf 105015642742935) (lf 679987) (lf 11074183301)) (node (lf 117108525670547) (lf 680003) (lf 3162383) (lf 117108525670547)) (node (lf 14966579355) (lf 46734814781461) (lf 3359079) (lf 14966579355)) (node (lf 8560118009301034123400) (lf 876643) (lf 105564391079976) (lf 8560118009301034123400))) (node (node (lf 92918464454789) (lf 864792845495894168) (lf 1908921) (lf 92918464454789)) (node (lf 118207768879251) (lf 6912925767) (lf 3457321) (lf 118207768879251)) (node (lf 123705863938201) (lf 999917878962176198) (lf 3187075) (lf 123705863938201)) (node (lf 1062944631225090188) (lf 128108608413863) (lf 117659958689846) (lf 1062944631225090188))) (node (node (lf 1433759) (lf 1024045) (lf 16846250171) (lf 1433759)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 3440961) (lf 6789122479188201341064)) (node (lf 303139) (lf 1008925627905638552) (lf 12214255623) (lf 303139)) (node (lf 8781505959783715651750) (lf 1024109) (lf 126456722931776) (lf 8781505959783715651750)))) (node (node (node (lf 1597603) (lf 12550856883) (lf 202317522370640) (lf 126458199326806)) (node (lf 7748434236364146507923) (lf 9371810785588483047582) (lf 3162371) (lf 7748434236364146507923)) (node (lf 990878240020267148) (lf 5839167571) (lf 3539287) (lf 990878240020267148)) (node (lf 6715398561535624495238) (lf 1826911) (lf 138548666662936) (lf 6715398561535624495238))) (node (node (lf 73735) (lf 828762948696850582) (lf 2056371) (lf 73735)) (node (lf 117108525670533) (lf 1859779) (lf 3211543) (lf 117108525670533)) (node (lf 1318945) (lf 12544200349672429617172) (lf 3539303) (lf 1318945)) (node (lf 129205167038635) (lf 15772442787) (lf 126455112319016) (lf 129205167038635))) (node (node (lf 756683911430455428) (lf 855786745484361882) (lf 2056315) (lf 756683911430455428)) (node (lf 118209782210711) (lf 1477229061658427460) (lf 3424565) (lf 118209782210711)) (node (lf 106113677861009) (lf 1777753) (lf 3416479) (lf 106113677861009)) (node (lf 4228259887) (lf 1071984270166769830) (lf 139650191573046) (lf 4228259887))) (node (node (lf 3288473609) (lf 69823350956087) (lf 139105000063196) (lf 3288473609)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 3342663) (lf 7969822190145161576584)) (node (lf 95119098552483) (lf 14832853203) (lf 1695879) (lf 95119098552483)) (node (lf 4362477609) (lf 139104127639725) (lf 1835203) (lf 4362477609)))) (node (node (node (lf 4630585349) (lf 12550824083) (lf 974947) (lf 16913268860)) (node (lf 5704425491) (lf 1441187619047604256) (lf 3260675) (lf 5704425491)) (node (lf 6375612447) (lf 14698586323) (lf 3318163) (lf 6375612447)) (node (lf 1333091880732508196) (lf 9371954918371161129118) (lf 105563585773596) (lf 1333091880732508196))) (node (node (lf 1122439) (lf 106115288719513) (lf 137454121795762) (lf 1122439)) (node (lf 30238650343447) (lf 696389) (lf 3424537) (lf 30238650343447)) (node (lf 10625473221738958618640) (lf 990910679573217428) (lf 3441009) (lf 10625473221738958618640)) (node (lf 97318390292645) (lf 195720318304292) (lf 105564659515436) (lf 97318390292645))) (node (node (lf 95118293049477) (lf 1126002723126591642) (lf 8523833451) (lf 95118293049477)) (node (lf 10330573015638421454868) (lf 1925325) (lf 3359031) (lf 10330573015638421454868)) (node (lf 1335331) (lf 5973385241) (lf 3539325) (lf 1335331)) (node (lf 12819243183) (lf 1925227) (lf 139650460008506) (lf 12819243183))) (node (node (lf 10805715085) (lf 106115691405495) (lf 14093884496544902529086) (lf 10805715085)) (node (lf 102814874558611) (lf 647239) (lf 3490121) (lf 102814874558611)) (node (lf 30239321546787) (lf 12839492372788972978204) (lf 16912539772) (lf 30239321546787)) (node (lf 106114751783085) (lf 130307833036972) (lf 1835087) (lf 106114751783085))))) (node (node (node (node (lf 1106053) (lf 864788446912512144) (lf 8523735087) (lf 17047347326)) (node (lf 7674638256168252833928) (lf 106115691372703) (lf 2089213) (lf 7674638256168252833928)) (node (lf 88521223397525) (lf 1827023) (lf 3375445) (lf 88521223397525)) (node (lf 96218610196643) (lf 123709890928797) (lf 102264782405656) (lf 96218610196643))) (node (node (lf 11074084997) (lf 11437512784544503578646) (lf 1007667) (lf 11074084997)) (node (lf 83418980732527781374738436) (lf 869299194036617376) (lf 3482023) (lf 83418980732527781374738436)) (node (lf 14966595743) (lf 8043744303020015894674) (lf 3457381) (lf 14966595743)) (node (lf 6789194545579406164104) (lf 8302034753247350751392) (lf 94569274638376) (lf 6789194545579406164104))) (node (node (lf 2751602697) (lf 12953526441) (lf 7986798647) (lf 2751602697)) (node (lf 84023517438318590189256710) (lf 112163408068740) (lf 3375401) (lf 84023517438318590189256710)) (node (lf 123705863954585) (lf 103367511405016791359471638) (lf 3539315) (lf 123705863954585)) (node (lf 130303739076749) (lf 13208400242012121219110) (lf 139649520484396) (lf 130303739076749))) (node (node (lf 1433745) (lf 532525) (lf 16980598971) (lf 1433745)) (node (lf 119307817394327) (lf 1679437) (lf 3350935) (lf 119307817394327)) (node (lf 8338730055520019054755) (lf 15101272277) (lf 3473791) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 9224444023324234498218) (lf 116561118134336) (lf 12819226791)))) (node (node (node (lf 1335431) (lf 417827) (lf 1144045712696787118) (lf 138552693194836)) (node (lf 14161191059) (lf 140200551866543) (lf 2072769) (lf 14161191059)) (node (lf 720662262378037388) (lf 114912791199888) (lf 3539285) (lf 720662262378037388)) (node (lf 127005875314855) (lf 139103053717661) (lf 117657945423896) (lf 127005875314855))) (node (node (lf 13221666949) (lf 7010591510958326464662) (lf 13651140118577370775602) (lf 13221666949)) (node (lf 86321931657349) (lf 1614019) (lf 3211535) (lf 86321931657349)) (node (lf 12819095703) (lf 12544200349672429731908) (lf 3408231) (lf 12819095703)) (node (lf 8560118009301034107016) (lf 811043) (lf 116559507521576) (lf 8560118009301034107016))) (node (node (lf 92919001325701) (lf 105015911211163) (lf 1777849) (lf 92919001325701)) (node (lf 100615985504407) (lf 98531217821735768159698950) (lf 3522857) (lf 100615985504407)) (node (lf 106113677893777) (lf 999917878962176150) (lf 3219847) (lf 106113677893777)) (node (lf 1062946280693858444) (lf 1071984270166999238) (lf 15033876534) (lf 1062946280693858444))) (node (node (lf 927837191354318982) (lf 1024029) (lf 16846119099) (lf 927837191354318982)) (node (lf 7969714099905612644488) (lf 14832738501) (lf 3522881) (lf 7969714099905612644488)) (node (lf 335909) (lf 1794139) (lf 12885426183) (lf 335909)) (node (lf 1450033) (lf 893005) (lf 138551351017536) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 12282388643) (lf 202317522370608) (lf 138552827412566)) (node (lf 1220629) (lf 1581121) (lf 3195139) (lf 1220629)) (node (lf 990879889489035404) (lf 6107603027) (lf 3490139) (lf 990879889489035404)) (node (lf 8486285992611741450374) (lf 69825364451415) (lf 139648178307096) (lf 8486285992611741450374))) (node (node (lf 188423) (lf 855785096552431766) (lf 1859795) (lf 188423)) (node (lf 954846693886673028) (lf 1613893) (lf 3277079) (lf 954846693886673028)) (node (lf 35736342749209) (lf 121510599237843) (lf 3285391) (lf 35736342749209)) (node (lf 129205167022243) (lf 1053968771877191842) (lf 138549740404776) (lf 129205167022243))) (node (node (lf 756688309476966532) (lf 1126004372998078634) (lf 8523849851) (lf 756688309476966532)) (node (lf 7895918115861830975622) (lf 1477229060987322376) (lf 3473717) (lf 7895918115861830975622)) (node (lf 123705863905425) (lf 5973401685) (lf 3441021) (lf 123705863905425)) (node (lf 4228243495) (lf 1071983720075411622) (lf 105565599039546) (lf 4228243495))) (node (node (lf 5435957257) (lf 69823350956079) (lf 2089087) (lf 5435957257)) (node (lf 7969822190145161560200) (lf 14832738445) (lf 3375433) (lf 7969822190145161560200)) (node (lf 95119098552453) (lf 14967070875) (lf 1835015) (lf 95119098552453)) (node (lf 3288670225) (lf 139104127393965) (lf 16912449603) (lf 3288670225)))) (node (node (node (lf 4630683653) (lf 303125) (lf 974931) (lf 17047486590)) (node (lf 1677893637) (lf 106115691389089) (lf 3285391) (lf 1677893637)) (node (lf 4228112407) (lf 14295916691) (lf 3514795) (lf 4228112407)) (node (lf 1333088032240467976) (lf 9371954918370892693662) (lf 117658213859356) (lf 1333088032240467976))) (node (node (lf 1237127) (lf 12953526455) (lf 8523800679) (lf 1237127)) (node (lf 47832447000599) (lf 5704884293) (lf 3473689) (lf 47832447000599)) (node (lf 10625612834976808796176) (lf 972894631594852500) (lf 3457393) (lf 10625612834976808796176)) (node (lf 97318390292621) (lf 195719646969892) (lf 117659287601196) (lf 97318390292621))) (node (node (lf 112711552966797) (lf 532539) (lf 8523833435) (lf 112711552966797)) (node (lf 10330573011789929414664) (lf 1794243) (lf 3408183) (lf 10330573011789929414664)) (node (lf 2617548835) (lf 14564384981) (lf 3359103) (lf 2617548835)) (node (lf 16040468655) (lf 16040960235) (lf 12885450816) (lf 16040468655))) (node (node (lf 10805715081) (lf 106115691405487) (lf 14093884496544902398014) (lf 10805715081)) (node (lf 120409073885339) (lf 778319) (lf 3195211) (lf 120409073885339)) (node (lf 30239724216359) (lf 123709890977949) (lf 17046757502) (lf 30239724216359)) (node (lf 106114751783081) (lf 138554371571884) (lf 1835215) (lf 106114751783081))))) (node (node (node (node (lf 1335429) (lf 1466419) (lf 140203773485287) (lf 117661971955796)) (node (lf 1543675923) (lf 105015911309487) (lf 2089185) (lf 1543675923)) (node (lf 88521223397517) (lf 1958095) (lf 3391829) (lf 88521223397517)) (node (lf 100616656707747) (lf 123709890863261) (lf 105563317338136) (lf 100616656707747))) (node (node (lf 13221568645) (lf 11437512780695877238806) (lf 811091) (lf 13221568645)) (node (lf 86321931657363) (lf 565315) (lf 3514795) (lf 86321931657363)) (node (lf 10671579287) (lf 1744981) (lf 3506533) (lf 10671579287)) (node (lf 8560118009301034123428) (lf 1859683) (lf 100066832859176) (lf 8560118009301034123428))) (node (node (lf 2751668233) (lf 12953526425) (lf 7986667575) (lf 2751668233)) (node (lf 87421443301523) (lf 116561454579844) (lf 3408169) (lf 87421443301523)) (node (lf 88521223381137) (lf 119311441748167) (lf 3252619) (lf 88521223381137)) (node (lf 792728653582860428) (lf 13208400238163494748198) (lf 105565330604086) (lf 792728653582860428))) (node (node (lf 1302663) (lf 532509) (lf 17114816747) (lf 1302663)) (node (lf 101715094446217) (lf 6241755205) (lf 3375425) (lf 101715094446217)) (node (lf 1351717) (lf 14564368537) (lf 3539327) (lf 1351717)) (node (lf 16040452263) (lf 1941613) (lf 117660629778496) (lf 16040452263)))) (node (node (node (lf 1335443) (lf 417811) (lf 1144045712428351662) (lf 139652204838996)) (node (lf 10403111059) (lf 140200551866527) (lf 1843393) (lf 10403111059)) (node (lf 990879889489084564) (lf 123159329751184) (lf 3359063) (lf 990879889489084564)) (node (lf 127005875298467) (lf 139103053652125) (lf 15033630744) (lf 127005875298467))) (node (node (lf 13221798021) (lf 855785096552530086) (lf 2056419) (lf 13221798021)) (node (lf 117108525703317) (lf 1630403) (lf 3293455) (lf 117108525703317)) (node (lf 14966579351) (lf 12544200349672429731860) (lf 3424615) (lf 14966579351)) (node (lf 102816082665643) (lf 15772475619) (lf 117659019165736) (lf 102816082665643))) (node (node (lf 92919001391241) (lf 138001528610971) (lf 15638143161) (lf 92919001391241)) (node (lf 118209782161559) (lf 963883583311200390) (lf 3375413) (lf 118209782161559)) (node (lf 123705863938193) (lf 972895731106496662) (lf 3375485) (lf 123705863938193)) (node (lf 1433647) (lf 1071984270166999206) (lf 126456051843126) (lf 1433647))) (node (node (lf 1187857) (lf 1564735) (lf 2072701) (lf 1187857)) (node (lf 7969822190145161576596) (lf 15906480325) (lf 3547567) (lf 7969822190145161576596)) (node (lf 368677) (lf 6376104027) (lf 12886007872) (lf 368677)) (node (lf 4362477615) (lf 892973) (lf 139650862661696) (lf 4362477615)))) (node (node (node (lf 1089541) (lf 12282388627) (lf 202317387923504) (lf 139652339056726)) (node (lf 1677893651) (lf 4362592305) (lf 3227907) (lf 1677893651)) (node (lf 2214846487) (lf 5704933395) (lf 3277149) (lf 2214846487)) (node (lf 1384489) (lf 69825364418591) (lf 92369446043676) (lf 1384489))) (node (node (lf 319495) (lf 855784546461073558) (lf 1859763) (lf 319495)) (node (lf 1237015) (lf 5704884293) (lf 3375385) (lf 1237015)) (node (lf 35736342732825) (lf 119311307530389) (lf 3375473) (lf 35736342732825)) (node (lf 1053937981860438178) (lf 7315431461) (lf 139649252048936) (lf 1053937981860438178))) (node (node (lf 86321394720901) (lf 1126004372998078618) (lf 8389615723) (lf 86321394720901)) (node (lf 7896026205551422750854) (lf 12175328519692063703106) (lf 3506485) (lf 7896026205551422750854)) (node (lf 8265006124671624773776) (lf 48934106603545) (lf 3473789) (lf 8265006124671624773776)) (node (lf 7449468967) (lf 15638257833) (lf 15033909306) (lf 7449468967))) (node (node (lf 5436088337) (lf 69823216672815) (lf 69827243663455) (lf 5436088337)) (node (lf 1269787) (lf 8707854109071898083468) (lf 3408201) (lf 1269787)) (node (lf 92370051022980) (lf 9224371956933029675162) (lf 1835143) (lf 92370051022980)) (node (lf 4362477585) (lf 138554371817676) (lf 16913031292) (lf 4362477585)))) (node (node (node (lf 4630814725) (lf 169328146415636) (lf 974899) (lf 138553901154406)) (node (lf 5704458261) (lf 12953575601) (lf 3326211) (lf 5704458261)) (node (lf 6375596055) (lf 14698602707) (lf 3375461) (lf 6375596055)) (node (lf 1333091880732508168) (lf 9371950412022486253726) (lf 15033663516) (lf 1333091880732508168))) (node (node (lf 1368199) (lf 101717107875993) (lf 8523800663) (lf 1368199)) (node (lf 47832446984211) (lf 5704818693) (lf 3522841) (lf 47832446984211)) (node (lf 88521357631641) (lf 990909030104334484) (lf 3482023) (lf 88521357631641)) (node (lf 130304007577771) (lf 195720318058532) (lf 15033794604) (lf 130304007577771))) (node (node (lf 253969) (lf 483373) (lf 8523833403) (lf 253969)) (node (lf 10330573015638421438472) (lf 1925315) (lf 3424567) (lf 10330573015638421438472)) (node (lf 11208532131) (lf 119311441764505) (lf 3383707) (lf 11208532131)) (node (lf 11745452199) (lf 15906726115) (lf 13087801408) (lf 11745452199))) (node (node (lf 11879456905) (lf 106115691405471) (lf 14093884496544365527102) (lf 11879456905)) (node (lf 102815008776339) (lf 909391) (lf 3244363) (lf 102815008776339)) (node (lf 56628003282983) (lf 139103053766869) (lf 85772107743256) (lf 56628003282983)) (node (lf 106114751766697) (lf 1957999) (lf 16912449615) (lf 106114751766697))))) (node (node (node (node (lf 1597573) (lf 450611) (lf 131407411994799) (lf 15034122324)) (node (lf 10134659219) (lf 105015911309471) (lf 2089153) (lf 10134659219)) (node (lf 121506840682651) (lf 1712209) (lf 3473749) (lf 121506840682651)) (node (lf 127004935774371) (lf 139103322218653) (lf 13087473688) (lf 127004935774371))) (node (node (lf 13221601413) (lf 105015777091735) (lf 811059) (lf 13221601413)) (node (lf 117108257235091) (lf 581699) (lf 3547567) (lf 117108257235091)) (node (lf 12819095707) (lf 51132995624981) (lf 3539301) (lf 12819095707)) (node (lf 8560081976655523119240) (lf 843875) (lf 102265856147496) (lf 8560081976655523119240))) (node (node (lf 84122371432581) (lf 12416524441) (lf 1908953) (lf 84122371432581)) (node (lf 100615582834835) (lf 1630279) (lf 3424553) (lf 100615582834835)) (node (lf 106113677893785) (lf 119311441649815) (lf 3449251) (lf 106113677893785)) (node (lf 1062946280693907596) (lf 13208400242012120989734) (lf 116560447045686) (lf 1062946280693907596))) (node (node (lf 1433735) (lf 1024065) (lf 17114816699) (lf 1433735)) (node (lf 119309428072601) (lf 14832771277) (lf 3408193) (lf 119309428072601)) (node (lf 2751766563) (lf 15101272217) (lf 10201653272) (lf 2751766563)) (node (lf 16040583343) (lf 893035) (lf 15033958464) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 7449976913) (lf 15034138710)) (node (lf 14161207443) (lf 9371810785588751483038) (lf 139654889996480) (lf 14161207443)) (node (lf 990879889489084556) (lf 1728595) (lf 3473751) (lf 990879889489084556)) (node (lf 127005875364007) (lf 9298167940976811344076) (lf 126454038577176) (lf 127005875364007))) (node (node (lf 7231862348606289805445) (lf 855785096552530070) (lf 2056403) (lf 7231862348606289805445)) (node (lf 117108257235077) (lf 1728707) (lf 3178773) (lf 117108257235077)) (node (lf 14966841503) (lf 12544182333624451366932) (lf 3457383) (lf 14966841503)) (node (lf 102815948431523) (lf 15504007331) (lf 15033761832) (lf 102815948431523))) (node (node (lf 684626317392527492) (lf 102816351084699) (lf 15571026104) (lf 684626317392527492)) (node (lf 118209782145171) (lf 1035941177349128326) (lf 3391797) (lf 118209782145171)) (node (lf 123708011454621) (lf 999917878962077846) (lf 3391869) (lf 123708011454621)) (node (lf 3288719399) (lf 1044962122311188646) (lf 138550679928886) (lf 3288719399))) (node (node (lf 2214731785) (lf 69823350956091) (lf 1711436586065690716) (lf 2214731785)) (node (lf 7969822186296669536392) (lf 13758931085) (lf 3211591) (lf 7969822186296669536392)) (node (lf 303109) (lf 104576584825608357357961242) (lf 1597575) (lf 303109)) (node (lf 4362477613) (lf 8389501005) (lf 1835075) (lf 4362477613)))) (node (node (node (lf 2483101701) (lf 12550824099) (lf 1007735) (lf 15436873830)) (node (lf 46730922074131) (lf 4362477601) (lf 3252619) (lf 46730922074131)) (node (lf 4228128799) (lf 14430150867) (lf 3342685) (lf 4228128799)) (node (lf 22542605918217) (lf 122610245099679) (lf 102265050841116) (lf 22542605918217))) (node (node (lf 581639) (lf 106115288719529) (lf 1728691) (lf 581639)) (node (lf 30238247673875) (lf 630853) (lf 3408153) (lf 30238247673875)) (node (lf 35736342700049) (lf 990910679573217476) (lf 3408241) (lf 35736342700049)) (node (lf 1417261) (lf 195720318304324) (lf 102266124582956) (lf 1417261))) (node (node (lf 95118293082253) (lf 1126004372998013082) (lf 8389615707) (lf 95118293082253)) (node (lf 1253401) (lf 1794253) (lf 3522869) (lf 1253401)) (node (lf 8265006124671624741008) (lf 5973401625) (lf 3506557) (lf 8265006124671624741008)) (node (lf 7449600047) (lf 15638249640) (lf 138550948364346) (lf 7449600047))) (node (node (lf 9731940489) (lf 69823216672799) (lf 14093884496544902529118) (lf 9731940489)) (node (lf 102815008792731) (lf 663631) (lf 3457353) (lf 102815008792731)) (node (lf 1368103) (lf 1810525) (lf 16912449543) (lf 1368103)) (node (lf 97318524526761) (lf 138554371817644) (lf 17047249022) (lf 97318524526761)))) (node (node (node (lf 9463472261) (lf 1499191) (lf 1007715) (lf 139653412798566)) (node (lf 5704491029) (lf 12953575585) (lf 3416479) (lf 5704491029)) (node (lf 10805829783) (lf 14430134419) (lf 3391845) (lf 10805829783)) (node (lf 1333091880732491784) (lf 15101321377) (lf 138548935098396) (lf 1333091880732491784))) (node (node (lf 1630343) (lf 12416639145) (lf 8523800631) (lf 1630343)) (node (lf 47832447049751) (lf 117111747289221) (lf 3178785) (lf 47832447049751)) (node (lf 106113677910173) (lf 990910679573102740) (lf 3359091) (lf 106113677910173)) (node (lf 130303739125901) (lf 1892455) (lf 126455380754476) (lf 130303739125901))) (node (node (lf 9961593105864873607174) (lf 483357) (lf 17114833147) (lf 9961593105864873607174)) (node (lf 101715094462613) (lf 1925339) (lf 3473719) (lf 101715094462613)) (node (lf 15235063971) (lf 15101272279) (lf 3408255) (lf 15235063971)) (node (lf 12819226795) (lf 15906726059) (lf 12885549120) (lf 12819226795))) (node (node (lf 11879587985) (lf 140200686117051) (lf 14093884494345342271550) (lf 11879587985)) (node (lf 120409073868947) (lf 1712335) (lf 3260747) (lf 120409073868947)) (node (lf 56628540153895) (lf 121510733455517) (lf 94568200896536) (lf 56628540153895)) (node (lf 97318390276241) (lf 8523735147) (lf 16913129596) (lf 97318390276241))))))
set_option maxRecDepth 524288 in
private def p2106016 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b5621d840108f1066e0bb819a833f01140cf46d38916120c2f646d1887e05ec20182210c7611e22fbc17b0bed1a86245866d8912179a2fbc179093d17d620a84c70a710356092808d01a917c602b81c48bbb10bc19c440582d2068e2f785f90ae6125a0c2c405075a0f8a062c21102e20614118822d01960a14035804d03fe068a053c0a7018e0314074822b009a01aa1ccc27904720a8c29180cb0731161e01683f5039515c60d786c9002112a610c84a9001d15be235837485b7086410b82da8acf159c17981c705de0cf22b3c2f105da0cf22a5c0f7050e09422a1c211051207e6233825281fb07e41008540818b086418d80c501fa02422a0c65d00d603dc12840ff81fe14f610b82588a7710bc19d453381e603a41ae80d48a5f10dc19e451b840e088a28cc207044103fe23582db01fe086412c40ff81fe0b6a276c2ab0679004e2ba801289c715e428d43018ace146217cc56d09d90b862bd84e2859f15c417042ad807e0ab2166c30105990a9e18082ce806f0be4153803685c315bc170401180220b82003c00705c1003e00782e0802717c4009451b8bea004a28cc587002513b62ee801289c717dc00942db85b6004a156c2ad00250abe157801285570aac00942b18562004a24ec4e30939017e28c805e800314cc00044938a96124a265c4ed09950dbe28d836e89f3146c27c45138a7a14ea27bc53d0a5d12b629e84f68857150421544998a8610aa1b7c51306dd017e256805e80031264000449d893a000232ac3db0815127e01986a0860b084433641e1860a07821ccc211045d054e1f881528617084424f422b842208aa165c2370ca9030601980c0830300d40c04037806e0b2a061c0330185014601c8050809f00e402742ff85fe0c2a186c2ff06190c2617f830881a700ec06940d5807603520c9c03d0325064601e819086070c0c1cc4323855e0c8a160c2ab05810b0e15582c2858b0aac1624409860a1022205c30508151036182840c87670ac41d9439d86060e721cdc30307350b3615682cc859f0ab416740538072014a094c30302511b3e20084b1874e0f0a23fc00108fe12c2249c49300011b3602481a28cb301fc32c455d884e087229fc55d0a7d1b2e0d782528d9311a412946c7869610cc1e6467f849607121a4c39106910346068822e85e70bc417981c68a93024c10d867f01e512fe10884a988d206c41294395872a0e4c27d443180be12a42a484be84af02d402080ea84a3095c21882508d8b081c33b46c380ae042a194c42506520eea141c30506020f42140c283050201aa360c41907711afe18883428d7b0b7c1c746bb816a0d2a35cc0b507220d2a35bc171035e071235ac1af02c51ace229847a8d63015c0a281128d5f0d341a7831d07311ab630f84430ba11aae30a84450ba1140613385ec85ab140416a46a982d6067a353c3a7095e1a2c1dc46a587160ce232bc231045e078c32b46a386220d4c15c832f0cb60eda350c0b9016e125a34fc16b0d3b081c10e468985721a2234dc21d08520cb234cc1850c99151e05d84450445148e10081f900d512f623781a7834e148a25cc5470971129e25384bc895712ac02f469785921a561d383c08993016c0e444a389461322349c3f30cf51a460c5822c898f151c263468f8912186a316c19f053218b4263468d819e08c227ec4fd05a912ee264853d09751a2e28f84c48d130e9c1db4687819a0d32342c4a30a461a0e15c83bc8cff01040cf445f88be118c33f85d88d030ae4329467f84b6122c2f6467d847a08ba27fc09d065d126e16a849b09fd19ee02d81ca82a706c40e441438286054a33cc0cd046119de221817f044119d61db83bd074e05b40b585bf07aa168a286c033006a0892257c17f033112462ae850c8147000405184910a9212ba339c0cb00d5156e2ad855d09990f861f084388ce30e9c1dc447f8a96124a0f0c3db0816079c0f0825286e710fc13884010c4501c6038806f053104a60948373073101ce169807305a111f623f841708f919be0a381490bcd19b624f806b0a0b03dc1438254893f06b41428252851b127c282832e85170a2c146806a8cd706bc12c466988c6119c310465d84f619722aac25504b204842aa466783ee01aa115c189050a08aa332c433067116de131825b0b6d198e13c822e8c6b18d4197466184ce164232fc26304ce17022aac1df00d5069e29e8554830705c40fb8183034d197613e806a8cb7148c29e85068cb3076432bc12100d519560fd81890351154629b851f8aa2147a329c311065d194605380ee8a43151c290464f8c5e130a26cc0d909b2157425a44fb80be0b54255854b09f5193611682310256034a325c383067119261b2844e8c8f0c5c1a645358c8614d2296c5470a59138625384e08c8b1474321c55d0ab5190629685470ac118fe23184388c7b1004209463b8ac213762a384dc8c730c6421c44d7894e135a31bc317069118d625284d482a7054c035453f8a7e10aa284c0570395129625285088a9f15442a746338a3a14a62ae85288c631394317c55d09b118b62a384e8892f000402f84930a9612aa24ac001092e1252315c3b909a618a629e852289d7129c27545458aa21412268c00105aa12542a284fc8943128426844cf8aa2133a313c24b038d18960a6814100d50b7616e80128c4705fc1e184270441) (ReplayFast.packedGroup 6 0xf941e7843906660cd4288873d8b6615be13385a88a23015c089856f0a221724308873d0bc91446288873f84ce17a239ec1f10d4d1446288873b84ce1712288c51104ce161214fc29f0993197402b8083038e0ba4184433b84ce1792175c1d905d50bbe103840f0ced0bae07e829085030a040d7800b000a19ac19d82eb066e0e24084853d00210bae0d782170016001416182ed05d60bbc26481c702be1964087824d08710a060d7800b000a19ac329857104a2118c140838900b603dc056833705660bb426481c702ca05c40f585230d96099c2d985910cc61314267851f0ab91b2e2c285eb0b520fa4365473986c20b3239ac5ed0e6312142f346bd85b21af2335c0fb08d60b6c33541a5813a13f40d2821c83f309fc0fc46c984f609422a8c4010aa11ad60ef81c48d3703ec087468b8a8a1a6a29ec4690a79195e0d681c48b0f11ac07d825487bf0f7c3644431822a05ec09cc431027115be0a6861889371a2c3414497842e0ebc0b886b4881f138429343c5887e103a14ac3a7048a091c12085eb0b66173c0b58443040e05fc1e2853109c2132c33b8295095d0fee07d856e85530aa424b4027857e009a053c009014d031600580c4846f0f5411b43f787ee0b641fd449785f6126a013c0270b0d0d0e220834286eb106c1ba43ff85fa0ffa01ac035092d188e2218622878f110c1e3439585f60e52053c23d014d031611e80c48ae3085c2b844ab8356195a11bc23f0955034e00580d2831308dc0c442cb83fe0b2a31bc23f0dfd11961338636830b11940c2471d807a1c7228ac4690a290a9e01f82a68adb044c086805901f20b820c9c603000e15b20b0c161032512662a384e109310d0e1a982c906220e9c15c83bb0a3a149424884f9094a0d0c169832f016a010404980ee8d9b06c412c451182fe14422b6c6030022003c17043ab84f2084411642cb82e61b3201cc03b0ada1cc401c41fb853a06a20d2c16907550626165818903f61cd401181a48e6f0f3c1e88435011e19360d5864c8e6b018c02782ca8e6708440c48285045905b60b683ed0ce11cc614e823288231c24208833681a7003406944ab8956113a397c0f9022104ae118812b04591cb619184388d3300ec01e823286770cec19c82eb058506ae01d803d046106a60d280230351034e1098698809307fc02481730355023604680d28e07114c1f487028e57147c3384729854607a438647278bc6122c30547258d42186201cc039007a06a2391c3e90ce1049621d86ce81a70494069472184260634118471f81da0084078471d87920a9a38dc21305591c662c686070e2f19cc2d74715879e0b3601f82cc8e27062c388453584d614d2047c215045a079c2408231011e1c441f0c3e108151a3610a868c8e2310d41d6822d0902102a255c18b07aa1bf41e68347086a08c21bac30f084212ac1ba451588c611ac28a420d83be078c0b14089864202241ba409582d6083404a821c876b0cbc21283b687570ed404b8313065d0ea61d483aa86bb03341ae86468abb0cdc19c82b3012615741dd470f81e6047c077470d829604fc035470b86b6113a384c31706b60ce2383c1a50352008c027449782f605e424b4511888602ec1ab82c90a220d0c2148425044a11dc1e245118886144428784e109ee089421383c48dc31b8423c47058abe147c1db47038daa10043704701815a0cfa37fc3d5089d1bce1f483bc8ba70fa437544fb8de6175c2ea848d0ba50ffe20183ff09f51bf61ea83d08183021406046958876100434a46fb82d60ef234bc43d08021a5a2e9c2670ba51abe26984a38946198a26cc4d90a3503461a7834d0d5e10dc09780d08df30d1c1e746f588b21bd2139c16b033107b613981ed0531010e02186a88def0c5c19b46f588b613ea379c4890ba91bc62b284e10a351bbe1d684388ddb02bc19d802501dd1bae0b586708c630a64318851a8ce70ae433946cb877a149c351c4cb033d19ce1ac8033813a00ca331c1f1033d18de13085d2836b0d6c31b409b83ba06d200cc09b0032037425b84cf0a8a087400e84fe89fb05bc10e4019802e006427e4653842e1b2a24ac21901f209520dac1610369103e103827104450b4615c83a706b2110416486a3092a140c2838529095a0f0420782d08a771864246853584ca17aa284c2110cc500ce0b58033084e109427ec635043900ce0b58032878f05fc33b83c708ef13dc26f441180560b0a140c53b05d6177211cc239050208b4117818f0ce5079623b8535082106461e783cb03ca064224ac3550ca508061008508862b0c5419743ab89fa0eac24a456985460344291450d8a1a15a2374c2f705fa10420b3c3ab02cd17de11085f70445025e1f583e7076a0b5424e8315012e0cba28ac5ff0022001c00784e289570e4423d427584ee09d4255416782ce0ee224dc36d065a0b9424d42b1855e0ac421c42e5865a0b94197449b893614541bc42a985520a94197436d86260db41964119822e046423d413b886204ea36dc26f0db51b9e12d85ea8dcb100421d84768dc70f9c1d483b8860f0c1c17a406980d2018410146e18a6a104a019c3bb0a4e149426b84a5043a10a427f4031806600c406d46858d0a134a36fc08701a504d609a859c8aa3154420946dd83c6064a36dc45d0da91b661e583cf03ca102a268c0990142134236bc2b90775)) (q (ReplayFast.packedGroup 6 0x2040e281650d6e013c30583e5026209b42d985eb03e21a0c29384eb0531014610b81af0382096412981270016001433580610666070c04086b7038a057c0ae8165009e182c1f2830d05e60424008838f07b612142d985eb03e218841a4861d070e0f4c2e7829105fe018c04e8051059a164434183610a3a03ac1cec62f016a0f121c3c3d3059a19cc322859086931544375430d842e06bc0e081c3010207140af815d02ca1adc00580050cd60184199804f0c160f940068113012602cc17f86450e590bfe2d985cf03b71a1434f41c1801600143358061066617ac0d781c30102071435b85b302ba013c006845108ce145433482f305d2070407b82ff0226024c05981db091e0d9c1d141db842e0e441ce86450b9e076c21f869f0ab611ea17fc1c3009e002c002866b00c20ccc04086b70b66182c18681490c310706002800d021e04440598149091d0206002800b0cd606bc0e1806106660f9410b80fd038202042d981ff01ee094412c86590a2a0b9e178810e810317ac0f5808083b709b413886690ca506662138419044102060d7821702d602040ed819908fe05dc29081630a720ebc30e82e70c7a18820edc16b09861314317851f0dd60ee430e83a50832058c0bb818d0a32173a040c16b035e085c1368653085a19a40b1827102ee173c139818d098a1cac30e4061809e002c0d781c3042e07240e3816502ba05c40f580fd070e182c2d985eb00c218740ed82e70c420bfc2e7808104da08b4120830d8ce616420bec5290c861a5437282c7069102060d781c3039205941d3804f0c16020428e86d68103070c0d781c902ca071c0f5800b000a19ac0b885b301fa17ac10b82e70c420bfc2e7843b080217cc2bb815f0a52190c25886d508fa05f422884590722094c18283e30cb201b4040801105c60e54309861906be0e141d142ff84e212ba173c46705cd076e30e81eb03b6103410182e78a86094c2e7826d095d080e2348467081501861c381c3035e07240b885b30016071c07e85eb009e182c0af815d042e19cc2c8806101020bfc186820305ce05241b381db03b2044c1e9865301260b3421784510cd219142e7843f04e21a7c266862f0c860f1417ac6b908f501861c381c3035e07240b885b300160014335804f0c1619cc2c882c5038e057410b806105ea00442b8853d030a196409382eb022609043228231073a03841d1861880c30e1c0e181af0016001433581c701fa0184329857108ce0e14247407d83b6102a030c387038606bc0e481710b66002c002866b009e182c3398591038e03f40af815d042e003432c81d90406018403e83e105d6119c12c810909020f34224844701e50f862a1864506460b341f083d28c9f19cc2c2438788c611c40d7800b0386071c07e8463039205c410b825303b20964093815f02ba013c002866b001a0e1c1c6801107c61204148843906461c64322c2410cf112be257864f0d8911fe0cc83b902ee0e940b140c188fe03022e9c0990939153e267854f0d3e11bc04983770225070e00580050cd6016c0e18570892f061c24b41ff80161adc0ff8666889b071c0e283e502ca0ee2225c501066b114c36a855f0a3e1c8a177c5e9052b171417785d2851717ac0f886a685031a7c2e6420d8b6a1c0c2d8404f835e085c005804f06c60a04219842f04a609640e18127051605c435b81ff041a01aa145c00b000a19ac0d78217009e0d8c140842f04a6070c2198383089a0cd4242828b042e06bc1298259024e002c1ce82950cb207641d1808100d50a560d78217038e07140ae8248851709b41b183d7090a113c246828b052a111613385b2852b0a5419dc2670c390a560f882670c42184c164816b0d2e0a5429886a30b210a7e22986d4851717ac2f685a90bd2114c36a86450ba5013e2268335042e06bc00580050cd6013c0568365050210cc217825304b2070c0938445044e071c0e283e502ca057414f844b051609fc358838900220cec2f386df04ce07c42d946df84ce1a9e2d985cf0d4e1872225c36504920f5c2278245091d089e093865903b201ac03e80eb01e6089c06a4445838606bc00586b7018a07fc14582ea809f002c002866b009e15c432981af04a210bc07b8281089611122b3c2670b9d14460f885ae8897148c2b3810308960a8a264c2670c31113618b835b0501013e0d7800b009e03f4222c335051318640c1c2670bcd014e1038546809f070c1368335042e06bc00580050cd6013c0c18053038e07140ae815f07ae0cec008838905da1324174806300c2020c386844d0872092418b82890c1e04c439e858d0b96179c05d844503e218c2226c217085e119c140833d05220d6c22686df0461132632e828b04920934087812102ad092621c81e104910cee23483db087209261e983170599070e0d7800b000a19ac10b805b00ae004432e828b076214f42348127060a0a4410681e703860f8a0c1c1af00160014335821702e21adc2f8805b00220ec429e820d0675013e0d7800b000a19ac12481710d6e17c402d804f0022060c29e833b824e01aa124c335035e092414fc54304f2123a14dc33b0c2509260028053066a06bc005829f04920a6c2644335801600143358463071611c4199c3f307e2004214fc70b059a113c0028053042e06bc005829f091e119c14580570be2071c0b2815d02be) (q (ReplayFast.packedGroup 6 0xa0c049809d039107e60ca843b03f2122430b41f9887a080c0ff82810dee12240fc4283883a1abc10e4281887a0a020ffc28306be07fa141c60f06c619cc3024203887a080c140c4890c1d080e21f82030912172a101c6730405083e12d84fa8407080c2448607062e1c24015801304260ebc21c8463041b096c2ea42038912181c3848265015216720ffc35b03f319cc30341eb8c320d7c3094195832a1224132859f070607a6339860a832b065406b861904ca16741c5871883c309942ce41db88c611c20e4c6130e12182a0e1c211046106ce15c84fe835f0f541238648833b08fc22741998422094a0c2c6330d11046e2fd8489091a17fc13385e0821312741f582d481bf083c05b8224801b037c35080df001a046c084417187020fea08dc489023612242fd411b80c2046c0b6c4010b7a01a60f780688213037c0b68061021105b624186028237098c2df410981be120c13185c281bf037c072c1090bd5037e2ff806101c901a61f684130a6e147c0b6400d875e125c0c383d505060f3406f800d047e01a42e082630bd501a61d7821708c610e42418463042e01a2006c0df075e061c1ea83cf079a0a0c10b800d0236118c22784390e720d14241864d00d30784034415d8e160b32095c12b0e6601aa0acc35f0599046e06f85eb092e039613185c081bf090c1d7818707aa0f3c1e68217090e113c39c80df068a10e4234820300fa018c38340df875e061c38a4069875e085c217847106e20e3400881b30a7a0f8c203825301ee0a42030c0610009006e08d80d8800b01440d780690a86070c00d854b05b21024072800503fe037a07ac3d7089d037e236873d03d6099c07a4005801606bc0e1801b00d2056413682d90a8610240728051009e085c0e282f302ba08b411a81e9000a044c3128182800b001400680df016505660e181af00d2152c0ff854300360b64028840901ca05c40b281c502d605620b8c26702e1039613c80e482e3112c2f4406980360b64028804f001606bc0e1821700d203f40fc86b7038e071417983e502ca1024072826d0cba052c089809303b605c434f84cd09a618bc31486c5033903960d781c3001603f40e2815d0036071c17482f3009e0014006872903d2150438680830226039405941718b6a16ac2d885a508a610ec1d38671040e147429385210a7e135c2a9846f064e1a72034c01b00a2002c0d781c300d206140cc8659041a05c40ff81c901ee0b9a106c05100d215ba0ccc6b70add0616034805108da06bc0e1825101ee07fc39e415983d60832034c16b035e070c0288069038e0f9413385e90b8a0bbc33883a702fe110c136851d0ca614a423383c3080217b2034c05103d601a43298467033203d62f485ed07d20d22034c26d02b1006e028800b000a19ac0d781c3002215c41d8846904da006c0e383e301fa076403480f5081a150c0acc26705dd03d600d81af0016001433580110a7a03dc051818480d306bc00580050cd6004429e80f70386006c0e380fd03fe03d200dc1c3035e002c002866b002214f407b81ff0ae209b402882170332006c2d480fd03f201a40e285b50b62059419a401b82d6066400580050cd615c41368051035e006c03085e90896150c14a401b80160014335801107ca070c0d7857104da0f64028804f042e056407e81f900d209e400d865c83b7173419a85d08037052c036801b0ce206761de82b90c11006e29384d70a3a06742e6861f0502114c00d419d8c8618bc362829f0ba10666133805082c7151428f83b482bf01141ac819d0976036a030c15f02d60144133815f035e070c0b181eb00c207120b1c1af00d2057c02883e9009e178c1d7821700c2058c0bb849b04e501860ae806082bf01a424b80f58ade0142051c49700a201a42b78217035e0ebc0c6816300c30184034c48d00d1006e05182070126044c1bb81c502ca071c1f2846f0a9e154c26d85370abe148437486f3089a0a9400d8419033217dc1118593010a11ec08e80348147081c049810b01ea044c1bb81c502ca071c1f2810101ae11bc2a785530aae136c29b85210dd21bcc22682a50036106421281990a1a088c04280a3093a00d415d811d06de0b52034c0690016013c002800d035e070c07e81c50cd60144236815f022602cc1cc849702ca071c1f281da858b0c2404141db812616bc30381db0b95057e179838e80d3125c027814f028e1c62030c1c3009e01440b2815f00c20b141f28069090a060a034c06904ce178c2f685c508a61a0c293852109ae154c34f846f01260ddc3378112858b06bc10b8543010201a41208645045a0b34142865507a501a6133864f0bc50186027800b035e070c02881c701fa01840d7854302ca057c0e381eb02e211b410b806900fa0f4c166864504ce178c15c86ca80d3150c1f48469097e0f8c13683fd0a02104c22985370dc2147c360406182e206bc0e181c7001603f40348061030b06bc0e181c70016001433580110ae206141754061835e002c0e181c701fa07ac027800502ca01440ac82e300c20fa420f845708aa0ee4293826709ae178c2b585df0bb61714268869e83830ddc25e4061858a0fa413385e30d0614842a9853908de10541bb830680a3002c002866b00c20ccc0288109891a1862040c23b0755014610b81af03820144129800b000a19ac03083330386) (ReplayFast.packedGroup 6 0x384200810b0d7e03ec287832309ee10e41d283c083bb08440e186dd045d05861088253045a07740b0432b827a042a182c06f02710ac6142823303ba094a14ac00901f21b0c03542398702043203bc28708c601ac023807704720ac203ec3cf07a20eb403e424d86c2093412ec1e10bcd09361b285e709920546120825b09f608440d5826302a216f20cec0f7042206ac171806b049a063c116415d81c605720a8c463042201841718151014a06720a8c057028a018423186b102160e041c680f906460ac40a880068477029405584e2847303e40854215822600bc1c682c082bb0514177415188c21bba097c0cf042a1a32051c0f9012102061f981ca8023001c008829480730b3c0ae401f803e00e42468487014602041c7833b07320caa040c01f091a121c24580390146020430c826109f6186c2c6843f0b9603342844081890e122c11d803904ba04bc130826909f60204108803d047205441828237087a16ea11dc621087a184a051c2450476028a14ac00f0601007e14a8731003d0a5600f8267066507fe1c58700833b02ac158406380c6055200fc01f033a07fc244819483ff0a540ce843f03fd0d7624485ce86571ab421d843f0b990a562f6843f0b89067630d843f0b9504be355843f087a1722051c593087e160200fc01f0072028c2c285ed087610f42f485e506c218da051c0a3025e0a54078c3670c6e033411f819d054e1a1c1a78437073e19140d080f0852b0d9c31b833a814708fc01c80a3025e0d840f3c0cd01a206740c4c3d5054d04be01c80a3071e04bc14a820e825f00e431b838e814708fc19d83d50316097431b8739079e0f4421a822d03ce1c4a00fc01f06560624097836706ba17b421d843d0bd2179406681fb0336080c051814901da1c7c1c3c0a505f10d7600f832b031204bc1b3819503f6066c1018267087a05240308613019a03b438f80a509c50626195803903110cae244801e84bb164c21e858a842b0f24068412f807204ba0c4c241025d007e00f848e825f19842c2401f870e00e400f838f06760d8407a401f870e0e8c1ae83ab06560d84066844f01a200fc1e486450466070c21b821509f606241a580ab04b6097409780ed01de16e414782ff0046007c35a43ab887a186a195c41b0832107430285ad0bca0994131825b02d6166c2dd84fb08c608440d582e3028a0eac1a882b90776149c29284d7094a0874195809306ee1ac21d5c16b0bca07c420c841d05720eec29384d70996152410e435d86ca113c1e6843d0756033418b835d0dda0f2410a8644879b15ec2f6845f04ca098c12d85a10b8617641dec0ad07161ac417143ab8bca0994131825b0b3616ec27d80ad07161ac4231821103560b8a1d1c0390b190e661b080cd054e034219dc33b087610f4308438f8b2610ec2c74387807209042c6412b862e04aa0c4c18904ca096c2cb43718bc6099c30541a9886a062c1e781a90429047e0868111023e01e40ab4215842a1c6a1b7c00f000e004400941f9871207e21a6c03b007e0d321b4c6890cb606ca1a3c1b30c0d0d161b4873486770d1430f403980720cec1a38369891a0d26243861a868f099c39a43458882185219dc039066b0ccc34786208667120c242861883670d640d943278432004a095c38b08e200ac19b83f30585046e08d812a80c3046c030400582360012051c11b0145089e08d822685d7046c175405182360142027c11b009d034608d80d0861b046c3864239823608e2003c11b000d003e08d800e8613046c25440a78236029a183c11b0a45031608d80c481fb046c07e401182360042182c11b07310bfe08d865885df046c25541438236050a173c11b0aa90b8e08d8304857f046c32e406b823601aa152c11b0c490a7e39f861c85031cec2e7425f8d1e065211bc5c304d21882109c05b038a0bcc01481128407197c2f582690b7107ee27d84650dcd07a613381e90b6507e605882bf067d066e29a859f04ce16620cac5010c41062612f859882bb046c25f84a9000e0ac2015c33700560ce201cc039087e066c21e85c906be172a01cc43b0072066c21e861106be185a01cc19b032a10f406b803906be05642d6823f07aa062c39b40398406062c1ea823f02ba066c23980d7050208dc14a84fb04b600e40c5868d091e0624388840b079e07e41a38213046607ec16e4281887a184c13385e501020a02101c11b02ba065421e85ad0b66099c135826104d216a42ca85a70b4608ec108808104f206ac0c7870d0ad105760cd82030916057414a84fb04b6179a14ac18b047e08dc1ea82110e661c4c0fc415d8336080c11f83d501ae062c1b4835b02ba1cda0cdc43f03360a5424681ff0b890a5621f85cb033710ec0cd829509121874246843b0e7d0a5621d86170337066c31b8203832a16ba0ffc4890acd07062f484890675066e24681950912066c1ea873c83370674244873c832b06540ff82950832105c0e04195887a06540ff8295040610fc0cd85c88407106420b85e5038305ac10183e901260ee40e08708852b0654141c283091a1c92141c66d0bd5097e12f84fa833701140cd41ff83fe10fc33985c7032a0114393819b82d610641f483b904c2149c27d84cb03360202140c26109f5080e20c841d02d60fa4315821c83ff065433985e283f31be4118419584ce10f40ca81f902d6)))) (q (q (ReplayFast.packedGroup 6 0xdd41a3409f8a8a01e41968165061e10840a9847b06de0e440b8403988c602040308211097e095407d8038810b05dc3674081871a0fcc238401188c611c41f983f1002203ec03d811100ae06fc0ab812104a101e6267868a80d30ffc23c403f88fa00f62108459055100d61ea83af013d003630d85e7099200342f3803f006a0d9412381af00d2185c30782630b7a1a5c132852d0b3a158401e86db0ba900362f3820d007e00d403c846d0aea179c13282630b3a16f400680850102004a03cc03f0bce00d412d85d50bce099413180790b3a02142de407988da0994131825b0b3a16f42ea805100f2004a034c069062e06d4323812d06060b5c1be841080f302ac03c80e3014902060b98080814b02ac05240c982b60602050c0a1057a18d40604079809605cc03c40c1814213f2052c173009601640178003014a01e205fc09906290296073813d058207dc349409f830e0f3a040c247009602ac02c870f01e600bc0a2806b03ee0204160407f83ee195a01ac5e7099200d401f807f0bce098c2de825b04ca175401e859c806b00d4144404384e2029201ac09f0c1e11b42f385af007e172c13885ef0bf201fc10382630b7a144412d82650baa16740288085002600540608131053218c427284e9017e18bc26380430069030602c846d00a20cec085811301aa03ec1c680eb06de008c0a9409f8c0e179c01f807f08da16bc2e582710aea05ac13185bd0192185c288825b04ca17542ce846300a2027c19d801300b205540ae8131019a042c089839101f60e34070836f086a030412783f10572136c26e83e30a3e15841fe83bb083e11e20aec2710532139427381270a3e107c36b415588da014404f801300b20cec23185cb04e215d421b831d01c204c40a2829905ce139c083851f08e20f9434140e188c615d4085811301ee0e341b783f10362071c1758252814b0384052415187d211bc0d386fa824f18bc32182f50a35013e0278437085e0c6418d82af04a607e40d8800680c715e402780ad086610dc217831906360abc0fc8059000e06c41298259024e089c3138291038a0f940f1816504920a2a01ec1ff08c60e2c23882ed007a0c6403183f1059d04be17683f880c700f4031804f010a0c6415783f307e2001a094c2170c7d03d626d855f0a36146423c80b502ee0ff436340c981c20322077c3ff0dea11e2074c47d08f6116c1ff40e181c203a4211867681d3100436a80e10c82188a070c4dd0ac2137c27b817f02ba1b52052c271080211f42b2856309c213dc1b9408588c6029410c80f9092a09640d881ad010a042c086805b0702003a068c21901f21b3400740cd80b2118c089810b071a0e0409480f7000e0fc40d883ad038e0f8c17583fd04a611f431d80c081931b1420084dd0ac211f2060c205086e1aec111409f814a027a03fc25d06ca00fc2f383610c1e1ce406b86070b9616bc13885730bf2040403f82630c2e16f4288816b0572096c2ea8061088e06441d283bb0a3a149c31784eb0996146c28c82990d5202fc0bd8304817b0f2c1e883a502ee0edc2078518814702ac1c3409f8432032403b408582420a4203fc20704e20b2420083c680f703ec11c40358442088c05e803480f3016410a4077863e028a033c1cd00d500fe01f861a809b090407a403f8bce038401f8637047a00ec10f85ef0ae6185c03b860f00ce010402680790c0e19240d086970a5a158436d85d50422046a03cc2c901ae0c441a982b906860b4c0b4816f09e613d424885450d7e0d04197811d010a0302033c0e1007e18dc03b860f047a185c01d8067091e1a5c0b6852d0ac21b6c2ea80c500f601e400980c70ca101e6057870f00f101ee23183bc80cf181c31b80770c1e185c1a982090126019c04f859c80f310041d380af02e603cc0aa807f00f20b2c0178177056612c4295851f076e0f940e54077847a079a034c189089d019e2ba823d0e1e03cc0a2825b00d61ccc2ea4065880201a201ec0ad0d4900ee01d803d00ca019c34c81c3051d00fe24785e701c200fc03b825b0baa033403d81e0819b09940a8859c80ef0904132859d04b6098c2ea85bd00ee001419d403f8bce0904070844f01a200fc153407b848208440d58463015a0e2c0ff8505067219940ed807b06320bb412482c304520f7c0034063815a093201fc24101c2033409780d1055a00fc38e871f0466070c031812101560a3c077802301d1034612080cd01a101de108846300c2141418581ab02c201ac0a2807701e50ab606680d10e420ab2076c0f7065501ee10880ef01da0ac403d806a851b033407780ed00f60bba126c38b0bba11c2074c2ff03be0a142db80590389038630d824d0c2e0d8430783650c0e0d440708093041103861b28607049a185c07483610c1e0d44070859d013e082618886970a560ae414640e986c2183c16483650c0e0d4405a86bf0a1e13dc34b40e181c20d9430383610c1e0c44126861701d2175422e820904570e9c34b84f70855018e0908063051d03a611e80e9042208ac1998287035601aa19dc0ab067504f6074813c86770294009413d827a01aa199c2110cf90c8e15784ec81d301340a280e882bb107c23a83c281c3179c126861b0992083c231821108da185c1b0860f05920d9430382410aea0d4413282630b3a16f40ae805105c6077402b80b5018e) (ReplayFast.packedGroup 6 0x13ec2448203033602b41c1864b0e12018a023c01f08e60a4c00684890c3a096c2eb8203008e066a021c2930022099c026801f08e600340218097891216ca021c04306b901361df8473052600fc0264091809602bc079408f8022007c000829308e6003413384890c1500fe1b3801f001900461338591003e00042c4803f04b6160c244801f00021624149826304ca15fc2be8061011e004201fc38b007d023e05480b1060102261c4837f001d021607c824b016600a42f84079803e000203ac21100e9010e21d804280ef007c09340758356046a038c0610ad901a6231825480cf007c28d405d803e146201ec6d5074e1c1200ec51f0ce900060338489000100161ee83b280030a4c0fd800100ce11cc02e80d704ce15dc2f985fd00ea001430e801d0b9e00f420f842108b2116c103809d06b20ae40d980a10a06142c283862f09ae18a4111821d076e02dc0b48108807b00041ea8067040e02742fe85f30aee0d6415c807108f211ec1fe8391007a01a403b84db01ea151c3094077899e15140d2406982b207ac1e58311074a126201ec0bd02b20b340b180f4803b08fc034400580ea17f42f985770002100403285c1000a173c00e803d00e211f201ec421077e0e4401e81eb0c260a9c0d9834f073a140a01ec207013a0d542a3826509b6151401e401d8bfa17cc2bb80710da9001620083bf013a15e42fe85f30aee08fc1ac82d103d6184c29d859f000a01c436a847d08a20e4401e82e3003a140c2718529010a0b2a038c2b906b202742b2855f09ae151428f81b300e20ed203ac5fd0be615dc000826d04e2173c11f8211045a05dc0c5861d0d9e14c429584d70a8a147c1ac81b30d1201c621481a480bb000402e82470cc1017600080670526099c2c883670dfe187403285c103360146002823b029203cc025808909c501061a986808003019c2448000807f09942be400184ce16cc33982670b6617f42f98577007e019c149859106ce023c132865f033607ec0a480510476011c2e7820703e201e403a83eb07ce000422d82d500ba09cc3548179008203ac05a851b09b6133c34f80c10ba5017610384c3098a18bc26785190d3e03040bc85d2800301d41f581f1053205ac103807700ba01c435484c3098a18bc32184cf0a3e146428d847b0d3e03041948179013214fc00083a909660e4c061407989ca13a431784c70a36095c354407582d607c414c807500ee107c1dc851d0c5e1464218851a80ef081c368813902320454378407583e20a6403880750bea1aa2023c051047605241b38579048201dc0798079070a138c28a804705c5023e1b3857904da09bc13884fb0b9e0904108822d045e063c0c680cb018e050c271806b008e03cc13280ab0b3d022607c8079021900fe133803f0b66187402185cf0482164419281e880f30dec1c2800f81a211a4007403f888a00fc149829f0526010c140403f888a0a4c14f807903e2100412d84fb0422099c04e8359008a022408082630b8201440ee80b502be036c0bb84b5096e08b4321854504da00fc36a40898526066a03ec2650b3d01e6222829300ce099c2c8861d06ce05ac12d84fb042201e41468343053501e603285c10526066c030823a80ef1ac40ce810c80d3062c1ea863706be056437e807d011e06a4326406788e60c941498016806703e408f872f0122016c217832101a1007618f80cf069500661f783fe802f179c2478607002e09b4138826f0b9613ec13282630b3a00e42de4017801a1634132826304b616f427d801709ce136c29584b70abe0d642ce8463010215d401985cb040e0f1405b80b9003204c409b801d070203ec06a809f08e1007623180610aea17bc2fc836f01a2007416e85af002a17da00cc20708c602742b985ef0bf207b414c851103ea00741b5838101f60dd407782e50032101428584d70d39007623180610aea0dbc068801d02e60b72019c59d08c60204030809d0aea15cc2f7846d04220b8c0368057019a04c409980d506de034400e83d905ba059400a81730b5e00cc15d80e900ce135425282a906da10840344067843a0254211820b08f2100c0d14017801a16341ac8016803b118c030857506de03440a9805905b9005e2a284cf04c616f4132859d04b613ec2318081001a163404e85750bde17e403c85cb040e1a7403b85650ac613ac25384e10a26151c1e282210c1e02dc05c815b002e04c409b8297003a0ddc23883f106de05bc06a831d07f6068c02b839700cd00762b985ef0bf20cb41988313003a068c20180970825005e0f6829901ba07d400b849e80ef02742a2859d08c602042ba85730bde01dc26c8131026e04cc044837708e20fc41b780fb01aa027e02c81bf01fd022604e832d066210841898479056a0ffa03bc09d099e1a742a2859d08c602042b985ef08da02d405d80b70c1e01dc1bb847107e20dbc0b4836b01f60dd4172837902de127428b40778a8a118c030832d013e108402c847b00260e4410c80d100ee0e04044407984c616f4132859d04b613ec2318081001a163404e857504220b8c02b80a50aca158c27584a709ee033409880d506de0fc40a981db02ca0ddc03c40d587021a6a066c29901b2144405a823f046205dc0c586cf0c2d029613185bd04ca16742ba825b09f6118c17180570a8a020404e809f06ee11c41f8836f01f6)) (q (ReplayFast.packedGroup 6 0x22024c3830011011e0a48008808b053400440438742002201fc367001100ee2468008804b0d7c004401d86c6002200cc14f0011005e2428008802b005400f82670bbe0fa400b82fb05fa0bdc22981e4802f121c30040158bfa004e244800880230184027802a8013021c2f38019008e01b4022846d04d609842ce85d500c20134008808d010a002403f81750026005c00e80428013023401c813f00f600fc00481ad0a5e00ec19e4011810e179c1a4806d008a09842ea826b0b3a018400c80890026021c2f380110362009402c81c5004611a402485cb002a0ddc02385af07d201342fc85ef0ae6114c237854d0ab2154c31784d7099614840b380790b1a09140a380ed0a6501e6103816b003e02540cf849303e609d42fb4019808a060c00c834880d300940e2401d827e01ec03486568033022c2ea860700da01e42f380930122023c2ce8019003a025c01f82a2812f06e4012401d8116175430380790bce023c036859d00c20244023801d00d2009415080f70376042c19d809681230114048860700f2179c04585d500da02640de80248133022c2ea860700f2179c08080930032011c151866f012f1c5c2c6401980da0a7400c401780da016c00b40938c0e01e42f382450b1a011c38b401d80da072c33d805900fe005e036806100b2015c009801700390246135859c808f011c2ce808f84d60112023c06d010e179c0fe810101161754023824300320a8a023c06d00c201ec00d80f9020a011c009404381f2010a045c2610089021e133804480db011413485bc8033167400b814b04fa09ec0308057010a006408582950496004c2f882f300460b1200cc08506ee1674030804504fe186c00b806d04f2172c136846d067601342c686070d7a006410082f107e900661038093008a114c21f85ef0ae60594014821d0026133426a84a1010e022c3178643094a154c11185470d6611e4237811d0c1e0e4400c834b06a20db2042c59d002e015c030814b022600d419d804d010902360128069037603dc01a4081802e095203fc217064d011619a80010e49000e0018044807f000c01f4035800600d200dc003003500ae001802a809f000c027407b80060c32035c00305b501a6001830680a7000c1574025800603f200bc003057d002e001806a8013000c058802d004a0fdc18380168007002c001800900a6004a028c69100a1019624b805080c7062c028405f87aa014202ac3cf00a1014e00580030012123417c8001090a0b82028c617091a0702024c2790331011e0b9807e808b040c00d40438112043201fc30d003606b408281c6807710bc129403980b2018a01ac01b021d00ce1f483b6805f07ec101806101460184089810d00b203e417c400581760274103801f0a06142c317849109ae129c02982250d7e087406d80d9000a074c037805f059213040cb80c8804f1224241803f0bd900762c3830880370c340d686c8802f0164017802703620712008c38906fe0dba006c29304bd001e00082670669001608b801a8003000400b800509120d6c028820e800b005c008804300020034023820f059a001401a83d508c611cc132859d04c60e2c02685bd08e202041f886d906de10cc1fd807b02460e6a002c0050b96183c05d861700ce11dc34b400588c6035c2398293047e1ccc108803b01a600cc132859d071600e42388287088e0f94002806b005618e418d82af016207e402a8113067e001c09882b307e216f40f78299003a139a019c0d7047e034c23982930076084423182930c2e01942de82650b3a0e2c171804d009200cc1914017802e0002008c0110002011c107804506b6014602881e0808b01e4303401180860004006820f002e122400884630b5e007c0f88045011a0e2c23883e500d204cc09b860f0ae617bc0b586a90986131426386430a3e14e437d86e308260adc201839501d101a602281f100d1023602281f1026a01a614c862d09d212e410d80dc80870004006826f008613ea023c4890001010e021801706b6011c028c317069a118c1c5812b005611c437b8129076204ba00bc4730526007c2448016808709c413680d708e6007c1498489002e010c023c265008d010e2e580398072010a023c4890b39010e1088463071601a42388253011a0f7c04d8234807f007c00b400180020a4c239848e8003099c00080510b66083c1b1829304ca167c1c185790406010c030803f0636138c058817300b2011c089407d82ee0492028c267000211cc1498051091d00ae015833880a305ac006836300a2184c18b866304ca13142cf84cf0a3e0e0c2ae405186c600340b5857904ca167c32f8051041e01f42e782070a8e128c26f407d870615e40218061050e0a1401f82a500d60c6c02b84e300c702c4089405184da09bc27d8043809e010a026c0a90162004a023c11105fe19fa021c061007f0e0c325802b866e00ac05482aa80230d5c30740018526007c0008370801b099c008808f003e11cc149800d007e010c0d784890c3a011c2e78207003e11cc149800d04c6170403e81af048e0c94056838300a2192c0e484fb061e11741154047803e11cc149800d035e091c078803b0912184c30e869700ca14b42e085610db613ec39980c50286029c04884e2808700440478267003e11cc149800d0086011c04b8293003e11cc006803f04b6) (q (ReplayFast.packedGroup 5 0x52002c0010ce616a2000c32500020fa400740018ad6003400082470b0a00142f282b9013a0d6410385db00321a7406081690012147429284f9094a06cc05f830f0842127424984f1004a0d1403b817d00f200dc0394009801a00041238585013a0ae41ac80190d3a05a410380c10ad6001400f85db076a140c28585070c5e129c2568513068a002c008802900e601b403382770011004616382b90d120edc02f8037074a13bc02a849302ee037a000c0010b0a005c1d3801105720c940128345004e17ac1f4803308a60da428e830f02f9005e008805f004a113a008c00d0ad617940028010801b1714006801180021612006c2b9013a00342f282cd00820b44283805f00c618a40098055004617aa006c23f064a0d14008826d004e0ae42f5826907d2114c01e806303f601d4346804f001900461a2823f00de17ac1f481fb042201440c28020801f009c2f5400d80860be2005c325004e09ac2f540098062002a001c04d0011000600b800d064a000c000802700060004072803b00060034008801b08a600fc000819b008e003c01780ab06ee03cc02582b902a216a200dc4530002091c12285a9002b09ac0298047005e0ddc15c8150802309a4001800101c90036006800300020a0a006c46d0006000401d85e300ae0124023802e801307ec0cd8049008a00440158015016200d401c833f001200b400d4003801a1b4c0018620805300a420981cf03a2017202bc46d0335014e01d859900021684241819a800b0d5c188800480470e94019401b83be0764011400f801e006a027c065003500e601c801a809b06dc101404580c2006a021c2cb003500d602c801a805307540eb805c8047071400d400388da000c0ca401180360124008400f808e07ec0178061009e013400782f880130024022402180a201f41164005800a06ca00dc0170076170c00085b88033135426984a50c520ed200ac31b00a5002e06c801501b5000e236826104d608dc2ec85a100c2000c16c82df0362003c170805900d200a4011800b0032006c2c982450085006e005801b0092183200dc06100060b6416f800f05c206c402c806902e619cc2da4019820e006a005c06100060b6416f800f05c206c402c806900520062001c07f011a01c4001800b032611ac07d803500ae016403580808017018402d810f01f203dc1708029042600840e581ad05d2020c005407180fe006600c807080ff013c0268192808b01140054043808603ca03dc5e300021834241837080df0c94013401580de01ea002c015000901ee00a813a80f3005413a406d802a127a013c48b004d00260a08008809f0dec004404d870a) (ReplayFast.packedGroup 1 0x76001c00280130002000c03d40058002007403d4001800a161400085a9064a009c1a285eb08a6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2106016 : (runProg 5 (evenMask 217) (s2106016,get4 s2106016 0) p2106016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2106016 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,(R u56 Z2811 56),Z4130⟩,⟨(R u71 Z370 71),Z1584,(R u128 Z3246 128),(R u71 Z370 71)⟩,⟨Z652,(R u101 (R u71 Z1997 71) 101),Z3670,Z652⟩,⟨Z940,Z2365,Z3943,Z940⟩⟩,⟨⟨(R u65 Z63 65),(R Z1363 u28 28),(R u57 Z2924 57),Z4167⟩,⟨(R u26 Z460 26),(R u128 Z1652 128),Z3333,(R u26 Z460 26)⟩,⟨(R u71 Z739 71),(R u121 Z2109 121),Z3778,(R u71 Z739 71)⟩,⟨Z1006,(R u128 Z2473 128),Z3979,Z1006⟩⟩,⟨⟨Z141,(R u124 Z1430 124),(R u57 Z3013 57),Z141⟩,⟨Z514,(R (R Z1759 u100 100) u114 114),Z3505,Z514⟩,⟨Z788,Z2191,Z3839,Z788⟩,⟨Z1115,(R Z2615 u52 52),Z4015,Z1115⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R u26 Z1507 26) 30),(R u121 Z3136 121),(R u71 Z320 71)⟩,⟨Z576,(R u101 (R Z1904 u69 69) 101),Z3579,Z576⟩,⟨(R u65 Z849 65),(R u124 Z2259 124),Z3883,(R u65 Z849 65)⟩,⟨(R u71 Z1171 71),(R u101 Z2740 101),Z4069,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 (R u26 Z1242 26) 57),(R Z2853 u120 120),Z4135⟩,⟨(R u65 Z418 65),Z1592,(R u128 (R u124 Z3302 124) 128),(R u65 Z418 65)⟩,⟨Z685,(R (R Z2058 u100 100) u120 120),Z3713,Z685⟩,⟨Z948,Z2373,Z3951,Z948⟩⟩,⟨⟨(R u65 Z69 65),Z1384,(R u57 Z2928 57),(R u65 Z69 65)⟩,⟨Z473,(R u37 (R u1 Z1677 1) 37),Z3382,Z473⟩,⟨(R u71 Z746 71),Z2126,Z3784,(R u71 Z746 71)⟩,⟨Z1021,(R u57 (R u50 Z2493 50) 57),Z3984,Z1021⟩⟩,⟨⟨Z179,(R Z1441 u90 90),(R u128 (R u124 Z3096 124) 128),Z179⟩,⟨Z523,(R u36 Z1773 36),Z3512,Z523⟩,⟨Z797,(R Z2217 u123 123),Z3866,Z797⟩,⟨(R Z1127 u94 94),Z2630,Z4042,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 (R u26 Z1518 26) 30),(R u121 Z3149 121),(R u71 Z330 71)⟩,⟨Z593,(R u101 Z1934 101),Z3616,Z593⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z2271 u100 100),Z3905,(R u50 (R u26 Z873 26) 50)⟩,⟨Z1177,(R u56 (R u50 Z2764 50) 56),Z4074,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1274 121),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4142⟩,⟨Z436,Z1604,Z3317,Z436⟩,⟨(R Z703 u94 94),(R u57 Z2067 57),Z3724,(R Z703 u94 94)⟩,⟨Z964,Z2382,Z3958,Z964⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1391 u123 123),(R u121 Z2941 121),(R u7 (R u1 Z89 1) 7)⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),Z3424,Z484⟩,⟨Z758,(R Z2143 u58 58),Z3792,Z758⟩,⟨Z1058,(R u121 Z2532 121),Z3994,Z1058⟩⟩,⟨⟨(R Z190 u100 100),(R Z1494 u94 94),Z3105,(R Z190 u100 100)⟩,⟨Z538,(R (R u36 Z1839 36) u52 52),Z3566,Z538⟩,⟨Z801,Z2223,Z3875,Z801⟩,⟨(R u7 Z1137 7),(R Z2645 u123 123),Z4049,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1560,(R (R Z3209 u94 94) u122 122),(R u7 Z340 7)⟩,⟨Z597,(R u101 Z1939 101),Z3651,Z597⟩,⟨Z891,(R u101 Z2307 101),Z3920,Z891⟩,⟨(R u56 Z1200 56),Z2788,(R Z4090 u48 48),(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1280 121),(R u57 Z2920 57),(R Z4151 u48 48)⟩,⟨(R u26 Z450 26),(R (R Z1631 u28 28) u64 64),Z3323,(R u26 Z450 26)⟩,⟨(R u7 Z714 7),(R u121 Z2096 121),Z3756,(R u7 Z714 7)⟩,⟨(R (R Z992 u28 28) u52 52),Z2432,Z3965,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1426,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u71 (R u65 Z115 65) 71)⟩,⟨Z499,(R u50 (R u36 Z1726 36) 50),Z3434,Z499⟩,⟨(R Z780 u48 48),(R Z2166 u122 122),Z3828,(R Z780 u48 48)⟩,⟨Z1103,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4002,Z1103⟩⟩,⟨⟨Z290,(R Z1498 u94 94),(R u57 Z3116 57),Z290⟩,⟨(R Z569 u28 28),(R u101 Z1892 101),Z3572,(R Z569 u28 28)⟩,⟨Z811,(R u36 Z2238 36),Z3879,Z811⟩,⟨(R u71 Z1163 71),Z2700,Z4064,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1580,(R Z3233 u64 64),(R u71 Z362 71)⟩,⟨Z631,(R u37 (R u7 Z1971 7) 37),Z3658,Z631⟩,⟨Z919,(R Z2353 u48 48),Z3936,Z919⟩,⟨Z1210,(R (R Z2802 u114 114) u120 120),(R Z4118 u48 48),Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1233 u120 120),(R u56 Z2815 56),Z4131⟩,⟨Z386,Z1585,(R u128 (R u124 Z3291 124) 128),Z386⟩,⟨Z679,(R u101 (R u71 Z1999 71) 101),Z3707,Z679⟩,⟨Z944,Z2368,Z3944,Z944⟩⟩,⟨⟨(R u65 Z64 65),(R Z1364 u28 28),(R u57 Z2925 57),(R u65 Z64 65)⟩,⟨Z462,(R Z1653 u94 94),Z3335,Z462⟩,⟨(R u71 Z740 71),Z2112,Z3780,(R u71 Z740 71)⟩,⟨Z1017,Z2483,Z3980,Z1017⟩⟩,⟨⟨(R u36 Z160 36),(R u124 Z1438 124),(R u57 Z3014 57),(R u36 Z160 36)⟩,⟨Z515,(R (R Z1761 u100 100) u114 114),Z3508,Z515⟩,⟨Z791,Z2194,Z3841,Z791⟩,⟨Z1121,(R Z2616 u52 52),Z4016,Z1121⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u26 Z1511 26) 30),(R u121 Z3138 121),(R u71 Z321 71)⟩,⟨Z579,Z1905,Z3613,Z579⟩,⟨Z859,(R u124 Z2261 124),Z3884,Z859⟩,⟨(R u71 Z1172 71),Z2748,Z4070,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 (R u26 Z1244 26) 57),(R Z2856 u120 120),Z4138⟩,⟨(R u65 Z422 65),Z1594,(R u128 (R u124 Z3303 124) 128),(R u65 Z422 65)⟩,⟨(R Z699 u94 94),(R (R Z2060 u100 100) u120 120),Z3715,(R Z699 u94 94)⟩,⟨Z952,Z2374,Z3952,Z952⟩⟩,⟨⟨(R u65 Z70 65),Z1388,(R (R u57 Z2929 57) u58 58),(R u65 Z70 65)⟩,⟨Z477,(R u101 (R u65 Z1692 65) 101),Z3384,Z477⟩,⟨(R u71 Z748 71),(R Z2138 u58 58),Z3786,(R u71 Z748 71)⟩,⟨Z1022,(R u57 (R u50 Z2497 50) 57),Z3990,Z1022⟩⟩,⟨⟨Z181,Z1487,(R u128 (R u124 Z3097 124) 128),Z181⟩,⟨Z525,Z1791,Z3515,Z525⟩,⟨Z798,(R Z2219 u123 123),Z3868,Z798⟩,⟨(R Z1128 u94 94),(R Z2641 u123 123),(R Z4043 u48 48),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 (R u26 Z1519 26) 30),(R u121 Z3150 121),(R u71 (R Z333 u69 69) 71)⟩,⟨Z594,(R u101 Z1936 101),Z3619,Z594⟩,⟨(R u50 (R u26 Z879 26) 50),Z2276,Z3909,(R u50 (R u26 Z879 26) 50)⟩,⟨Z1182,(R u56 (R u50 Z2765 50) 56),Z4077,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1276 121),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4145⟩,⟨Z440,Z1606,Z3319,Z440⟩,⟨(R Z704 u94 94),(R u57 Z2070 57),Z3739,(R Z704 u94 94)⟩,⟨Z966,Z2394,Z3959,Z966⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1392 u123 123),(R u121 Z2942 121),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z490 u90 90),Z1712,Z3427,(R Z490 u90 90)⟩,⟨Z764,Z2144,Z3823,Z764⟩,⟨Z1067,(R Z2537 u114 114),Z3997,Z1067⟩⟩,⟨⟨(R Z191 u100 100),(R Z1495 u94 94),(R u57 Z3106 57),(R Z191 u100 100)⟩,⟨Z541,(R (R u36 Z1842 36) u52 52),Z3568,Z541⟩,⟨Z802,(R u36 Z2225 36),Z3876,Z802⟩,⟨(R u7 Z1146 7),(R Z2646 u123 123),Z4050,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1562,Z3211,(R u7 Z341 7)⟩,⟨Z598,(R u101 Z1940 101),Z3652,Z598⟩,⟨Z902,(R u101 Z2317 101),(R Z3925 u48 48),Z902⟩,⟨(R u56 Z1201 56),Z2799,Z4099,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u30 (R u26 Z1305 26) 30),(R u57 Z2921 57),(R Z4152 u48 48)⟩,⟨(R u26 Z454 26),Z1638,Z3324,(R u26 Z454 26)⟩,⟨(R u7 Z722 7),(R u121 Z2100 121),Z3763,(R u7 Z722 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z2433,Z3972,(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u124 Z1427 124),(R u57 Z3010 57),(R u71 (R u65 Z125 65) 71)⟩,⟨Z503,(R u50 Z1729 50),Z3436,Z503⟩,⟨(R Z782 u48 48),(R Z2167 u122 122),Z3829,(R Z782 u48 48)⟩,⟨Z1105,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4009,Z1105⟩⟩,⟨⟨Z293,(R u30 (R u26 Z1501 26) 30),(R u57 Z3117 57),Z293⟩,⟨(R Z570 u28 28),(R u101 Z1898 101),Z3574,(R Z570 u28 28)⟩,⟨(R u1 Z814 1),(R u124 Z2252 124),Z3880,(R u1 Z814 1)⟩,⟨(R u71 Z1165 71),(R u101 Z2729 101),Z4065,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1581,(R Z3234 u64 64),(R u71 Z365 71)⟩,⟨Z635,(R u37 (R u7 Z1973 7) 37),Z3663,Z635⟩,⟨Z922,Z2359,Z3938,Z922⟩,⟨Z1213,(R (R Z2805 u114 114) u120 120),(R Z4119 u48 48),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1235,Z2843,Z4132⟩,⟨(R u1 Z389 1),Z1590,(R u128 (R u124 Z3296 124) 128),(R u1 Z389 1)⟩,⟨Z680,(R u101 (R u71 Z2000 71) 101),Z3708,Z680⟩,⟨Z945,Z2370,Z3945,Z945⟩⟩,⟨⟨(R u65 Z65 65),(R Z1365 u28 28),(R u57 Z2926 57),(R u65 Z65 65)⟩,⟨Z467,(R u37 (R u1 Z1666 1) 37),Z3337,Z467⟩,⟨(R u71 Z742 71),Z2117,Z3782,(R u71 Z742 71)⟩,⟨Z1018,Z2488,Z3982,Z1018⟩⟩,⟨⟨(R u36 Z161 36),(R u124 Z1439 124),(R u57 Z3015 57),(R u36 Z161 36)⟩,⟨Z520,(R (R Z1762 u100 100) u114 114),Z3509,Z520⟩,⟨Z795,Z2198,Z3854,Z795⟩,⟨(R Z1123 u94 94),(R Z2618 u52 52),Z4035,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z327 71),(R u30 (R u26 Z1512 26) 30),(R u121 Z3142 121),(R u71 Z327 71)⟩,⟨Z586,(R u37 Z1910 37),Z3614,Z586⟩,⟨Z864,(R u124 Z2265 124),Z3886,Z864⟩,⟨(R u71 Z1174 71),Z2753,Z4071,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u26 Z1245 26) 57),(R Z2857 u120 120),Z4139⟩,⟨(R u65 Z424 65),Z1595,(R u128 (R u124 Z3309 124) 128),(R u65 Z424 65)⟩,⟨(R Z701 u94 94),(R (R Z2062 u100 100) u120 120),Z3716,(R Z701 u94 94)⟩,⟨Z958,Z2375,(R Z3953 u48 48),Z958⟩⟩,⟨⟨(R u65 Z71 65),(R Z1389 u123 123),(R u121 Z2939 121),(R u65 Z71 65)⟩,⟨Z479,(R u101 (R u65 Z1698 65) 101),Z3388,Z479⟩,⟨(R u71 Z749 71),(R Z2140 u58 58),Z3787,(R u71 Z749 71)⟩,⟨Z1051,(R u121 Z2525 121),Z3991,Z1051⟩⟩,⟨⟨Z184,Z1489,(R u124 Z3098 124),Z184⟩,⟨Z529,(R Z1813 u100 100),Z3563,Z529⟩,⟨Z799,(R Z2220 u123 123),Z3873,Z799⟩,⟨Z1129,(R Z2642 u123 123),Z4045,Z1129⟩⟩,⟨⟨Z334,Z1553,Z3158,Z334⟩,⟨Z595,(R u101 Z1937 101),Z3620,Z595⟩,⟨(R u50 (R u26 Z882 26) 50),(R u37 Z2278 37),Z3910,(R u50 (R u26 Z882 26) 50)⟩,⟨(R u56 Z1191 56),(R u56 (R u50 Z2766 50) 56),Z4078,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1277 121),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4146⟩,⟨(R u26 Z443 26),(R u30 Z1608 30),Z3321,(R u26 Z443 26)⟩,⟨(R u7 Z710 7),(R u57 Z2074 57),Z3746,(R u7 Z710 7)⟩,⟨Z970,Z2401,Z3960,Z970⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1393 u123 123),(R u121 Z2943 121),(R u7 (R u1 Z100 1) 7)⟩,⟨Z493,(R u36 Z1723 36),Z3432,Z493⟩,⟨Z770,Z2147,Z3826,Z770⟩,⟨(R Z1072 u69 69),(R u50 Z2560 50),Z3998,(R Z1072 u69 69)⟩⟩,⟨⟨Z284,(R Z1496 u94 94),(R u57 Z3110 57),Z284⟩,⟨Z545,(R u37 (R Z1888 u5 5) 37),Z3569,Z545⟩,⟨Z808,Z2227,Z3877,Z808⟩,⟨(R u7 Z1148 7),(R u124 Z2682 124),(R Z4058 u48 48),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1571,Z3225,(R u7 Z343 7)⟩,⟨Z599,Z1957,Z3653,Z599⟩,⟨(R (R Z914 u90 90) u114 114),Z2325,(R Z3926 u48 48),(R (R Z914 u90 90) u114 114)⟩,⟨(R u56 Z1202 56),(R (R Z2800 u114 114) u120 120),Z4100,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u57 Z2922 57),Z4160⟩,⟨(R u26 Z456 26),(R u128 Z1641 128),Z3327,(R u26 Z456 26)⟩,⟨(R u7 Z723 7),(R u121 Z2102 121),Z3775,(R u7 Z723 7)⟩,⟨(R (R Z995 u28 28) u52 52),Z2434,(R Z3973 u48 48),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,(R u57 Z3011 57),(R u71 (R u65 Z126 65) 71)⟩,⟨Z509,(R u50 Z1732 50),Z3439,Z509⟩,⟨Z785,(R Z2168 u122 122),Z3830,Z785⟩,⟨Z1106,(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z4010 u48 48),Z1106⟩⟩,⟨⟨(R u7 Z304 7),(R u30 (R u26 Z1505 26) 30),(R u57 Z3118 57),(R u7 Z304 7)⟩,⟨(R Z572 u28 28),(R u101 Z1899 101),Z3575,(R Z572 u28 28)⟩,⟨(R u65 Z840 65),Z2253,Z3881,(R u65 Z840 65)⟩,⟨(R u71 Z1167 71),(R u101 Z2732 101),Z4066,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1582,(R Z3235 u64 64),(R u71 Z366 71)⟩,⟨Z637,(R u37 (R u7 Z1974 7) 37),Z3665,Z637⟩,⟨Z924,Z2361,Z3939,Z924⟩,⟨Z1219,Z2806,Z4128,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 (R u26 Z1239 26) 57),Z2845,(R Z4133 u48 48)⟩,⟨(R u65 Z415 65),Z1591,(R u128 (R u124 Z3297 124) 128),(R u65 Z415 65)⟩,⟨Z682,Z2011,Z3712,Z682⟩,⟨Z947,Z2371,Z3947,Z947⟩⟩,⟨⟨(R u65 Z68 65),Z1373,(R u57 Z2927 57),(R u65 Z68 65)⟩,⟨Z470,(R u37 (R u1 Z1672 1) 37),Z3339,Z470⟩,⟨(R u71 Z745 71),Z2124,Z3783,(R u71 Z745 71)⟩,⟨Z1019,(R u57 (R u50 Z2490 50) 57),Z3983,Z1019⟩⟩,⟨⟨Z178,(R u124 Z1440 124),(R u128 (R u124 Z3095 124) 128),Z178⟩,⟨Z522,Z1765,Z3510,Z522⟩,⟨Z796,Z2205,Z3861,Z796⟩,⟨(R Z1126 u94 94),(R Z2619 u52 52),Z4041,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z328 71),(R u30 (R u26 Z1513 26) 30),(R u121 Z3144 121),(R u71 Z328 71)⟩,⟨Z591,(R u101 Z1933 101),Z3615,Z591⟩,⟨(R u50 Z868 50),(R u124 Z2268 124),Z3896,(R u50 Z868 50)⟩,⟨(R u71 Z1175 71),(R u56 (R u50 Z2754 50) 56),(R Z4072 u48 48),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),(R u56 Z2862 56),(R Z4140 u48 48)⟩,⟨(R u65 Z428 65),Z1603,(R u128 (R Z3314 u120 120) 128),(R u65 Z428 65)⟩,⟨(R Z702 u94 94),Z2064,Z3721,(R Z702 u94 94)⟩,⟨Z961,Z2376,Z3955,Z961⟩⟩,⟨⟨Z87,(R Z1390 u123 123),(R u121 Z2940 121),Z87⟩,⟨Z481,(R u101 (R u65 Z1703 65) 101),Z3412,Z481⟩,⟨(R u71 Z751 71),(R Z2141 u58 58),Z3789,(R u71 Z751 71)⟩,⟨Z1054,(R u121 Z2529 121),(R Z3992 u48 48),Z1054⟩⟩,⟨⟨(R Z189 u100 100),Z1490,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z189 u100 100)⟩,⟨Z535,(R Z1814 u100 100),Z3564,Z535⟩,⟨Z800,(R Z2221 u123 123),Z3874,Z800⟩,⟨(R u7 Z1135 7),(R Z2644 u123 123),Z4048,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1557,(R (R Z3179 u58 58) u64 64),(R u7 Z339 7)⟩,⟨Z596,(R u101 Z1938 101),Z3644,Z596⟩,⟨(R u50 (R u26 Z884 26) 50),Z2299,Z3914,(R u50 (R u26 Z884 26) 50)⟩,⟨(R u56 Z1197 56),(R u56 Z2767 56),(R Z4089 u48 48),(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1279 121),(R u57 Z2919 57),(R Z4148 u48 48)⟩,⟨Z444,(R u30 Z1620 30),Z3322,Z444⟩,⟨(R u7 Z713 7),(R u121 Z2093 121),Z3749,(R u7 Z713 7)⟩,⟨Z973,Z2421,Z3964,Z973⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1425,(R u121 Z2944 121),(R u7 (R u1 Z101 1) 7)⟩,⟨Z496,(R u50 (R u36 Z1724 36) 50),Z3433,Z496⟩,⟨Z775,(R Z2164 u122 122),Z3827,Z775⟩,⟨Z1076,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4001,Z1076⟩⟩,⟨⟨Z287,(R Z1497 u94 94),(R u57 Z3111 57),Z287⟩,⟨Z546,(R u101 Z1891 101),Z3570,Z546⟩,⟨Z809,(R u36 Z2232 36),Z3878,Z809⟩,⟨(R u7 Z1149 7),(R (R (R Z2696 u100 100) u114 114) u120 120),Z4063,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1572,(R Z3232 u64 64),(R u71 Z361 71)⟩,⟨Z628,(R u37 (R u7 Z1962 7) 37),Z3656,Z628⟩,⟨Z917,Z2329,Z3935,Z917⟩,⟨Z1209,(R (R Z2801 u114 114) u120 120),Z4102,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1341,(R u57 Z2923 57),Z4161⟩,⟨(R u26 Z459 26),(R u128 Z1642 128),Z3331,(R u26 Z459 26)⟩,⟨(R u71 Z736 71),(R u121 Z2106 121),Z3776,(R u71 Z736 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R u128 Z2471 128),Z3978,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u124 Z1429 124),(R u57 Z3012 57),(R u71 (R u65 Z127 65) 71)⟩,⟨Z512,Z1756,Z3469,Z512⟩,⟨Z787,(R Z2169 u122 122),Z3833,Z787⟩,⟨Z1112,Z2594,Z4012,Z1112⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 (R u26 Z1506 26) 30),(R u121 Z3132 121),(R u7 (R Z317 u5 5) 7)⟩,⟨Z575,(R u101 Z1901 101),Z3577,Z575⟩,⟨(R u65 Z847 65),(R u124 Z2255 124),Z3882,(R u65 Z847 65)⟩,⟨(R u71 Z1169 71),(R u101 Z2736 101),Z4068,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1583,(R Z3236 u64 64),(R u71 Z368 71)⟩,⟨Z644,(R u101 (R u71 Z1988 71) 101),Z3666,Z644⟩,⟨Z926,Z2362,Z3941,Z926⟩,⟨Z1220,(R u56 Z2808 56),Z4129,Z1220⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2106016 ok2106016)
