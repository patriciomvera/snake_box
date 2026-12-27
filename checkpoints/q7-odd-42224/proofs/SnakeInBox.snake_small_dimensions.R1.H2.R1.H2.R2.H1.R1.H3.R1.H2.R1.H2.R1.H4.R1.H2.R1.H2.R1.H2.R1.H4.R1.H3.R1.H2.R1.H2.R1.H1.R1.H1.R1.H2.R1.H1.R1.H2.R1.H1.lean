import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2449825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362402902) (lf 57349) (lf 57349)) (lf 95119098552483) (lf 909391) (lf 974899)) (node (node (lf 86321394720901) (lf 102266124582956) (lf 86321394720901) (lf 86321394720901)) (lf 130303739076749) (lf 123709622509769) (lf 1720442135784570942)) (node (node (lf 17044108140563) (lf 15435874371) (lf 17044108140563) (lf 17044108140563)) (lf 9076653869361651826838) (lf 6376087639) (lf 3375413)) (node (lf 990879889489084556) (lf 117111747322053) (lf 991335) (lf 3408225))) (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 56628540137507) (lf 1728595) (lf 8121147447)) (node (node (lf 1433745) (lf 1597492) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 9150593986187843240136) (lf 3326211)) (node (node (lf 118209782161559) (lf 14228774996) (lf 118209782161559) (lf 118209782161559)) (lf 137451504222362) (lf 1585320401323032608) (lf 3326269)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 13282196221107966115880) (lf 3391859))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (lf 1384489) (lf 1531274456545771540) (lf 136905775325369)) (node (node (lf 11879456909) (lf 13893025846) (lf 11879456909) (lf 11879456909)) (lf 97318457409680) (lf 53332555816989) (lf 3326223)) (node (node (lf 119307817394327) (lf 136353669906516) (lf 119307817394327) (lf 119307817394327)) (lf 4228309023) (lf 15772459235) (lf 3375433)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 8389501029) (lf 3441021))) (node (node (node (lf 84122371432581) (lf 100066832859176) (lf 84122371432581) (lf 84122371432581)) (lf 10994520702001000833058) (lf 12618104419007622332438) (lf 16846119099)) (node (node (lf 29138736029715) (lf 125356808634426) (lf 29138736029715) (lf 29138736029715)) (lf 65424633159703) (lf 139103322218709) (lf 3195163)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 516129) (lf 129757741613220) (lf 3408215)) (node (lf 1017906985415508131) (lf 5436448837) (lf 909415) (lf 11543085063)))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 1958095) (lf 679987)) (node (node (lf 95118293049477) (lf 11543371820) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 119311441666201) (lf 141304224751841)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 123710025162911) (lf 3522869)) (node (lf 2214846487) (lf 117111478853765) (lf 8121016361) (lf 3514795))) (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 96218610196643) (lf 6107619411) (lf 7986798679)) (node (node (lf 1433759) (lf 14227767348) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 6376087579) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 15034081376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 483357) (lf 141302345490593) (lf 3440961)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 16040960235) (lf 3252619))) (node (node (node (lf 1237127) (lf 109961632350236) (lf 1237127) (lf 1237127)) (lf 10920688686960707141640) (lf 121510599237843) (lf 1153058410315055288)) (node (node (lf 11879587985) (lf 125356540198966) (lf 11879587985) (lf 11879587985)) (lf 3557187619) (lf 53332555767837) (lf 3227925)) (node (node (lf 119307817394313) (lf 126458199326806) (lf 119307817394313) (lf 119307817394313)) (lf 34638576148527) (lf 15772442787) (lf 3195211)) (node (lf 1335331) (lf 972891882211803272) (lf 110016824868412175078228012) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 109962437656616) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 119311441649815) (lf 141304224768221)) (node (node (lf 29139004497941) (lf 13422362691) (lf 29139004497941) (lf 29139004497941)) (lf 11437512780695877238806) (lf 139103322218653) (lf 3227941)) (node (lf 102815008776339) (lf 680003) (lf 61029808136231) (lf 3359067)) (node (lf 55528088969251) (lf 14832771277) (lf 7449927727) (lf 12214255623)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (lf 1026915284316102818) (lf 53331750363153) (lf 2023635)) (node (node (lf 918828891648401540) (lf 123156845821996) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 123709622493337) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 116561655005256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136351858360472) (lf 1004422578034032798) (lf 3473719)) (node (lf 10805829783) (lf 125908377182341) (lf 827433) (lf 3457387))) (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 14698602707) (lf 16712130775)) (node (node (lf 1187857) (lf 15435874356) (lf 1187857) (lf 1187857)) (lf 3288703017) (lf 16846135515) (lf 3178761)) (node (node (lf 13745439023113) (lf 16643981391) (lf 13745439023113) (lf 13745439023113)) (lf 1024053) (lf 141302345375905) (lf 3547567)) (node (lf 6509830173) (lf 40136939708425) (lf 16846282987) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 117658213859356) (lf 13745036271621) (lf 13745036271621)) (lf 101716168335497) (lf 990910679573217476) (lf 1024123)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 105181121517887267174711324) (lf 3277079)) (node (node (lf 972878685320454294) (lf 126458870415456) (lf 972878685320454294) (lf 972878685320454294)) (lf 4228341791) (lf 55531981545509) (lf 3178833)) (node (lf 6644080675) (lf 1794253) (lf 139104127590605) (lf 3506559))) (node (node (node (lf 110512261177481) (lf 117659019165736) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022243) (lf 9076798002144061571222) (lf 140754468946140)) (node (node (lf 46732801155093) (lf 14227767363) (lf 46732801155093) (lf 46732801155093)) (lf 101717107859607) (lf 139103053652125) (lf 3326247)) (node (lf 1286173) (lf 1859779) (lf 1071983720075411622) (lf 3277149)) (node (lf 55528357437477) (lf 13758931085) (lf 7449976913) (lf 1597575)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 30239321546787) (lf 123709085556881) (lf 137455464104146)) (node (node (lf 385055) (lf 138550008840236) (lf 385055) (lf 385055)) (lf 11879702695) (lf 136904298930377) (lf 3252619)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 138001528610971) (lf 1585320401457348688) (lf 3506491)) (node (lf 12819095707) (lf 8412670170696942895236) (lf 991305) (lf 3408241))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 1744981) (lf 16577650871)) (node (node (lf 5436219409) (lf 12214362166) (lf 5436219409) (lf 5436219409)) (lf 401449) (lf 14698569883) (lf 3211535)) (node (node (lf 1261025489527685128) (lf 117661971955796) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11658900732827557789724) (lf 6913040483) (lf 3211591)) (node (lf 6509830161) (lf 119310502125765) (lf 1941613) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 828755251310133384) (lf 120960776315076) (lf 16980599019)) (node (node (lf 10403111059) (lf 13893058618) (lf 10403111059) (lf 10403111059)) (lf 3557072917) (lf 139103053766869) (lf 3424537)) (node (node (lf 1269787) (lf 136354743648356) (lf 1269787) (lf 1269787)) (lf 105015911309471) (lf 129757741859012) (lf 3424597)) (node (lf 15235063971) (lf 1794243) (lf 1135037413930598604) (lf 10469212167))) (node (node (node (lf 7379454313395251101828) (lf 136350717116456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 97318390292645) (lf 123709622509781) (lf 8255168575)) (node (node (lf 83417800140907063963435012) (lf 15033172035) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855785096552431766) (lf 6510338139) (lf 3260715)) (node (lf 121506572230797) (lf 46734143692805) (lf 843877) (lf 3277151)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 663601) (lf 1695879))))) (node (node (node (node (node (lf 155653) (lf 15033171975) (lf 155653) (lf 155653)) (lf 125905424130211) (lf 1712335) (lf 1007699)) (node (node (lf 95117487743109) (lf 11543273516) (lf 95117487743109) (lf 95117487743109)) (lf 792728653582860428) (lf 136904298930391) (lf 1720442135784439870)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220062870) (lf 6376054815) (lf 3391797)) (node (lf 120956816408716) (lf 125907840344261) (lf 843849) (lf 3440993))) (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 56628540203047) (lf 5839167571) (lf 974951)) (node (node (lf 1695889) (lf 13422362676) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 8265118743802991411352) (lf 3350935)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 1126004372998013082) (lf 141302345490653) (lf 3350935)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1925227) (lf 3424627))) (node (node (node (lf 319495) (lf 102265050841116) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 1531270608053633044) (lf 141303956054201)) (node (node (lf 10805715081) (lf 116560447045686) (lf 10805715081) (lf 10805715081)) (lf 97318457376912) (lf 68725718605909) (lf 3457297)) (node (node (lf 101715094462601) (lf 138552693194836) (lf 101715094462601) (lf 101715094462601)) (lf 516151) (lf 15369789603) (lf 3424585)) (node (lf 123705863938193) (lf 936859236700815496) (lf 7315693645) (lf 3506557))) (node (node (node (lf 92918464454789) (lf 102265856147496) (lf 92918464454789) (lf 92918464454789)) (lf 10994736874783114616866) (lf 12618104422856248573974) (lf 2072701)) (node (node (lf 46730922074131) (lf 126456320278586) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3277083)) (node (lf 102814874558611) (lf 175926021586976) (lf 1892455) (lf 3424599)) (node (lf 1351717) (lf 6241787981) (lf 909359) (lf 11543830572)))) (node (node (node (node (lf 548883) (lf 15435874311) (lf 548883) (lf 548883)) (lf 125905424130181) (lf 1712209) (lf 13651140118577370775602)) (node (node (lf 112710479093893) (lf 13892943916) (lf 112710479093893) (lf 112710479093893)) (lf 1062946280693858444) (lf 136903762043033) (lf 141304157634784)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 122610245099679) (lf 3359031)) (node (lf 4228112407) (lf 125907571875973) (lf 6912811049) (lf 3539297))) (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 100616656707747) (lf 14430150867) (lf 7986798647)) (node (node (lf 1695903) (lf 14362001460) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 104576584825608357357961242) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1024059) (lf 141302345474265) (lf 3473729)) (node (lf 2214830105) (lf 8486466157489704943750) (lf 15906726115) (lf 3375481))) (node (node (node (lf 1368199) (lf 10469629980) (lf 1368199) (lf 1368199)) (lf 101716168335525) (lf 119311307530437) (lf 136905708208312)) (node (node (lf 14027071633) (lf 126456051843126) (lf 14027071633) (lf 14027071633)) (lf 3557187603) (lf 53332555702301) (lf 3277077)) (node (node (lf 119309428072601) (lf 136353804124246) (lf 119309428072601) (lf 119309428072601)) (lf 34638576148511) (lf 8634112179769926238370) (lf 3244363)) (node (lf 2617548835) (lf 745549) (lf 139104127639781) (lf 3408255))) (node (node (node (lf 110512261111941) (lf 11274936360) (lf 110512261111941) (lf 110512261111941)) (lf 129205167038635) (lf 118211661586583) (lf 141304224653533)) (node (node (lf 46731190542357) (lf 13423370312) (lf 46731190542357) (lf 46731190542357)) (lf 11437512784544503480342) (lf 139103053717709) (lf 3309861)) (node (lf 120409073868947) (lf 1614019) (lf 131407143526567) (lf 3391835)) (node (lf 55528357404707) (lf 15906513101) (lf 131407411994799) (lf 12214919222)))) (node (node (node (node (lf 1204357) (lf 16912449543) (lf 1204357) (lf 1204357)) (lf 1026915284114751620) (lf 6510223377) (lf 2056419)) (node (node (lf 253969) (lf 125355869110316) (lf 253969) (lf 253969)) (lf 7449468967) (lf 136903762026697) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 117661166649416) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 1843297) (lf 3506487)) (node (lf 12819112095) (lf 8412670172896167502018) (lf 8121000009) (lf 3178861))) (node (node (node (lf 11074084997) (lf 125354526933016) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 14430134419) (lf 16712130743)) (node (node (lf 2214731785) (lf 16643981364) (lf 2214731785) (lf 2214731785)) (lf 3288702993) (lf 14832853147) (lf 3211529)) (node (node (lf 18143619751945) (lf 16644694136) (lf 18143619751945) (lf 18143619751945)) (lf 368669) (lf 8302034753247350751392) (lf 3178821)) (node (lf 2214797329) (lf 44535120437257) (lf 16040943787) (lf 3506553))) (node (node (node (lf 22541129293829) (lf 123155772080156) (lf 22541129293829) (lf 22541129293829)) (lf 6789194545579406164104) (lf 120960776315090) (lf 1007723)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 123709890978005) (lf 3326231)) (node (node (lf 972878684850667656) (lf 136354475212896) (lf 972878684850667656) (lf 972878684850667656)) (lf 4228309039) (lf 7315693605) (lf 3211601)) (node (lf 2886000675) (lf 1925325) (lf 139104127590573) (lf 3539327))) (node (node (node (lf 110512261243017) (lf 123156577386536) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 9076770979996205891734) (lf 139105000063196)) (node (node (lf 46731190509573) (lf 14228676692) (lf 46731190509573) (lf 46731190509573)) (lf 135802505322663) (lf 9298167940976811344076) (lf 3457321)) (node (lf 85837127537679366701088780) (lf 1613893) (lf 1108012517094375590) (lf 3342685)) (node (lf 29139809902597) (lf 15906611405) (lf 909393) (lf 13422362631)))) (node (node (node (node (lf 1335431) (lf 94568200896536) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 123709085524113) (lf 2023543)) (node (node (lf 9961593105864873607174) (lf 12214255668) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 123709622395033) (lf 3260675)) (node (node (lf 118207768879251) (lf 136352864600136) (lf 118207768879251) (lf 118207768879251)) (lf 104466155389082) (lf 1585320401457348640) (lf 3195197)) (node (lf 14966579355) (lf 8412670172895966150788) (lf 991273) (lf 3457393))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 51132995624981) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 13087719478) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401425) (lf 9224371956933029675162) (lf 3244303)) (node (node (lf 1261025489527668744) (lf 123159530176596) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1564735) (lf 7181475939) (lf 3227975)) (node (lf 88521357631641) (lf 110514274869385) (lf 7315742821) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 828759099802173576) (lf 1761367) (lf 16980599003)) (node (node (lf 14161207443) (lf 116560715481146) (lf 14161207443) (lf 14161207443)) (lf 1387137825643986964) (lf 121510733455517) (lf 3473689)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015844126878) (lf 129757741858980) (lf 3490133)) (node (lf 11476983971) (lf 1925315) (lf 1067481769849749676) (lf 10470088732))) (node (node (node (lf 7379454317793297612932) (lf 138549740404776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 95119232770189) (lf 119311441764553) (lf 7986733119)) (node (node (lf 83418980732527781374738436) (lf 15033983072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1107989974287311014) (lf 6510338135) (lf 3309867)) (node (lf 87971467575436) (lf 55531042086981) (lf 8121016421) (lf 3318163)) (node (lf 55528894275589) (lf 663631) (lf 1657385143260282928) (lf 14227767303))))) (node (node (node (node (node (lf 286725) (lf 15033491552) (lf 286725) (lf 286725)) (lf 125905692565667) (lf 1695943) (lf 1007667)) (node (node (lf 95118293082253) (lf 13087637548) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907620) (lf 123709622509721) (lf 1720442135247568958)) (node (node (lf 47830433718291) (lf 16643981379) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 105784551419033653416149022) (lf 3424565)) (node (lf 120957017759884) (lf 112713432342661) (lf 843817) (lf 3473761))) (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 88858040197222780681601030) (lf 6107603027) (lf 974935)) (node (node (lf 1302663) (lf 647220) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 1794139) (lf 3416479)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 483381) (lf 141302345490649) (lf 3375425)) (node (lf 2214846489) (lf 127008023060679) (lf 7449960547) (lf 3506547))) (node (node (node (lf 581639) (lf 10469531676) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 12544200348022960848916) (lf 140754200477912)) (node (node (lf 11879456905) (lf 117659958689846) (lf 11879456905) (lf 11879456905)) (lf 3691421747) (lf 53332555767885) (lf 3178773)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 516143) (lf 15772475619) (lf 3457353)) (node (lf 1008894837821505680) (lf 972888033719779464) (lf 7315693613) (lf 3539325))) (node (node (node (lf 110510650499205) (lf 11274838056) (lf 110510650499205) (lf 110510650499205)) (lf 102816082665643) (lf 119311441748167) (lf 1711436586065690716)) (node (node (lf 46732801122323) (lf 136351925076026) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503578662) (lf 139103322218701) (lf 3522845)) (node (lf 120407060603027) (lf 565315) (lf 7449927751) (lf 3490135)) (node (lf 24741763391523) (lf 6241755205) (lf 7449960551) (lf 425991)))) (node (node (node (node (lf 548899) (lf 15436144742) (lf 548899) (lf 548899)) (lf 125905692565637) (lf 6510223437) (lf 2056439)) (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 123709622493385) (lf 17249042656)) (node (node (lf 47832446984211) (lf 13422420040) (lf 47832446984211) (lf 47832446984211)) (lf 101717040758936) (lf 1008928926708908190) (lf 3408183)) (node (lf 6375596055) (lf 125908377247941) (lf 991333) (lf 3228009))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (lf 127004935774371) (lf 14698586323) (lf 7986667575)) (node (node (lf 1695919) (lf 15033172020) (lf 1695919) (lf 1695919)) (lf 3288719401) (lf 14967087323) (lf 3547567)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 434221) (lf 141302345474257) (lf 3506497)) (node (lf 53328528777241) (lf 1646665) (lf 15906726059) (lf 3408249))) (node (node (node (lf 1630343) (lf 13892812828) (lf 1630343) (lf 1630343)) (lf 92919941079177) (lf 121510330785989) (lf 140754200232120)) (node (node (lf 14027202705) (lf 136351656640566) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 68725718556749) (lf 3211543)) (node (node (lf 828750302635278472) (lf 138552827412566) (lf 828750302635278472) (lf 828750302635278472)) (lf 4228341815) (lf 1876069) (lf 3260747)) (node (lf 2885984291) (lf 12175328519692063703106) (lf 130307900350637) (lf 3441023))) (node (node (node (lf 92919001391241) (lf 13892911144) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649251) (lf 9076798002144061571270) (lf 1153060609606910172)) (node (node (lf 29138736029701) (lf 1695811) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091751) (lf 121510330736797) (lf 3211559)) (node (lf 981871590655615122) (lf 1630403) (lf 1108016365720846534) (lf 3178845)) (node (lf 55528894275619) (lf 14832738501) (lf 131407344681134) (lf 12482723847)))) (node (node (node (node (lf 1335429) (lf 16912539772) (lf 1335429) (lf 1335429)) (lf 1026915284316102788) (lf 101553310987325458780586000) (lf 2056403)) (node (node (lf 385041) (lf 126455380754476) (lf 385041) (lf 385041)) (lf 91277957943850287122169894) (lf 119311307448473) (lf 3195139)) (node (node (lf 84023517546408279781031942) (lf 123158724870216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 94905178124557991190806554) (lf 53332690051153) (lf 3522871)) (node (lf 14966595743) (lf 7822338331541218279556) (lf 8120999977) (lf 3285391))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (lf 100617059360931) (lf 14698569875) (lf 16577781975)) (node (node (lf 3288473609) (lf 16912449588) (lf 3288473609) (lf 3288473609)) (lf 401453) (lf 14967070931) (lf 3195149)) (node (node (lf 1261025489527685140) (lf 16912449615) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1024045) (lf 9445746397716005126304) (lf 3195205)) (node (lf 53328528744465) (lf 12101424440460528091144) (lf 15772442795) (lf 3539321))) (node (node (node (lf 40133315338245) (lf 125354795368476) (lf 40133315338245) (lf 40133315338245)) (lf 828759099802173604) (lf 118761551708356) (lf 1007707)) (node (node (lf 1812127763) (lf 109963645616186) (lf 1812127763) (lf 1812127763)) (lf 92484965266054652776169490) (lf 139103322218715) (lf 3375385)) (node (node (lf 7969822190145161576584) (lf 138553498501216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228309023) (lf 6778560549) (lf 3375445)) (node (lf 11208532131) (lf 1794255) (lf 130307497500845) (lf 10200743943))) (node (node (node (lf 6198790635083801870468) (lf 125355600674856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 9076798002144061472918) (lf 140754468831452)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 135802505322647) (lf 8265136760400524181660) (lf 3522857)) (node (lf 88521223397517) (lf 46734412161093) (lf 1108016365720617126) (lf 3211615)) (node (lf 55528894308389) (lf 14832738445) (lf 909361) (lf 13422878792)))) (node (node (node (node (lf 1335443) (lf 10200973336) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 1008921229322191048) (lf 991351)) (node (node (lf 1187975) (lf 12482723892) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 136904298930329) (lf 3285391)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 137451705688234) (lf 12986944728738600452128) (lf 3244349)) (node (lf 12819095703) (lf 1630279) (lf 598057) (lf 3482023))) (node (node (node (lf 882795696314450053) (lf 94568469331996) (lf 882795696314450053) (lf 882795696314450053)) (lf 8486285992611741450374) (lf 51132995510293) (lf 25233924214)) (node (node (lf 9731940489) (lf 109963377180726) (lf 9731940489) (lf 9731940489)) (lf 97318524526761) (lf 1810525) (lf 3260687)) (node (node (lf 88520954929289) (lf 125358553464916) (lf 88520954929289) (lf 88520954929289)) (lf 4228341815) (lf 6778806307) (lf 3260743)) (node (lf 123705863954589) (lf 119310502125705) (lf 8389501035) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 94569274638376) (lf 40134926082057) (lf 40134926082057)) (lf 828759099802157192) (lf 12618104422856248672326) (lf 16980598971)) (node (node (lf 14161240211) (lf 117660227125306) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 139103053766813) (lf 3490073)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015575691422) (lf 125909249589412) (lf 3539285)) (node (lf 15235080355) (lf 1925339) (lf 1957999) (lf 11274616839))) (node (node (node (lf 15944059559941) (lf 11543150636) (lf 15944059559941) (lf 15944059559941)) (lf 130303739125925) (lf 136903762043093) (lf 7449862207)) (node (node (lf 83418980840616371454885892) (lf 15301640259) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1107989974287310998) (lf 53332690001951) (lf 3457327)) (node (lf 990879889489084556) (lf 55531042021381) (lf 6913040457) (lf 3342687)) (node (lf 88253503491431971867082756) (lf 647239) (lf 1007735) (lf 14228185172))))) (node (node (node (node (node (lf 548869) (lf 15301640199) (lf 548869) (lf 548869)) (lf 95119098552453) (lf 1827023) (lf 811059)) (node (node (lf 112710479126669) (lf 109962706092076) (lf 112710479126669) (lf 112710479126669)) (lf 1062946280693907596) (lf 136903762043081) (lf 1720439936224313406)) (node (node (lf 30238650343447) (lf 16644595832) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 123710025195735) (lf 3506485)) (node (lf 1302559) (lf 125908377215173) (lf 8121016393) (lf 3490145))) (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 5704933395) (lf 974903)) (node (node (lf 1433735) (lf 1695796) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 6376104027) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 483373) (lf 141302345490641) (lf 3408193)) (node (lf 6509830175) (lf 7896134315035445444742) (lf 109412288176133265261609002) (lf 3539315))) (node (node (node (lf 1122439) (lf 13087506460) (lf 1122439) (lf 1122439)) (lf 2751766537) (lf 1531274456545656852) (lf 140754200477880)) (node (node (lf 14026940553) (lf 123157516910646) (lf 14026940553) (lf 14026940553)) (lf 3959857203) (lf 68725987057749) (lf 3195157)) (node (node (lf 101715631349897) (lf 125358687682646) (lf 101715631349897) (lf 101715631349897)) (lf 516127) (lf 15504007331) (lf 3162443)) (node (lf 1008894837821472912) (lf 972891882211819656) (lf 8389501005) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 13087604776) (lf 92919001325701) (lf 92919001325701)) (lf 102815948431523) (lf 122610110881991) (lf 141304224768237)) (node (node (lf 15944596496389) (lf 138550948364346) (lf 15944596496389) (lf 15944596496389)) (lf 11437512784544503578646) (lf 123709890863261) (lf 3178789)) (node (lf 120409073885339) (lf 581699) (lf 6912794663) (lf 3539287)) (node (lf 29139809902627) (lf 14027432133) (lf 7449960495) (lf 1105972)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981319) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 774711505958748292) (lf 6510223433) (lf 2023651)) (node (node (lf 918820095555379332) (lf 117659287601196) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719399) (lf 136904298930389) (lf 17249009888)) (node (node (lf 47832447049751) (lf 13893173320) (lf 47832447049751) (lf 47832447049751)) (lf 136351858475176) (lf 1008928926440472734) (lf 3424567)) (node (lf 10805829787) (lf 117111747289221) (lf 827465) (lf 3391851))) (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 14295916691) (lf 16712130791)) (node (node (lf 927837191354318982) (lf 15301640244) (lf 927837191354318982) (lf 927837191354318982)) (lf 401455) (lf 14832853203) (lf 3383707)) (node (node (lf 18143619768341) (lf 15436734566) (lf 18143619768341) (lf 18143619768341)) (lf 434205) (lf 141302345441441) (lf 3522881)) (node (lf 53328528777233) (lf 44535120453701) (lf 16040943843) (lf 3424633))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 121510599237829) (lf 2056315)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 105181121531399715726917660) (lf 3227927)) (node (node (lf 972865490711134344) (lf 125359358771296) (lf 972865490711134344) (lf 972865490711134344)) (lf 4228341807) (lf 59930162520101) (lf 3342667)) (node (lf 3422855203) (lf 1695949) (lf 139104127639725) (lf 3473791))) (node (node (node (lf 110511187435657) (lf 116559507521576) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 8191327264458147414166) (lf 140754468946156)) (node (node (lf 46730922074117) (lf 1695939) (lf 46730922074117) (lf 46730922074117)) (lf 105015777091735) (lf 139103053717661) (lf 3260711)) (node (lf 981886983952621714) (lf 1728707) (lf 1108016365720846502) (lf 3244381)) (node (lf 29140078370853) (lf 15906480325) (lf 131407076245678) (lf 12483354682)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 123709085556937) (lf 1859795)) (node (node (lf 647185) (lf 136350985551916) (lf 647185) (lf 647185)) (lf 11879702699) (lf 136903762026649) (lf 3227907)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 105015911211163) (lf 53332690051105) (lf 3391803)) (node (lf 10671579287) (lf 8412634141899923931268) (lf 6778593321) (lf 3375473))) (node (node (node (lf 11074117765) (lf 136349643374616) (lf 11074117765) (lf 11074117765)) (lf 127005875298467) (lf 8043744303020015894674) (lf 16577781943)) (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 3288670225) (lf 14967070875) (lf 3162383)) (node (node (lf 1261021641035644936) (lf 16913129596) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1024029) (lf 1859683) (lf 3227973)) (node (lf 6509830169) (lf 114912455614661) (lf 9224444023324234498218) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 126454307012636) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 120960574963908) (lf 1007675)) (node (node (lf 3422740499) (lf 12482895930) (lf 3422740499) (lf 3422740499)) (lf 3557187621) (lf 123709890977949) (lf 3408153)) (node (node (lf 972878685320454280) (lf 126459138850916) (lf 972878685320454280) (lf 972878685320454280)) (lf 105015911309487) (lf 59930162274341) (lf 3391829)) (node (lf 11476967587) (lf 1925327) (lf 139104127393965) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 126455112319016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 9076798001593970114710) (lf 8255299679)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 135801968320663) (lf 1826911) (lf 3195179)) (node (lf 121506840682651) (lf 55531042054213) (lf 9076870067985174806694) (lf 3244383)) (node (lf 55528088969221) (lf 15906480269) (lf 7449747505) (lf 1695751)))) (node (node (node (node (lf 1597587) (lf 100065759117336) (lf 1597587) (lf 1597587)) (lf 30239724199971) (lf 1008921229322190992) (lf 8121147479)) (node (node (lf 1302673) (lf 548916) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 136903761928345) (lf 3293443)) (node (node (lf 118208171548823) (lf 14227767375) (lf 118208171548823) (lf 118208171548823)) (lf 137451705688218) (lf 1585320401457250336) (lf 3277117)) (node (lf 14966579351) (lf 56630687899719) (lf 8120770601) (lf 3359091))) (node (node (node (lf 73735) (lf 10469408796) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 1531274456545771588) (lf 141303956299961)) (node (node (lf 10805715085) (lf 12214460470) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 53332555817045) (lf 3293455)) (node (node (lf 101715631349911) (lf 126458065109076) (lf 101715631349911) (lf 101715631349911)) (lf 516155) (lf 15504023779) (lf 3342663)) (node (lf 88521223381137) (lf 972891882211819716) (lf 7315742765) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 11274715176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 12618104422856248672278) (lf 16846250171)) (node (node (lf 115459056910483) (lf 123157785346106) (lf 115459056910483) (lf 115459056910483)) (lf 34638307581975) (lf 123709890928845) (lf 3522841)) (node (node (lf 87421711769747) (lf 138553901154406) (lf 87421711769747) (lf 87421711769747)) (lf 516145) (lf 1062975421309026468) (lf 3359063)) (node (lf 15235113123) (lf 1053962173398220994) (lf 909419) (lf 11275395112))) (node (node (node (lf 9887797121270329483268) (lf 100067101294636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130303739125901) (lf 119311441764505) (lf 1720442135784570974)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 1107986675685179542) (lf 6510338079) (lf 3277107)) (node (lf 120957017759898) (lf 97926681079912863791333380) (lf 6913040425) (lf 3375457)) (node (lf 88255274378863047984037892) (lf 778319) (lf 974931) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2449825 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8a000c6ef01fe01540588029004e013c012800111460cbc424808f060a22f43108970811f0c9446a88eb0fea243c198832d123a221c32e814d037628dc05782bd04ca279a000c08f0dde03fc05b80b5016602c401480270056013c4b189e10dde023c012804f0056009c01480b1016602d407f89630fce229c45080b70002227438588ad0d4e22d419a89e910fa22a452881bb015e0af413289e7146e275c18d861300460a9410081e093cf058c0ba8a2c8d4f054c182889b0c42053c32e88a10fce229c0dd8a37015e058c011826d063a0cec353470b809e03fc4f3808e8d5f058405740018dde023c027802b004e00a405880b3016a03fc4b1805300a202540498153060a226c31082cd067a0d8c39286af0e16000417249e18936125424488ad1152278445549e9898e28824ecc68f0ce1258e4ec83050d56258c4f487ea92c70cb419889d9060a27d43728a59015e27a4467887f0cba0af4132831d054a27ac4b14a598376053a523c267064128b652d802293eb0c944fa4a1789de2846215845293eb276418289e9116d279e0e0814e93b327640a9849509121ff44f3880093b30c940a98495091227d43558a570eb6276c05789e712491d6e0b0835914211aae4ec87570eb61a9435587ad0e0e0b6c300863c93b3122424a8a17118628b44ec4a1793ee110c46285ff12e3281c4b8863c93eb236c4f388dc811f1bbc07f80b7016a02cc0588029004e00ac0278025011d261e27d8682811f285c182808f108e1f6c426883f1082281c38186a50e4e0cc4192832d10b6210c41e865d13ea02bc4f1831d063e099c4c34a3d831e28da4fac265063a278e19d8362811f0cbc4fa833306520cdc44e88b5029e1f9c32e887d114e28dc0c780af057a0994047858d13c5285e50b8153092a122442789e710a128de18f8321032628da50bc32f13ea054a4f9c2bd015d1bbe07f80b701660154013802b009e1bbc48d830b148e24440a9849d0916245448989e18846296422146ef81fe02d40598029004e013c4f986ef060a23344f488b28ddf03fc02786ef009e00ac01380b301fe27844f98a3d12a602dc4a08a1702a5296e1008282942f089450b8a598eae1a943c084fb0a3d278602a89e114a9295e117835705f128fe1858a3e94ab228c529c32f1091278607f804f13c221644f9c30b13e5278607f804f065e27844594a51892a053a527c61708a528a61b18331064a28a24ecc4950912276430f8938949b187c31e4a4b865a0c944404a4984b6075412e4a47892e054a522c98f088527a6162834305b627a41b14a33866220e24efc9df146628545054a438c66192a520c32d0662226251fc49f0c9928f624d81c102a928ee4598a398662258251bc2a1015d28d6101825894671b9450189df142a2872518c32d112d28560268a14945f14fc2ac4a2d92e2281a515c5d30ab528a619d8821141220e2513c3870a7e1572512c6a50f5a18f2511c23304b128864f88446943f12744ef4a1d8dca0f141e38383083d1cf63ca873c94370e9431a8472943315ec45849e78c3e18f421189e693eb126c24a88ad13ea22a250bc9f7044927864f089f2942b192c509c62f0c620eaa505ca0b13f9284617e8a0f8c1a0c7a114c201057a08a412b4a0d84560bfa505c3c7078a0e0420f4a098cba0c7a503c2c505b528160118a0386d60db41e2408f85060a141fb808e940308ac17c49ff85361ebe0c980ae8dcb100c20283c685c31ab437242df885a114a000c00105c20b7c353c3630e521a9c3d7863c93fb0f1c1e283e7073527d64fa84c913e127ee353878293f3185c22a49f78846110a4fac4c9088d1b863dc86e093e7127c0a949f18a4226ee4dd875693df19744f6c5d30cdd27ae104825693d325bc39346f78f721bda4f3c44313cb25d43d649e3915e082443e48f391e6008a4f0c30b1165277e344864c93bb127c24a894093b71ff449080ae93b3127c24a863d1281275e21780de91a7234c3f780228df31e5437c46ef892a054a112c49f0912252a000c0050006000408882250da21e5437749d58c5e19124e9c9b50efd2746318847d0c91273e09a870b0f921b524e6c09b079a1ae43dc874893970bec17f819d0251272630b844b0ab9271e2718452938b13bc33849c389c2114a4e0c62f0c8d26fe39687878f121e1a4dec4970c9526ee3df8780934f10ac239499786c61f1e4cb87c68e5f1cbc4d386828e2b1ab438a49b9899226de0d8851a936b1f243e349b385720d8a4d8c65d0c3126be3d887ae935b14fc2b749ab832e036409349a989f6146a4d3c6ad0fa52696277867293471f34387c7b10e1d268622f899f8f9a26763d88762933710b430c4999836e0d8a4cbc7c90e491c263568708932b10ac23649938e0626463df86d6931f2614383479f8f3e182a4c6c1e30ab5262e04d805f0d6e1edc35846c1810a0a2a351c09b0d461b024c4c085015d261e0b48022930b1aac3ad49838f7e1ef24c0c309092e19224bfc4350c3125f6392897b8f921c2a4bcc7b10e511a66007809b0d2a1ee435c4697801e1a6434b49778d5a1cba4bac7bf0ead1c16353870492e7059c19049718f5a25be3df870292db0c5c143496b838606f4057496986ee10fa1edc3db004513f608584608683043c27e834108be18241734967870e11424b2c58d0b02255a4b1c58d1191) (ReplayFast.packedGroup 6 0x1efc36146bf8f7e1afa35dc7bf0d751c5e3df87168ecb1e243b245a78f3a169a14ac79d052902ee3ce80ba8ed31e743cd47458f3a1d12255c7c90955182e3d2860a8dff1e9c30546fd8f46182a361c7a10c15169e3c885a68d7f1e3c2d344ab8ed212aa35dc76b09550b5637f82d4852b1bf414a40bb8d8602ea04dc6bf01351ade35b809a8d3f1aec04d400f8d3e003a34dc69b001d1a86350800e93eb16a42f646298c5227d2501ca0314152a5e0208a96868318b41a049e9881227a251ec0ab147927f650189fc931700fc4c546878c6a1a1a50ac36d14292aae3188aaa954710b45514a5f890e297a532c5cf14c9014616680508223010408842278086089a1bfc36506fd14161ff850480bf00fc02f43a3808a0e8a1d0c045074110561fd8414822b010408a41138082044a509c36d14250e561b5839480f3011c03c4075808e01d203bc04700ed107e201841e883b100c20e4129809204a2095c0490255049e0248126847b012c11e423b809608ea11fc04b047d1436203850c886f0dbc21b439386d60e4a1cbc36b072d0e661b583988bdb10242f645ef881217ba2a5c3710a95144620385108a1f101c28743ab86da0eaa1d3c36d074d0ea61b683a880f7011c03d419b880e066a4d5c04913552c6623b8924962f238c2c388d4962b18d41d2856c9627108c085845e96231b4435ec6bd013527ae00789eb0d991a5634a800e961f018c1294b0d8c6e1862134c269050927fe06489fe8f7b194430e87bd0cc92c2e15f80ae8f3f1f243cf4b0984ce0c72583c65f06392c161b9843e960709a40f04b01936a1eaa57fc31705052bf631c812505f90fd61f983f5050d2bee0578af98092012c17c4ac191b22b0257bc65f04d60c723a7c81903ea20ca381c0f10e061efc3d6863d0c0217fc3a782da8a03140c28089cc875f14641d7845c95eb14fc31a857695e717742bb4af18412158223ac5e111c5047e08f850908df11bc308847495df18d41d2847495db085c10e8a6111291af63ca86bc95d707d44494ae9858a18aa258c4b109660c7a573c8df09f62372572c08502f50e6e1b5839a93cb108c4f2863c95c70224103828895c3046c2384adf8846110256ec409080a15d256dcaaf01bd2b662c0859912312b5e2ee868095ab03fc22f4ad386e60efa0fcc1f903de21d2568c04b009a15d2567cacf0b3e161c43b4acf90d2162448c4acd8fbe167c3fa4acb842a1eaa564c603087d2b1e2ff8440958b108c2304ac38a7e15b2560c7ef015d2afe07f84f708e12af62118a6e9577082c2ad4ab98402099c1414ab784ce078255ac6510d052ace04281bf03091a463db8691001d1cde3d4873695630a3c17249fb893e01cc1e449e593ca10fa3b1c51b13f61d8a557c17f02f612bc1fa84f2955b11cc23a84310a192aae24184708e9f263c22043cd8e9e0f32554c68d0c912a9e124821706052a9627784529547136425d4a2589c6123422c47af85fe0bf415287ae8f7b28943de4aa181e204ea54fc49f00e60f1254ec4c708812a6e24c864c9533180c2204a97820e040c34c475783ea281a381c7030eae2a5616d8a938c121102548c4830c912a3e11589ca8dbf042c31682e68db31ec436c46ad8d5a1b7a35cc6b901351bce04682888d531aa43794a8d8bae29a2545c23305f52a264df8520950f103c2904a8582460bfa3a5c74b079927c64f88a7a932326443ab4a83824211ca540c49f0c9529fe18382fc94fb06dc09a4a7b86ee111a53cc33b05f529de0d68a7094eb0dcc2234a7389321912538c05d027529be078844294db0fdc0c24a6b84560bea3a6c38d0abd1a761e6869d0e9929a6046828a8693086c1a482e48dbb1e2436e497992f21b62533c5dd073a15da532c26b0511298e09082fe94c314fc31a83a50ae5297e31786868c5718ac10e82e485d3010402182e88ebf136452f42158f921d7a108c211002a0852362c4b302d903ee00780fb0d221edc3624a5f885a115a52ec20b0722157252dc507086211b252cc2030ab528b62d88618945315042ac474787021142349c6930e8e0f32510c5e109f617f24fac2e705ca043411182210d3127ae3dc869493d316a42f682a905460c72343c3a51436185c2b944b7816a02cc1b1419b833612dc28646858846117a2fec6870bfa1a124f3c6010c0a1a0a4f0c61d0c791d6645981f512b11aae153829d04b51a963d8875880a3189c1a682e68003014c000885f00a21aba02ac42108e10146352800100a6217c028881900aa21a407f80b10052009c015804f0d560cbc41d885f0c761f7c436830f064a0cb4431885d0cba277e37780af12e305841ac831e8d570cbc41d87df10da0c94196886310ba19740a986ab0eb602bc377c2650ddd1a96029800110be014c0008025009e009c01480b1016602d402a886900a2206435286af866221ea352c87910be1f7c436897106122184162832f10760b6c3818325065a1a94431885d0e4e19741b1833b063a0c7c13286ae92e3127c436886713bd258e1c385588e930e9423b408f82c6275a000c051000200940278027005202c405980b5011e2072385c58d10651a9e3a483cc811f20ac3eb8825065e205c1988325065a20e4410881b0cba023c35346ef86ae0c72353c7d710560c8418f8a2904ca1c9c05786a506b21c0c503881e811f05840b180af0452)) (q (ReplayFast.packedGroup 6 0x7542ad4b5590420c9440e4b538cfe2d464cf845c969f12fc26283cc930f18944c34b4d890e192a5a5c6230bc21a025a2c69f0e6a0e8259cc03703092cbe00b8b2e9647005c5914b2792662d245934b3189f213fc4e64b2d80b206d409d4ac7827604d402c8a9694ef005c5a24a3d884e1102413c021003e005c3cd47118042007c3cd433d898a1482002c00511ca0c944598005800a0cf4354c32511cd0cf61928821067a292c1e5c8d90795001600288b48a6b121c32244a98652216a230c59d123900165998a77000a2364410833d07972d24598433d8d12237c0db862706860ae41b1872512f626d42c2859d11c623543178b3b0c0a279c34084f715ce17742438b3e800b001440e42638b3a209a002c535000a04ce0448184800b1a2419e8005115a06dc15c83630e4a25ec19e82cd0dbe1674451848711550016344833d059a09d400286df158e249420384051479001619e870d0e221c4c4bd870f0e2e25d435487650e4a1f34596833d0c4e195c34086831672100432b8627067a200c15c85e30bc2177c1b181a503661adc04d86bd0d461ccc37d87790e7e00142828423021611842ce83a0800b0b341e584a709520c54131800504320734124805d02662d1e2c8837f088d2cb659c893a958f0cf4166862b0dbe1a24313865700a20b9407f8217158e2ce4166833d0c4e0b9410b805101fe18ac36f894512a2297c58ec59d12292b1e58e8725136a1a0434185dd09ee2b1c33986130c2a11c42b78948958f2c742e785d70ba62b1c595c591128d2c6620689cc958f11bc238804d086210cc010836e9527167448845358ce219d430a860d0cb2196c2eb85d30a6a2d245494535867a0b342038403080a14d415c8929036e0d8c392897b00a21b7c07f8b189527007c01085910f1929de5998b2b1086236446d8821035603ac53b8b490d12237c264834305720d8c39287270e521cb44bd89750db21e1c5498ac696572cac5a38689067a0b341948b2c968f2ccc5a38a77169319c433a86590cb6175c00b4b47865221325a2c01f00421dea5a1c32710f92d0652f88a2967f0e942b68b3d8c2e11b259dc6df05ca0b9c55188dc887b10f42904b39836e26ca59ac59d110d2cce43e832711392c9e33886750cb2196c2eb8b2294ef29dc59a8b33164e2ce442d832911cd2ce659b884303562cc434488df09920d0c15c83630e5a1e1c2ce851b11aa121c5734b37865220fa53bcb2714ee2cd6472832910b129de53b8b3390422cae194881694ef2cac42188e701d606ac598868911be13241a182b906c61c9c394872d12ea1b643c38585088e29dc09d85210a36238c1b988d5009e102c57383c1874a0f02598c6710cea196432d85d7165f008400f88d296570b3419e832910b62cac3448b2d90a606dc31382b906c61c944bd86df0c560144172885110ae03fc10b8a5f0b3a2122595c6710cea196432d85d71653008400f878e958f03ac09d813500ae016459484c90a42111c1fd8365163e2b1c1724b2991f2249c58f8a1480ab13dc02a4b2791b60ca442747e380421f8a592c32910752c7e10d8b1e9647008400f87a096431d543bf84470a420dcc20583c8963f086454b4a3d947a11ba57dcafb107a0c9c4214b1d8c5e18c44a44b1b8a7e2c4e2ae855b07de0e5257dc32906662202551c0ff042e297a51ec0ff00a1285631382e49427253c2ca8872941721ac43286989407065c06c812a93eb0214141490b8c2a114a483c94f03da240e47c892710061a6247fc2af0b7a273247dc2bf057a2bea47bc267040208ac0f0860f05fe0bec08e8357015e01b415f825291e7046408b814d14ae01b405745d9872200ec2ec828a91df0be417e860d0c6e0c74133823c91d7099c583802091772bdc00f48a18cc212ea442c46f08e218d41d448678a821862423c27f04fa00f2412c2c905961a5a1fac80907ea0a1c1f8845690130fcc1f7845687b319841ec831e82d305841ac831a822f10bc08b816901bd200630a84548ffb20ec0fa88548ff30b1417347f5858a0b922b8c5710c1e15d21ecc16b07b11fc6490826704d6005c3f1c01f0f6d1f6e1b584568faf287450147c9814a28f23dfc62d16251ee62028a148047201401147a5902a1e923d1c7d70f451e8640887a08f3b1fac3ce479b8fce1e6a3dbc7fd11e51e5640087948f2320343c8478f8fb61e3a3c6c8090f191e263ef87888ef71f8c3bd476b8fea1daa3d8c65b15450f7e3fc83de86db01341b647a9855227d23d3c40514250eae20283aa874f10141d343a9880a0ea2391c7f90e450e8e1fe83a287430ff41d043a386ce0e8a1d0c36707410f7e3f883de804300841ef4017802e0f7a00fc01f07bd008e47d80228f4b242c01147a3904a008a3d0c90700451e7645d80228f372284011479591ee008a3c8c90300451e3e42380228f1b23fc011478990ce008a3bdc88500451dae47580228e4723bc01143d987b2008a1b6c36d00450dbe1b7802286d70dac011437186e2008a350c7230d411c8639187208de31c8c37846d38e461b4a04dc77b0135003e3bd800e8d371e5434d473b8f521e32374c7a90dd11b3e3d486ce8d931ea436447358f521cea353c7b90d4d1a563dc86948e631ee439a471b8f721c6a363c7b90d8d1ad63dc86b48d6f1edc35b46f58e621bd237ec7b10df91d0e3d887428d87) (ReplayFast.packedGroup 6 0x186c319862f0c621e9c45b88e311ba2b9c1a1858510c6237c51087d30e2a1f443b28c33104230d4172856708ba108c46d85830af223544708387153d30d6162889c9867042c618c6df0c12117a617c45f0c06261a60cc03b072927c644e832f1496210c4f885cf183125f61b1897d0ff126fe4df83628f8f0d8c3e38a20985b292c44e4c2b8c5e124c3224c1991b20f2c2eb8c1898530f2c4404c1f92ea11024f8c8d90cea19bc26e84f1183d06b607581ad099227c2610cc2111c1309e46d8c23892e2082610c1e303de2d942e98880983313745974afb8d12308457d8c2311b52bee3448afb11c618bc32286470932235461388b7060e218c60c859711c1309e3448afb11c618bc322849911aa12744108be911ba108c316810b183223841bb8343113a1fe453789850e2530663448be915f6238c31786450fde12641d38c210b9614fc5ac4afb8d122bec24c88d50afa30644704afb8d1219143068c2115f619c2611c48f18453096196889c95f7236427284e909aa2cbc2e78afa9847138433888d90c2a196c32c845107de2cba610c68911b219bc33a865b0cb213945974c1f8cb22cba605cc1f0796173c6054c1f8cde19d432c8c0a8e5f117c3978134983b1a245f44c0b91b213646054c1b8c5625f41b14c1991b2306432d865918262cbc2728674983319c433784d51825305e27086890ce13056102820d07b5304e46c85cb0ba22cba608c68d13a9303e29f8572981b14fc5f54c0b89d62cba5f8c32b17e130263b4872a980f0c9445a4c058c6211f44ca4bfd853e2ff2522c0ed148a04ec36b896f12ea0b6c0178a6e980707ec16d4a45805200ac5224c0182c60c7a5ffc1b702061a543598bff06c61ca439686d90f0e04ec28f80b7081e017a5ffc28f05762a5a54ec6df153a1efa5fec1db04e52fee162834305cd291652282da97f31cd43a5480190020fb448540e780ae039c09d4bf78c0a1a025fac27103c1041608481050d312fce16782d10d2927e61c389f90ab92fc6198889c97df189427d867e97db111c5c7837513992fae31785730ada0a9e153823a97d318c424186449323264409b4be789ee117254ec7650e251f0e26386650f761f043e182150d4a1e1c54e4be58c622d325f1c1230866286a5f0c3a50ada15cc09282a707ba17b254ec4c70846189427d8a9d08be04bc28d4b71859a0d3431589a316e12f7e48a83a512892f76213844297b702140c2418d96021a0a0c4c189031a146a29ec2d30a7a1b0a1a4c2cd06910d2e16681070695133626685c70cc92f661fd83ff0a312f5e1b48365087d2f56538813b088e015c1bf4bd396fa2ed44e64bd191121f8444189cc800b00145cf4bcf80b604ea3a4c6350e9100162cd8004963f0b9458f82e6979b150c1b845c3811200f21a5c34b05cd16ee2e185bb0aae0f34350842701c6110a5e5c9370042005c00f87a4979313dc34147e392421f8a0d4c059035204ea5e3c61f0d092f1632c865b104d0d562eb85cf104d0d4e1aa83530d712f0e5d584410ef30f943bc4bc1897e146a5dfc041007e04e25dec3e307c2111a5ddc36f06e218625dcc3fb07fe147a5dbc40d098a14621f2c44107ca110a3bcc69d0ee2133a3b6cbab0d6e1af43b687790a0a108c4fb844107ca133a5dac36906ca110a5d9c63516ad2ec62e98672975f01640d9813a8eeb1a543ba8504975b06940c681349757109425384409753144c3474ba789f60452255c425097e13e425549eb8846109c4f58114974b1adc35c87330d2a109c220844307ca0dfa5d1c40107fe19fa1a8c65709fe0d421a7c657069e178c3404005800a2e7e5cf886297430dcc01e4b9d90da2e72548c63115212e7e192885e8dfb1bf43e64af3842e2bca5cec0170042007c3c44b9b867e2dc2002c005172d2e6624c864a972f1aa445a4005800a2e4e5c988e4972b1784311867e97270c944594b918a3e17dc2fe4b8f884a12fc220435186a21a0a5c6c3830ab12e2e312894a9713013c09d4b878cb2172c3394b859706236a3f1c0170fc52e0e19288a896eb26d45a1400596ea00125c0c46905fd2dfe07f83029653005c5944aeb83de2baa5bec041007e04da092c12508e52dd61928b7496f71c944da85fc96eb292c2c88b7511c12de627f811496ef0d141a3869e96eb23642e986730c26196432d8559165e0e0c2ce88d4800b0014388c71111392dce2e885cb104d2d264558b438cae0cfc4c34827914e209a388cb43114e19c432d86590cea2d242eb871096df23040108017003e1e7229ac6310a690016002889c96bb108c53e845f0e5f085436a4005800a1cba092c1250a1a11b24cbc0eb09921102397c68916aa0ae4397862f0c66232c46381b7067e265c5b8472f96aa1cbc5ae4b6b8cae261a5b2c53f0ab51cbe5b282b90d1222b44558657067e189427d872f16d52d965b28b6e96e3195c5a54b6f857222c431185e10cae0cfc34087c716d52db630986150ae60bc42394b6596ca2da25b5c68906c606dc4564b698b2222ba5b3c591122d2d965b08b638b3a228a5b0c53f169a121c1d28a610ada012c1788239046e286c2f6843307b616a45afc38b0ab12d7615c8689118e06dc32b833f06c61c944da8b4b0b3a232c45e8b5d130e23125aecb5716b716444644b598ada15cc15385ec96af0e9429f8a610ada0a9c2f6823b0b52))) (q (q (ReplayFast.packedGroup 6 0x234446b812d036e0c341208b3b14962d5c46d87ef139e03fc239846f084213dc522851f0efe1e2c4bd87090fea0b6c0e58bfe939f273c3fc47ef8be60eb43f783a918a2163c4704b5795f627c418085f313c6190c215845309de30da59dcafb13e20c042f989e30c862cea5a9c3010be60c1c55e4b3b81e203a446d8a171085278e46f840f11ba2b9c4f18abd8b3a218a4f1c62506160c1c410889d116e06dc08583430a3e1fe438a878a8be70c0457d88df0be6218c18583071042227445b81b70c4e0d0c4f188dd15ce042c2df851f0bf225f24f1c3010be6218c44e8307116e0b144f883430c4e2bec46f830b104206dc46a863f0c86235c4f188e10af2238c59d83a50e1a1c4c4bd870f16a625bc36e87870e4a1f3446d8363189e03c415d8b91180604ec27f898a93c70c042f98863060e22dc1a1862715f6237c1858821036e227446a87ed11a2235c55e88e316ae0ad415d82af1102174c104856106e60e1c46d80f113c61d743e98447098a31125abc9f10bc20c0418388b70686189c57d88df061620840db889d0c7e190c3f688d111ae25f41b180ff020e1c94395897b136a1da43fa8b4b0bfa088c329865509ee1e9c23885fb0c2e10cc2dc855b1576080c4694abd8be6218c3cbc89d18a20cb444045f391aa27c4180863f048216142c888e311c217cc3cb8b6116ad1e5e29f89f105720904180864315f6237c46e8ae70c4a306438786a50f2e1f4c4bb8abd034606dc4108309185a227445b85d306862d942ac87f9040a03fc5f583bb029d2af61808363184a0d0c44088b70ba60c242ac889d10420dcc1c38abd11b51e5e57d88df060223745738c190e0a14fc2fe8bef0686181445b83090f2e30b444e882105b6174c0788559070e236a60cc7ed11a2235c3c187cd0bfa2fbc1a18347068a194c32a88b70f4e0c2441081b70a3d17ce4f8858511c61644470853f11aa0c0431f8afb11be1fb446888d70bba178c2f9856d073a0e9446e8ae70c4a30b42e9855906e60e1c46d842308ba1d8410a899d12ea1dfc3e6843f0a3e2edc25f81a7037231725a9c42b15fb11cc602819f187917de2fb87a70ca61a024f1c2c511a2235c38486ad0e2a1fd43fc8b3b11c6088454b80ed05b600a409d49a1842a26743bf87cd17211e5e180889d060e218c0fa8c208f271c4c38787650f9a30ba3c2c46f155a068457e45c985f60bfc19d80ff134217f2234c53f07a6172c214cb6518321562180cafb11be3134214830108d20d1c27f81a70b7e147c2fc8c5b0e4a0d8a2dfc77f0f1626d44bb85fd0acf17d41b14301989a2bec2b388df081a16fc573848b090e11f441088d511b606dc2c785830b3a131447088e310c6148429f8c510f160c044408977056a0d8a2dfcafb11be103462685bf176e147c46d81b7184516fe6268afb0ace1fbc3bf897b136a16fc46d847d092623541d3858f0b06167447088e310c614fc62985728b7f1e044ba877f136a313457d856711be16fc46e842318be0f9446a849f104203c444e45bf890e23542c785830b3a317c47088e310c617fc301853f06021a0a214cc4d15f6159c46f84a509f216fc2e4877f0f0210a44ba88dd090e11f446a88db0b1e160c25f842511c2238c21f853f18261d9e1b985588b93147c28c81b7097e309a214c4290c4a13e432a8215136a117c4c380ff06760d0c17e88b68b7f13e42078c5b11aa1dfc24f84931042236c0db8bc088d3313457d856711be198c23488d5093e121c249882111ba2b9c46d81b70c4a16fc2f085790b92194c5f787d30fa225dc3b287870d0a1efc28f80ff116e17e44f182fc8b9317840db87ed11a2235c34986a70f261d9c28f878b0f0a25dc3b48c4f0d720aec2e447678fda234446b8c5b0f4e1c9462745bf91aa124c46d848711ba108c24f8821036e1fb446888d70b7e1d2c39a83a118ae1d9c10a89770efe313c3d3851e8b7f189432985df17de2d4c3e987d1074225dc3c38735189e147c209869e88d3313457d856711be198c207858f0b06167447088e310c614fc23486530bbe16fc6288881056a17ec3cb89b517de23742458301104206dc6044c518ba63142604c363181217ea2dfc5b90b7e2d94104888088d3238c470853f11be103c1d687ed11a2235c3a586930d4e1cd43c98c6315ce13ec245847d0746208446d81b7060210f459885e3055e313c630872a887b06dc20782bb00b60d8c394872d0db21d0c3c3813b087a0ed2180c33b068622dc119830108d215ca631c8e10a7e1fbc3f688d718c61ae40dc82bb0a3e1dfc3c5897b136a25dc62983630ae60cec1a183a7116e11a41804c63868a178c15785fd0f9e31863b485c98bf630942e44c5f898a0dd45db89bb937610fa62ec62518b227341d086530bbe2d4a62dc40f11aa121c46e86250926236c24f8821081a104c3f688d111ae08544da8c570d0a042462c83a10bc228845f783451887194c6214c598e7e1cd43518b770bc617f262bc4870926237446d862518ab108c22e4c53842e08cc45b86270686279c1724c5184122d92627c345055e0d8a626cafb0ace192a625c0ff02a9312606b8110988f10ac2284c458bc22d2c2fe86531661310e32a89cc988304840a84c3f8d721c6c19c4c3d986a143261dc5450c3130e644e8c37865e210a61ac4d908a52c661c484548f4f104c58c45678fde) (ReplayFast.packedGroup 6 0x343e008801b0ed534362e9865b0ce5291e0b38661148d342e24989669a1303c42204d0781c628f2682c65d170e19cc2e88b6e9a07059c0c04d0181120a2a0dac1b500b204e2638c975130631c267fc70919fb25d454a4cfb8cbe0c8267cc265050533de3308cf582ce0c7a583c5ad160d33ce040818499e306640b74ae188662b82677c331113533b635e86d1022933ae1a188c899d316142c8893f19cf2d8449e4ce583e6079c34b4ce38b36258424984609977279c3154ab78a8e080455b4cb388a632cc6584ca18186095a5fdc62717f52f0e0b381828bef059c45043fb87f617da4f5cbb5178510a631784288bb30e3c2ec48f3803223ca4f2c36913d523de00d88f68c3f187c4f2416b803205aa109c63704252fd62a48bf497db10142048570974b2ed45d24445888a2fb23b6c3ff0ed9172631285c897870ffc5e14be18c722f825b0c63716c1176601c85d898f318946504c338bfe31e2468c62519750e66468839896af10045ab47a787f61e9a34cc0430d3118b63168c32820b0104082450187fe1402479c30511e52cc61ff8b309957082c65549eb808227aa092c639024923de18288f696db18e45b64a0b8fba282a3d7ca2d0f5d32461838c90951f006c54742698b9a09a20b5c66102d52c3e15f8b0e95bb2b743724ce1860e30ba109c30704252a0e31c8a828aeb18bc2ba44ab8caa12aa5c6c53f1719337e3178b98980f0cac60347c9813e1f2266bc49119ad325e3198c96950b18e45424cc38c72330a53bc88b14ed2c8e4998b22962f2c5c4724c778cbe31da1d5c04d07550ea602683a891cb0c044724269840a09a237fc6df0e2a1bfa66ec26b0641336e1c384548faf0c2c03981570fae032c1e3497992f204d266cc4d309be008266bc611138d33562c188a2995b160c48b419d88da11bc30b86150866049c4d58b1516b206746564279928210ac4a540838106004c01d803304f209f418f80cf07f205dc0b64c9b834212d428643d989f62a720b5c16b003a004c1ee83d919360c82669c60f0ab532ae1c58cab19461582668c2330c6e303a667c5d305152c3e1038b0e983f18e464649cb8ae2036e06d85b1945a272a214c53f0ada2d641e985a908510e9e29f84a3074e15b45ac85b10b52307c2ac4ccd809a0e9a665c22f06ae0bea664c65d0ce5331e3c385f2998b13ec2f94c6b8c6231aa547c01d151d330e219812308ed32463198c910c95330620881b90a4132fe208851e997b058c0c14cbb89f6261c301845c99730bfc0ce82fa996f20e465ac331103932ce27684db002d32c622a845307da0e5a516c04900960bfa160c255145a0b02657c2bf00c6081c12e4cad8b660c8a655c06b07160f0a646c0d919191aae119856f0d560bea654c623068a17a43404ca78ba609ca652c5b90bf5328e1f5841e95f706c42648afa8be3131c27d86510f821e0c3e686650a3217c45f74ca18cae2d0c16686fc993f12f43384c9d87de0e6a645c33b14410ef6319864b0466096c1de857101b6322a64dc2a104e50d4e31383530d72326627f868295f72bec28d423f949208fa56ec3cf0806101456e83be888b0da41b28444992f18e427d894a992b06dc5384c8d832e04a2644c49508b12f7e00a823c95bb00d41cd4ad197be21cc2cb894e945b095406282588d570bfc0ce8b3a842708cc355821305f6192c568823305522d4c2b9804d14592b46119857515a228b61d3849f1395084e355864b04662b740098019003a0bfc17d819d145a15d42b78c890a7e096412d821316170a6c5854a2d8466036e17d82a905fe036c5a98a2d0bd91aae1198a850c96324464686ab0466324e5a98b81970215ca648c233170215d2647c53f0416080c1b68572991b192c1198b811917011c1198add0aea15cc309854705fe0bec5dd819d0552018c0574c89877a0e9a594c84d1651321e4dd8518990b18bc29f857316b215b411b865f0b5216cc30c8b650ab20c8c06e803b06dd320e30e89e106860632640c42b08f2270a63fc23b0c6e08f263ec9330b9617445914c7b8c6a0e942ba4c798842180c5e484ba98ef19743308bca98eb0a8415281e098e7008400f801707be2eea638ca990cc903860fa82cb01c20b6a260c4c109f2146a637c40f0a31288e1828a228323055c0c881528f2f0c0447287970b1a2382597c8d909ba2cba3cbcbf111ce0c0447287970b36218a3cbc30111ca16043cb88e2965f13c459740b3816e02cc28f4c6d881e262a635c47d0c9531a6155825a91ff10ac23e84528b8f0aec2e388fe98cf0e7c23146998436086434c4c65842a118a5a6c62f1699318e1b9804f07893186291845298bb06dc263851a9863261c3e987d10e2a1d946184c5b8d5a1f4a62bc68313a6146a629c42b08fa18c460289a7033e114c626c4ad0a1930f607180ef0d2930de4ba843e985f18bc3254c2d83460532613c0ff05fd26063198980984718cc183864698430c1c4e04c1f8896186260cc345068e27325ffc4930c952d5e2f185df13992d4e2a285ec96770aa41ad4afb983e1e0255ec0d3022127c63c383af087d0c061808bf111cd278e55a899f08c5235e31b8237060523461ca85d107da1fbe33987ed8c26156a2f9c40f0a3d0c0644e83010be61fb4410830b15791fb65a988b7058a27c41a1862715f60c042f989e311be103c31f86430fda)) (q (ReplayFast.packedGroup 6 0x15e46a94d5b8b06221a6a9c895065a22c2656ccad12ad26ae00e8437030a060c3e481c7033626ac061846f07920ea2688c3f3002a00840b384dd1a2127ce49b83f313e5352610182c0948f151c1fc862f045a2fb42b78a47060e27cc2f5c62f0a8e197430c865d0bd5291e3178547045a15cc2b78bed003a291c32e87b90c32345423285b10bd727a42f54d4398d62ffc6664d219972332c0574ab98932120c6664a4787f227ce44c832d116917ae2a386150ce612bc278802104e233ec2db85eb063a05841ae43f39aa605a2175c93d01e220ca133c1a306c505a6175801b148e099c0b48d491a86356c55c89ff1a4208044f9828902c20fca690c169148e099c6a48d431a412ae655c8d209ab7350c523826702d2352418d816113e634826a1ca4704ce05a46a480c50662350c4574d578c0a0b92175ca47004205a41338cfb02c227cc6ab8d5110bd0b8e175860105c5355e2c88d569ab325dc4cc4d579aa2291c13381691a9222ba6a9c267018a291c0b48d491aa535562a382370c6e15ca6a9c33107f222bc2c8885e9aa30cc40624d4f8c4a22aa692cd25063935364bb83629a5f18bc2b740c582d2291c0628d2f04ce353455c887b1a922c2a6a6c01b148e099c0b48d49018a34bc585887b13e6058418d832113fe31dc1f9c3f3030113f621184fc8e3b1a5c38e8338818b291c13381691a920a2410080c512b6164443d43c192f626d45fd8abf0d050a7614e85ec818b1974339826702d20a1c32e828904020c7414d82c3019a0314190819903b201dc00a8a471a92007427484f1073600842db866f06ba1a3c2f786330c3210dc1e08d4b9a96245c2ce88749a9716442c788688783121c1e04d3197ae039434a4a498d221ac2475c42b0c3101ee4ad859512c101de03d83f902d229246988077148e099c6a488eb161716444ad48eb866222bc2ca88b282d3291c046816911d50fe61168ab680f7291c03d88eb011a099c18d816113e60fe4524cd311a5127ce00d8ab9057e27ca1fcc07b1612184c52388eb0e9a13b430a84570702347a03dc169003601ec524819907f22c2c55c4d3b915e280e2bc88b0900322bc198895a87f3291c13381691a92348a134c4ed07f101ee00d8a4704ce05a46a489ff00f6348a114c65d138905e62cd896080ef09a403b801b04ce124c0bc8615063a185c0b4880103aa0c840cc8a03050e08a468ec7a90add08a603b8493148e05e430a8267063a05a46a482690c2e08a46914a5189c614ca501c49313fe0a6c05780c5019a11341e4480184d201dc24981790c2e099c30a831d02d208a419081991a3a006c1418c7503c227fc05780c510022ffa226c44d030920061768a0314a20c32114c26717fe080455c824f03c101de523826700ee123c4008615063a05a46a4861709c634746988269045234ea6a4c20513ea0a22114c267063a0c840cc801b0a2208a44ff829b0a660334057422984ce0a1c14181d5045134ee69d8d479a6a257a69dcd3b0af222ba69dc3310af2256a03bcd3104d234ec03b4d458572217a6a1c57f116134f643d895b0afe257a69dc4971a4f1a3432243f5833227fc14d80af018a053c0ab82ef140501de03b8b091a3a099c18d8c8d0c9e34c41fa8d3b1a4d1d3610285d50e99349e68d8d27068633be67788ce9a4f0a0439289b5130e349c4a64d3b91ae34ec69a833119a90fd603b8b0904ce185452388eb05560fd23e3c2b910e501de0b482670f8e0a240ec8077003627fc52483191a6209a469e4d41914634fe2ce885e9a7b1864346818508921912693cd271a5b19444c347c78036291c4fa807702d227fc5248199053602bc15f8d310f8d3476215847d02f11f1e67187c685030a041b14ce39a3e163c43a4a4984ce291c0c08cfb09da00824fac5cd1a591f1e68e891c850306dc65b42298c3227a42bb842b199905a6133801b148e023404280210a9233ec32f819913be0d7463a82a9050216da03dc2670036291c1008ab913ea0234010854919f631d40b4407784ce006c00a8a4700f6080455c89f5011a01dc010822919f605a60cc80ae80f70cec698826904ce006c00a807b149205a41ab80af010a27d414381d503b21a34322847d199a15cc68b8ce307d6033c0d18d370f8e34ee48e8d398b06257a69bcd271299338e042841d019e068c6718d270f8f34d43e38d189a6b0cc445847c785721f1a699c9b514412926698830d149134c6523865d09de19cc697c5d70b9e0082524c2690c831a34323426984ce291c308860d0c6605e418e8321092e124c32081991a4a09a45248d2e93c721cc434887110f6218443b881909f60e7c08589e29a5f18bc68f8d16949300545248ab9017a01da134c20504d2334c696c5d50041345e43489898b0621da0bcc267148e200468b802111d6152467d865f0332186431989891a4a05e455c862f1a4534ae5a588b09a531abc42f4d27866222aa0bcc17908a5349614d835c9a4734842c8858512ad348643a857910ed26261c38d229003099c00d8a4710023484102854318ea348c1c680210b9a33ec14481991311348e2a1820508a2157c27685cd0041348600a8cb09003291c584880111d5347e2c8859d122d347619888a29a37255468cc3311159345e1c084ed08a13456245849f1999344e33783f30ce134460bf8183017e02421a6c34d1429) (ReplayFast.packedGroup 6 0xcec1a283470cf62ddc28d86cf097a04540048591174a1bac18882fd11991bae391865d0dd51c8e4a6895f119e24745b0895a8dd719cc3758723085611f4238819b063d1c8e4468bb112791bae4a385d3111d18fe300805701da04ec4c982da8813250442c84ef12c10f8e28d83e30a3d10164a1885b09da136c5e5440389de13642758b2887af253447f8942879f10cc64e418b8d5a25dc17f82fb01fe0cec09c8363009e31a2093c617074a11ec4ca8125095a293a056c331065e0c944b0885904522392055c37714dd00d601a86230c4e24bc4f988c0806b00d4499818b0c7900d601a892910da24dc1e788a7065e0c944268d1111b100d6093886d126e00d420280ad01560f5c1e7840909f6100c497863f13e615d4317856d125623041ae822d0a6e184c3c9882b0dd623b448783931242103c1bb8423190e31e425e84c911b221346008673063a1c8c2ed8067108d1e4e201892f13e62304093810b0f2523b6317830b13791e4e201892f13e623041a18405081215d410b812711da1cbe27d87928807049c01a84050806160c48786eb105606dc397892109260f1c492804f1182042c1a1813918b62882397c1270b06243c375882b036e13ec3978a210fa61f444bb878706c626ae2fc851e8e5f049c2c1890f0dd620ac4d588c10c6600d41838423036e13ec19d82fd01fe1cbc07888a6935713ec1a187bf133e2882492c30714851bae01a849f1355049e01a89250c62049c18586478916192a093c925006a10240938c91060e191c49744078d122a42093c9250c62049c24386ea824f101420381268dd7243c2c1892f0c7e163c495418b880a10243d5897b0dd624cc0c5892f13e615d410b88ed918216c4453418b8dd624cc3d5897b006a1014203818b060e0c2c46088a710560b145fd83430dbe03fc492846f090e358a0c5c6eb1266062c492864797ca358a0c5c6471252062c46087ab136a0d0c510464790da24dc37589330d122a44492818b118217843d589b512f60d0c3408605143e1b7c415418b8dd624cc319864703151fde34486488c8f160c540890e83171bac49986330bc221b449b87b30f0e1ed44bb87ab136a085447687f71056191c3448929036e192c2c1890f090e2ffc4928921189e13ec5f78a210d0a147c329865503161e9a323c6eb126618cc32346eb8dd6229a4fdc68f0cdd222e34789c48dd70cb4445886d079e0c9446c8c770c760cbc426858d0dd5129e25386828dd724ac4368937176227b4274868e83fb00a44c5400f801e1bac0fe486d8662229a01ac03510d927ce01a886d04662fb2372c089030500c60bd803100f10f5617d8c1f05f100d601a859b126500d612089fb114e33ec6b38035080a144c1ea84090b3a243c24381250c2e2c546af4035924a35746b282410dca1674487803513e5028e3018b94806b144c20280a3080600d450e49f393e62b72372cd5d19f6090432186e513e63522372cd6509f618946ae882b0dca229c31988ed0fee248407884bf098a0ae45ae80ff02120bf419d89990e4a1ca44da86d90bfa2ebc5ab4d65914e359c67d46e59aba090420280a308061644495863f125e35942c186e5121d35964538cfb1aca359e4948689066224da6b2cd5d1056229c2c184fb121e124c49084231a121a943c181b70a3535766ae83091485358e2c1890e9ac3108c27d8afa9abf16144974cfb99f6229a6aec49f1a9316744874127824e11b2372c3bf0dca0e2c03a4127880a02ac203812699f70cc467d4d1198ee107267dc9370c760f3c192832d11ca222c63b866f0ba6164449549fb8b0a27ec497412788de10cc0934035877e00d403a4ca183ea1c0a2bbcb3d0aed32760b18c0105de037a561c1b90d45296613d8320843b08741714a47840e34021a6c2cd0699285632e831c93f7101405684090c5e15b45f68547047527ce20280a30806124c1df86e5071201d24d5c0730dc918fe20284090c5e2b0a2d8c2c506862852225c33b1a590956183825483bf13c426e8020834327cc32e8a4700e218cc0d080ab015a16c445341a180e218cc308860f0c7e077c101844b18ea17442e5835d004206843ebc4dd0bed18fe1f9865d141e0c740b381d703b609c413680211a2618fc160444d993a0efc4fe80c71945077e1f98d5d1ac901c632e80710ce613c4225844d1a22152413885b703be0c72226c44d125d112e2a18a5880e3197420e8071125e197445380ad0156112c2d8c35d16120cb4445444b879e0f5c056844b0ba611362bc892a889708ac1838d490bb5107634484e90ce1077e15485ee80e319740ef8d1104e20c7467d81610a9218641ee83f3002a00742e58071086e3274225841d06ba02846518d651ac614d44fd84870cd626aa225c015012202841ae841d860e2f946af407183be34442e5827119f6058432e831d0a9218641ee83f3002a0074277842b138a01c404880bd02ea02841ae8307045616c424b815680e310ac1d5844b1946107403880cb092611341e2444b88560eac1f980151ac20e5c226844b078e1f5c03881c683bf0fcc32e83d11a2613c434486730ba20fdc1f783eb1ac218640ee81d903be0c7419081611abe006c4fd8185038e27fc6504d61803a35846af8bff17ca10da6b2c893065a22ba6b1c5790b1e24626b0c3070616190c4d5842b07560efc6afccad1abb)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac13c86ae80d7186c032806b0c3a04944c883bd84660c1c6488ccb1925049601a861b0c3a1894032806b060e04b4119812509460ef4192832d11ca223c66582bf145a32e4057412588fa350c4e5406b84f221cc13c80650c4a21c4243847d10de09e44358323064a0cb425e886310ba24bc33440658c4a189c09288c500ca307450e40658c4e049450e862700ca049446188c70c46232c13c88610c4a231445f861d025a186c1918325097a132447288410cba19cc03588bd089b0cb443f8c51033b163c464406b874a06740cd8723089a01ac1e280398072060a391c53f170e2d62092c623024a09e430d89a68c03031c066825a824b04944de827919c21aba092c27900ca3384435886f10e6049425e83238bfe342435287830eba1ab44bb80f104f218040db8c4f14fa1c8c522813b0a42062415d8c6c824b09e467080650c36188c313862510da1914325868d064a218c32e81250cd214fc30c8431064519a66718868864711a45ce82f18ba219ca092c3a5024a185c2a28a1b08da0bc4177819b0ae20c8c15185ec824b0e9458a8b590ae616cc17882ed0646066c57740658c4e2a04032812509c612b61978840824b0194313861b0c8a2a0421c868d0cc60cbc31f40659502188c313862504f221b4215861b00ca0eb4334887707520c1c60289d1095a148c0924669950209e4670866909c62b46197883a8cd3186c31182790c4e189443680651502163c3344aab8cb230ea334c42b0c8a2494346866910e92a0631186270c4a09e447f886c943b0cc446749f38662257a093c32510c501964f9812718d61914492806510d127ce43b8919060e2ffa093cc6b124a049c43449a790ee243e183864a90db21c44a48ce11189049e09383a510d9236632c865b164521b64d382f10ae50e9e29f8c2f18d6350c5ff83a70b5f012c2b945098a0e135c20bc4310bed101e23e8d2684f30cc413c406589062f8c032803509060e9452d857114be15cc2d780490a8e0dc400b8385082e0efa032c035074a2db45f1804b046e08e41788bbb15de142429380af00ca0f1a13cc2790c4a189c311861d080e20544b0894d12be233c46c859d123a0c944728b0b109b0e946178a6105da3212203c2790c46186c436840712a21a24539859d1231101e13c86250c4e101c4f9890f143a21344634a1d880e189413c89f3183a243e13c86250c36243a4f9c9f30906121c48a8597129e28bc2e98921865a2242203c2790bfe18041b98407143a120c23e848712762454078892114dd287631289f3928a2ae424784991226165c2148946880f09e4312861b080e243e4878944880f09e41208627025a27cc463830d080d27ce13c89bd109b213458e49bd8d1227524c9c65d13230c94472498d864a237a436c0350c4e1874466812d04820c4413c895310da186c1978325065a216447288970cba1bbc516896b17b6277a49bc38b06d524ce192832d11ca225c497c65d176121b613c86250c3a21b446c892f12a613a4495492f897a09e431286230bfe18044978951128a11f4243893b122a03c468489218b2e1d74196894f0e12224429f8920925f120c2748929865e214246cc96112aa120c4a6486d897a189431386230c3a21b4494881512c225344af88cf065e216c27184e709ae250c5e585450b22256c61789d50a4624bc48e805d11b203fc1968aab113210cc2e68c150ab524be53082f115dd24a6274861d125224ae19788589253186c487c6890c892306197885690db12f413c82410c4a189c311861d0bfe180430d895112a62554463886d11820cbc42984ef1276165c0788d090eba0cb4487894f0e12224430b892185b6174c4c6490f928a049456889d50cd314fc334861891b317fc07889911a11230626e88a7865e214a436c2790c4e231c30e89530c4a25143118951122a21365b0880b8b22253a375c3dd09b2101213cc27906621baa13cc80b04f207d40f186230c3a25744a08959144e211e2ce891a8dd7202c37586250c46211c40586eb04f207d428986250c4e187430d884d1192256c4a3893d08560c94472865d0b3a18640938916909b07bc0f1853f16ca15741f783d70ba6172c4468a770cb6266a423c94911fe24fa405c2b9036e03c413c880b0ffb1ca436c87fc901706dc0788279101620ae3c586ad0ff9202e0db83630cf60d1c1a280f104f2079c0f981f51772147c405875d0d5a20aa405c0f10c4a189c311861d0b3a104c5d2880f10161fa43ff87f316c2201a415c1b70ffb091c09d4723836e17fc684875d0d4a25dc3c188468dd709e40db85ff097a0cbc37580f11a121d7435289770d5a1e0c09d851b048a20aa375c33104f207d412086250c4e188c30e84090c7e167439186eb09de214442b87fd16c2212231fc8cf118613bc4204279866218fc07480f10c4a189c311861d0b3a09e42c884090e461bac277884910a2215c4208b6110a91bae49f86eb1271211e28d882b8cf60d8a13cc5130c4a189c311861d0c36164413c47938d1e02b2375c91119ce230a13cc59d04f21e4c47f86eb11851e4e49c8913128e124c1c384588dd723fc674891084f325744a588cd04f2250448d847b024e2f8231fc1b70c7e0ae428982410c4a189c311861d025a180430d832505b60cc447287070e0a0cb436e89850f0e1ca45df8c95026a2cb45dc836301fe) (ReplayFast.packedGroup 6 0x4640b180df1b362aba6d8c8b3128236be21180f49b5b1a3c1144dab916621e41988961105f1a3c4174da9946220441f989df0f4206fc0428da782c605ea6d2c119011d2db624588b316da28e25d0c6370c32368c210806101022e8421f41e1846e078446b8bf5062e367a6d1cd9512e202ba6d0c185007a13c41c94d958c6e08e41ab830296db122c459812116da10cc06f832511ca058c4954b6d891622cc6ca8b6d0f41367e01a817e9b2b122c4598d951255367634789ec9b2b122c459832d112e04840448d949b37052c6ccc1bf0f5d365631b8d95030a2acc6cbc14b0f5d365666c8d938cb236462e789fa96db28c4197832516da2162661c4330246037c0cd8cc2950310cc0918a8101bd363e26d84ed104d35962a38d64878700cc01d83c29b1b19744f4866e9a7f019469f4d4f80ca353a6c5c16301bd03d607a8afa9b13175c1454d73802e00846b94d87897a146a6c2c0611b0706fc0a7450787be141a032c61d00c936061c8845489e70fb42794b6d96da23922afc391041a157a6bfc627119d35f6311895e9af718944a24d798c4a2532324c3310c9225826bbc385164528ae1048a2a9aeb0e0c2ae4d73803e1e8a6b8c1bf015d2fb641d8bed10b935be18282fe9adb13bc22c4d6990220cb419288971ace23926b2c2370ae528d61158a349abf082c040803c8c8f01bc0fc43a780de02ba0fcc1bf02ad01960fc80650c4e2332032c64300ca0e9c30d848b0c8e0c2c32546479882191c3138331119e0c94180832f0cba10744204c418c46189c4654a9189160e9452f85710ae6046c0a185450a8e28141e383c50bda0e14487c0a1083d191e313886116b6189c3238065074e190c245861b0c8a1a3429f83250602197430c842b086211a45b7832f0ba221046738cc88c8f21843218bb316b5190e313862511890e9e313881e83f3019430d81f9074e20dc3118625060a25744a5823314c511360338152874f0c1c032861b074e191c03283a70c36190c22683bd13951136183861b0c950e9e183861b1abe08cc1d3890f04c734542b9857105f60aa45a941f983f2098c51c862512960c94226426383f228e40fc826310f220be324864d8b222562324c32d064a225c4f788e484c71a3c0fcc1f904c619246b4849d11760cc431281c118822532324c26300ca1922131c1f900ca186c344826315221fdc24e83a78c4a20ba131c1f90d120e9a0fcc26303f235946b486250c9a35ae198894c8c9b122c3264d6980ca28ca6b2c06503f219261848a3283f3186c1318d650c9207e424589c11abd07e630d826300ca07e26b2c263074f019430d830903f30cbc1968325102e206c41083f30cba19c4689866f09ba173c0fc42638d1a0e9c131861b1aca18943238b2b10e1359e55989de9acb0e9c03288191ac7164441943a784c601941d3861b0c86357c245812117ca0ea43c24d5f8c4618944a446438c4620d21d3c61b185e0e9c321849f1a2a10a2321c53f185e019430d8625064a20bc4108b4d0cba10a42328618874f30bc24b83a684c7019418486431032188c3128835105e357c17782ed0d0e098a6afc32f06620cb419288171072206c410865d063e031457b8c0102ce1e8c00b8d5d8bae35462788cc888f3134c23c448189020e9459e85728d530cc43544d49865e0c944214d43803200443c84d218bae09ca688c331102933ee198894291a70c944694ce9864a236a673c4dd09e22dba66cc4dd09e22c8a659c4eb18e5327e2cc858d122d327621c840308092c7611780ae932b10cc30c447989be11e458e8017003e0db44ca4c9388f231a46234c79802e007c010879498e7007c00b8021004531b62cf8595122d31a61c8838d07be007c010836a98b7007c01080170f21269e27689a698770e3422b4c1f80920134239425184a20f1a60ac6710b9e13743f14bed89ba173c5ce417d897a05f25f1c53f04121572575c4bd08b107e600f83df002e2eea0efc1f915d6217201ac03503bd17ae01a85ea97c300d469043f3806a0fca0b4c03502d12db601a8d5096bb00d465949f5806a27d21fac03507e92c7601a8cd8818b00d40624077806a01da56ec03518e51e1601a8784802f00d400b401f806a007a479c03511e523ee01a88fa91ef00d447b4021806a00824ffc03513fd1ebe01a87ae955b00d45564a37806a28da4efc03513bd02be01a80ae92d700d44b54a81833611c24e5c63b132126f6198846188c221ea4d3c38f08b122ee197886d8662216a334c6711a2619bc20e84d51652173c41e4507806a2bdc45d80171775128e277840304d620f2092c0f114f9019630e8065024a28e2226c44d11c9049630e89910c3a0194312894b024a113632e832d065e225c42c84e90ce6173c2eb8b230647141c20b412580ca18744a9812512620c8c196868f097a2c9c44b42798d1e327a092c61d00ca2504312894b1902187403289410c3a01943c9406b89b213ac59140658c4e01ac19888cf00d6189c0328625118a121c45e8623119609e4226886080d7188c035833112be00d4311806b00ca18944a4848312a211f449f827910ee0c1c496861d0c360c94196832311ca225425e84c90cba332442b8a2d1762173c0b489df0a9632bc30c8433177501ae03282790c4a04b430d806b09062ae443883070466272a035c12500d60c1c34689c0824b)) (q (ReplayFast.packedGroup 6 0xdc445583050e6b08cc31b88a90e6a29e63d589e094c71634457473589f608546138bc681f7034c07d43cf846618dc53c8986822300c41928371065a030431e87b30f0e18ec0888735079e2e5c57a86ae879f0cb41b88735092a36b41e74735860a08cc31b8ce90942223455b82ff00e6046451182070f6d044631e87b30f0e1eb44ba87ab060a08cc31d86370ac60b74096843909420eb4039811104b60af415f8b6d009a32e40574371860a08cc31b8a62835f06bc65f4031818218ec01888ad0e6a24ec31b8331064a255446f865d06e11cd621c88ad065e0cc4192832d10a6255446f889107e61cd455784891b652abe439859f12291cd600c8011004500c6060856305ba04b401883ad09121254557889f114a22ac45484fb084618f43d587ad0f6608544da89750f0e31545e383a10e721cfc39a86d30b4a33c4624c51b07c612fc35345a5936a194c5f789870b4a0d1c624879e955f00c424a8489075a03042b182dd025a18f43d587ad0f6608544da89750f0e2abc6aec8bb065e3524196884f1076211442588510cba20f427d8c55178e0e8439f87350da633c428d84bd176216546df4aaf818218f43d987870f5a25d43d589b5042a00c424a8489075a357406086370ac60b7409686a919f60fdc19883f3121224d44a684fb18aa2abc5e383a10f4a03fc39f87350112366c369818519e2361a6d1cb4518ab13ec62a4b4587fa2d126aec031065a0c94060863d0f661e1c3d689750f5626d410a849509120eb42b182dd025a368c435886510de218c438885d09f6108c5e3845d07421ce439f87350da633c46ae851b07c60cec25f86a70ca6261a6d1c59b018135763d58215092a122431b8d5d09f62f1c07f8303009636ca6aec65d063e059c57b8d5d18f1365e2eb8cc89b1b26d410a836711a223d2562c041008a2b143ff4d658f661e1c3d589b5042a13ec4c388d10c3e1464329865507420f845fc4111865a26d410a888f1106222427d8423178e11741d087390e7e1cd43698cf10a360f8c25f86a70ca62fbc4c385a5068e1e7c165811099e3108c0d38361157a261c5c783e50ca61d2a605c8bb174322d419b883e88970ae443140318062030422584498b32228a156c69f16ee0ab41b1437193b213642758449155618641ef80170042007c1b8444b865e0786424859f107500c60f08b9703c200c40608637174222d4454863d08fe1eac3d988ab136a1e1c27d8d2d07ee0d846c3844a9743078401880c10c7a1ecc3c383ce8897369403b8ab30896277c30a865f0cc2115c1b5838f002d112e0248011009620543ca844b06052cce04487b6879f18dc67d83f7066211fc6d280c5123a25343d284fb01120f3c55981850282365a1e7c4bd18dd078606081e1079e217a0f0c0c103c200c431d8ce90d5e0c9457ac68f1815078601880c10c760784549cdad10dd07866d68a928063030401881e087ef290445a833510f9078669481e1079f167c45141e1866205962cf891c80630304018814b0c7610e4250812103c2059446b83cf003a196432d8cf11b3d0f3e2a384a10c6e18642328d6482cb0304018814b0c7610e425081210c6e0f3c2198aab01be059400f84f1030a0fdc566c68f0ce91abe5258b32879f0784060803102962e7c35783cf11a7234c3cd43cf8cb6196400b808b89e2022c0c241e18cc600c40a580c10c7610e425081210c6e19741e78acd0a8e08dc06281e10c3208442328af50d1e3632566c63b0c7a1eb44ba8ba10cba18dc5668bba974319740088da30102061425e84dd09e2005c2a28ba11b920844135868f0b9e36342db4dc98b9627ea1bcc379087d02f60d3851a806302f40184b9797e22e5a018c0c10c7610e425081210c6e28b46cc82ff05fa053411c823700620d6c0578aaf00c2371e3cd8da786621e9205ec0c10c7610e4250812101791abe35788a3064a2352357c63b0d1e19c433784dd0b2e1abc4578c13864a2382357cb73064a304a05ec637145a366417f82fd029a08e411b80bd06b600c604f8199006102f61ac865d015e018405e8da71775098e32e866e81831abc13188b30f26098c4a980c110b2371c11284fb1b61371e1318305046618dc53184a09b831a943c18a8681830c14119863714c6098c4a08953060a08cc250807304b6098c4a5842309f6204418282330c6e2db41ce845d133a1f342f88b4312c223945f08d990b9203042ee81850ade151466c4b6d8ae615c42a2829c84c70c14119863704c51abe5b68dab093e350435788a7092e345424f84291b813716197884e9b87244c6d788489b83127c24b8d1f1b6936fe4a38daf10a936f6197832d107936d6438886f107636be27d8dae8d5f125c35788ad1b6a36ee19889549b6b0c2431b8325060228b41968db311211abe24f86af1a8130de1bb8c3693e3108c3e587d112ea1d944f846af892e36d43578309139618dc5168db31b730cb442e4db78852338a6dac9cb092e0c2431b8a2d06620cb46da894d1b66223a6dac32d06620c2431b8a2d092e127c27d8db51b662cd26dac6370612366424b849f123a250c44c83f3155e1e94044818502f612f418c8061029a03fc3428215081e1dfc28c431982c218dc51689df015e0c6411c82fa9b3305046cc4db38cba18dc4ef8085037e0fcc32e8ab302f613742788163086e2eec5558016955f) (ReplayFast.packedGroup 6 0x2c7419d86830cae23543ed88dc90db161c45142f3860a09bc31e87ab042a26d4179814d03760c9458e88d511ba0cec3edc39f11a10bce3d589b5060a011c033829714020cec3418657162d0a5e1b787da84df01b4480425b84b628ec12d80310b02351a136c86d107d096e21c8271060a00c452a807304b603fc0248119023a0504565895d044a13ec6d8868510b208544ce877f0f9a2d0c472865d05e602bc1178357063a09b414b826f0f42094c66c8b3885e713ec4078905126202c45108b95176e0bca565ca5504b600c424480ff0b020d6a045c31f063a059c136826f18f2022c3ca435b929213ec5e38acb0c790bce32986551831096e1388a5500e610e41828cc306b6089464b8db110b205344088073060a06fc0dd8b1d05e627fc12d435b99862954244803106b637746f58bc906c230b66ee84fb0c7a1ecc3c38df486b7330c1388a5500e61224182835b06760cfc4968ae70c7a1ecc3c38ddb097a30b428d492d860a1d6c58e8901837e05321adccc314aa12241d6803106b6240449689490c7a34cc6b2435b84e229540398305029a330c1388a5500e6122418281a3037e06ec58e82f306b6159652b80af0032004400d879509f6108c2b28df58a3634ce25e8dda998709c452a8073087234cc11284fb1b6221641828cc29a6709c40188d329be722c46f8c32511c52c7657c8b1d05f10d6e1ad829b04b5370e4da8d998bc217f2699c48900e60c1417e833b198637745e48dea8acb1dfc10a89b508ba15942fe4cc39b3205325e4cd330c7911de2108603179211da52ac03104e2330c52a8dc3116537be3408ca90bca2cc26f6c4c90362315c30180f494ab09c40188cc31bd6161c52a4deb918222c2661c43909420ea4115418d92ba238c32b833f031a18f2115c1210c720c1451682fd05fe3664661822b054a0534033806d11a61d6c0574763873e06c4264876318a937a61cf8c548b93253419b885084e309c401885c912a621cc4a8849f0b1624522e4c2710062172445988b1093e3352632c4c718c9172613880310b9228e424f89f30b06379e198891c8b9309c401885c910f2127c68b45c984e200c42e48dc3065e378642c8497109d370e197885910ae122c24f8c278b06370a2e4c2710b9117a632e8c268b9300c4192832d11ca20bc2458de1093e17242f4858b0fe5378624b89dd127e23a62c189108b930c94472832d006237842f4882f0b92127c2c5890c8bd310e432e897112ba22544a483090c66127c0b486ef09f6108c5168919047a02bc17f80ff02321a145dd8ab30ec212f426e84f112ea10dc00b843f0c320ddc2a089568b9300c46f0832511ca0cb4417849f0b92160c47445c98872197425083090c66379c6ad842309f628b40b486ef13be08f405882fb05fe172419d80ff0bd21a145598761042a267425e89750efe1f3428c851b087e261c1f081a71885379e2c589129bc3122c2448dd192ba162c48d4271806209c44588d9f8b12217a632cab507870d8428d427184e234a40188271078523d61b3836911ea13ec22e43c3866216244af4271806209c402481210232050463288ad114e0eac31d8325065a237c448865d13be05a40428ab3004605ec27784dd09e2005c25085cf14ca2bdc4b680cd078531966cf8271024203fc0188dd110ee217c4388db509f612544f088690f560e7c6324dd18062374401882710242367c07f8de713c21eac10a8ddd09f62f1c6e24d9f84e2048407f863b0b3621c458084fb13c22a4c3d58215178d09c6018827110e616244a84c27806a309a0ecc1d9184d09c61388dcf04e2367c018812d1bc2379e24a8ace9bcb215c1cf88489bc7010402284629bc318ec25083ad1abb0b7431e87ab0f661e1c3d68975136a08542c48d5d1161377e6e288a89bbb24a445544758cba2762138cd9f04e211d4580c86310e22d0c58089e088eb00c423a833f0b12238a6edc60d13b111d631e87ab136a376c27d8b4308ea17f26edc8ab184b0c9446e48ef864e3092138c03111de05a42cd8db910bd00d632e831d04e200d44ec4bed9baa22a2477c65d12e2367c31d80310b3621dc42f887113c21eac4da832d10ba1bbc5f68c8b11dd2fb642e865d02e2052c5728789011206144fdc4f117da27ea6ecc35705f20a7c18e43a7808e0e9a6ebcdd311552b9600c816315ca02ba6eac32d1119374e196888e9ba316244584d339a661eaa6e7cad110bd367e0188489159d076618181db0639021e32e8971003618e41768357015e07645fa8d9f006a059c043818483b3197410881d90c3210c46e78185170e021e04380209b9f19746e4803498730ca461c4dcd9a9220fa6e5c78f065e1e6a6cdcdbd1b0f21f4678c333107d32fe26e817e984f0c0c18e829f04792db6154856e956f0cdc4aa40c18d0217f432884fb129900c601880c1115a0dc40608031100a22b418282330c6e0cc4192832d12aa237c448865d05fe2adc4ef8119022332bc01140c1806203040888371060a08cc31b82ff028a2abe5578a22961f0c14119863706660ca443e889d156e0bfc5168be102322c3c3cd4371860a08cc31b832f065a352441e82ff156e28b45f08119161e1e3a088c0c1006204441b84aaf860a08cc31b82ff0232323c5314371846618dc1b88aaf092a228c6668c0f15eb164c4574ad5879e180c56a82fe955f))) (q (q (ReplayFast.packedGroup 6 0x1e601b84fb087204b403c8081012336c442c408189f6116c21c85630c7a1eac3d982150f0e31544dc839f1aba20ea03ccdab006e01e46cf860d0c7a1eac3d98787136a09340b8832d0b1221ec4fd8dda80f300dc31e87ab0f661e1c4da824d1686158c2c4887b10c6322c2f44037806e21c42c4894a806f00dc038c85f0b1222ca037c4f9178100de01b892b065e162441d4037806e264404880378026158c018807900d202040a380370c722a041ac806f0f4205a401a83f680df158c31c8121009e0cc431e87b50dea04443d689750152004c018806f00d20c0c11e81dd00e20eec2ae857b182501c62b1803102422a0c23784210862066c038411181520d641818217047a031401a889910f60ac40f782488103004c2b1803100f201a401b86391502048455683a706da08d41818c750a86348a03cc0370026158c01886391502048421c814f034606ec0df8aad009a02bc0408a05046a0c0c1ab8c750c2e150c23884f70a1a0f441cd83c90816147c3c189af00f1020631c8aad009a02bc040899106ae0c0c14c829f065a044444b40818c722ab4026832501020cc40af858502df15e443a415f871615841e4803d07d605d408bcc77146d04460448282806f004c2b180310c722a040908037008e01a408b815f06da075418183590221057e0908639150611bc1b78c9b03aa0c0a08bc069024218e40098aad074e0db411a830306ae04464c88091864a02062c48862806f158c0188639150204840a781a3037606fc55680370b0a21e201bc04d015e0c9431c863d0f6a1ecc4bb8787006e0db411a830306760d5c2258362806f18e401d80370792102c28f852109ee12f423886170c2a10c4040821113be05bc0c140819946156203cc63d132101c6038832510c615fc47040718aba156c1b9838313ea10fc048817c8063048431c83a915062ab423780a9013e06ec64d814f06062f7c03c40138222004c0188951093e160c48a40138222125c2458031002624a424b849f0916057c11740138026050408e8119009203fc0888497093e18cc245863b04e20c140188081116224fc48c8949084627cc27d845f042a26743bf87cd1686239466580af18de01c425e8cf30f2102060098111092e127c138811711d213ec0a0811d0232012407f849f0c6618ec18284230d0a1d8410a899d12ea1dfc3e68b4311ca332c05780b1041629ac51085830fe624343b58b77004a020439b8185097a15e45db837f087d093627d8c64841703fc27d8685133a1f346454117893e122c2c189128027044424b8633091609c41828031022e0bf419d8013041622c449f89490f92215a105c48b093e125c009820b045f22ac45188a9107e13ec3b1420b892e127c245815f984e23a2009c3050c660bf417f822f0032004c24b849f04de096c057814d06b2057c126830101be185c2108b1304160c94458420b8602127c245820b058e3352105c657041613ec5a187cb0fa21b0c3b2853908ba0e7c48b420b922615f44a3411784e20c140888633141a125c2458031022e23d4033820b125322c449f89491b5e215a47ac79b0f2a1edc6d7878e841709c4182814d022e04443198a0d092e122c51682fd067627fc105879b0f2a1edc3c787c989f637b2105c25d092e122c105857904a722bc6df893c822f09c418281110c66283408b82528eb72d0c1cf87d10eca3152129c30511a61abc00880670f920af4103822f04a5045e182826f14ae1d6c1ac8a2d015d044608b8271115a23d408c88a70222263247bc38b1abe32aa088c805060a0cc419689551122197447b811113bd24064a985871229096e137825a91eb229c40288f313191f26033826f029a096e0dd80ae822f096c08b87c891e70c141378a570eb60d6405747c9806225744ee822b8b06246a08bc25b0062045c3e4822b01fe04843edc7db11e621b643688b091e727cc31e87ab042a35ac231839f1bcd1f262448495127224fc4a184fb0ca218f43d589b5172908ae08b825b04e200c41d4822b0f9212823edc4fb1a6d1f265cb87c91a8e22ec43647c9860a09bc52b8da50eb60d64057801b1a1e161c6a1475b860a09bc3ad8b1c845708ac3ed411784b600c408b80ff02421f2424a8581127d028e051845e8f9312840e28dad05e613ec6ee467f99aa22c2179c2f31232215c0d8863d198e1eca179c86d0c7a1eac10a892908c60a5e1978de4838b071457384fb064a22aa0e2c18d0c7a1eac10a89b5038a1a0c19f88d518ce23720e2c6030cae117c46e411784b609c408b8489092a22a449c863d0f5626d45a188db1b8a0c1452b875b04de276a08bc25b022e071427d87db1bb9071608b84fb00620ea4138822b094222ac6d6832515cd045e12d8031022e24fc48c818d0c7a1ecc3c38dad10ae06c42f9411784b609c417987db094221b46a4886d060a295c0e2863d0f56085447a87b30f0e26d400c88f3022e068c0578bb901620f8c14b8347068a19fc6f189008cff0f8c5dc87ff10a2310c35184c10cfe17941e64297865e2f2442841c58cba0c1431e87ab0f6608544da878711ea370c19d8347068a280457c829700ce05340d18bb907c624a46f189b70f9207124dbc0b11203310c5ca4297852e1e3c25e89b68fb711fc6ef42f380620ea4138830504561284277826f1b5a21b4179863d13ae1eac0af8215136a) (ReplayFast.packedGroup 6 0x252c07f811d014625042048dad149e15bc59d82fa814713ec1198637060a108c22f899d0f9a2d0c47281f917c102461198637060a02442778a4f0ade32e417d82a905e5024618280910e6a22aa048c2330c6e0c144f087ab042a26d404884fb15a902466128db31ba502061198637060a04840408a85141a11341b6408b81221b0c048808b0afd0246045818d0c720eac0188013014625744ac894b192e02442c1891b00e604f2051c08b031a18e41d580310026028c08880730bd204f61c383c482230f2c460832f0b0e2122051c08b031a18e41d58031060a004c12980a300e60f1451a838b1b9604640aa81a31859028e6ee839b0795022e0c686390c2200c40098aa50116044405188b312ba252c4a0853908460b1c40880730c1a0c142d282f50d1e19c43378b0719b10446051895d0afa246a051c63900620c143ad860d002615ec49f832506b6238c07f81108117063431c83ab00620c14009808b00e60fac09e829901461f9c11588ae8147004c3088aa50c7218340518296853320444ac822b878a28d449b413d92ae0f1451a838b0f21028e4f087ab136a2d0c10a860f0062028c470832d14562202051c4fb006201cc2b280ff0145022e009818d0c222a94115886d031a18e44f087ab042a1ecc3c3860d011624fc4a4891909f60a62045c63913c21eac4da821500621bf40458c251686236c6f488d4811701b402386390c1a0c144b880af14ae0d5c07f8119027a022c27d84628dfb18e44f087ab042a1834018830500260a5c27d876308c515960188305002605540df81a30c7218344b8892d1bb20cec2b289da88c72f1c231839f12211696306897102aa37646b84297928e276426e84f11b9231e20c6c18d0eb60a5c0c6892b0aff15ec6f5429780620a5c0c68305145a004c2bf815f0b4a1b0e2bc895c858f239432b82c70dfa2d0a2d2c30500e627843d58215136a1b0c27d8b430b4a236c5e3876381fe054a2d2c3050b491b0e2c08948852f0634018830500260ea4040875b0d860a5c6ee46c380620c140c680130752020451686c30eb7286445946c3845627843d589b50d8630945a18b168d870c14665865d12e20bce05781f980da07e20c6c031060a28b4009818d05e619b41d585e900e60c1451a83c7078a0e2c502811902aa032c3d7466d860a004c0ee45e990aa0cbc45742f380620c1400983a9010237741e58297860a0a5c115c22b12b90a5e27d82f3149a03fc3d582fd042a26d419d829711a10e6e52687ab042a0cbc1cd418d80620c145168013031a112c457832511c21696665865d12e2191c057457f860a0772225c30500e60fac51a8a0503ba0eac47b43eb8232054a0c6c18d12b2255c2c38916831b004c018830507520204347818d09de35b4229890b085a19b42e58c68831b1a3c0c6865d0ce219bc26e8ad918f906360c683cb90da22ca0c6cc2509f6063461283cb149a1eac5ba8b168797246c4a0875b11c90eee6ad8894875f1abc32e86711a2619bc26e85cb16e60cb453b43a78652237a1cdc84f1bca3152177c6150cbe2d72158c8570b0621220bac30918d500c601886330612004c325408182421e1201bc65d07e628b45dd4031806222b46dd8031002622b4402832f10a60c9446f865d12e20cb444886ef07e6277c0408174806300dc4598a39006e09340188858849b0cbc4594031806e2e4c01b88b3002619740188da90cba20446b4832d19b2225c57b826b0b9e022419083f512d901c62ee85fc806f166c694859b10be093458080710b3609344388b010cba217c52687b30f0e1eac10a84fb10ca21ac01b887700260b74096886f1b6a3154211868501fe25c46ca82b110d20e841d387390e7e053c36981a304690ac627d8a4d0f5608543d98787053309e4138c423075e187a126c59b10be0c944318d2910be004c0188ad0847b2d2444e42358b4a3122108c68f0795082e54388a2806300c40ee4079887201e20f7c0b113bd05f621c842b00f32aac03c8452810f066c64d831e809b167c42440318cba25c4331863902422a040188aad1b2a013405781bf029e01841b688d7018a021a01bc013006e05f446f8325115905f645688050ac60cbc429832d112205a419889550cba02044ef86ef12e205d60df8ae502ae01840114081900a19744ef86ef12e206fc5598ae509ba13c40118c7300c2360c1778af6806f02045c98081172e020401b8439002605d46cf408182fa28ec040817d82fa1624694417d806e162442f80719b5a2b4201bc03700e228e4198858910f500de01b80708223054c0a880470376082a01bc0370222264400981dd0b122c02088c32f002600dc32e866302fa213c5f689710dde03144ed81bf0222055a0bec013006e07bc0be420b82a605446ec80c3015d07be0ee865d13c21eac10a8589107621c44b884fb18aa2f1c1cf80ff10d2054c6ec83a683bb18e4090815302a2030c3d7414789de242c3394037806e051c4a088b303ba1a2c05641dd828e02020bec82f10f1051e6cf81470d52051c01b801302eb33a46a4815f89de242c4ec41479b3e162456880370b1221bc6d68d2880f3100c42740318cba25c431c8031155a17a4026807882232b9403087b680f30d641ab80af074e360a01bc03709f6108c03c80ff08be08544ce877f0f561f34126863d12c2020643c882f1165)) (q (ReplayFast.packedGroup 6 0x1a0427b85dd0aed021e5778087143512564588df11aa62fec2d2816901fe1e441d3c06902a507160e28c6c83c3085c53341c5838a22cc1968897132636720e2c589002607145d98df31aa605a42d28791008f01a402341c58b3e14e445141af816e1482088c01310c2166c46640f3822203cc24b81af10a62adc19988911b2607144ec865d074d071626c8cb2835f03cc24b849508fe10e4088801303c2071443588650fba218443c887110d213ec1a181b1190618f430287ab0f6a1ecc4bd821512ee1e1c172834106c606bc1f1828f1885071600980f3092e11fc24a8111087207840e287af0f9206c41a187db89f60ae44df85f28f93166c4a547af8b36246a0f0c1e11bc103ce07981110f0b214c19788ac81e704440798dce81eb0cbc42f40f38222004c07a80f28e6b21046f0885b10a221241a1837081eb345424f848b0e6a1e141a188c3118a13ec21180f511351e163c289110b1624fc365859712791e160d884c90f0a1cb43c389b909f62a1c489478583620d8c1978d448ec7146c3c5897713651cd668a849f1092162c42b86cb0b2e215215bc1a71585049e4248cc10b0d03ce08881270686166c49889051282216426481b10e6a252c27d84231372315c3bf878b0c0a25ec10a897715f60d041b180f3056e0bca39ac59b0912211a0fccac90d01010e020804305c5049e00988cd118621044f087b30f0e26e427d81f88223049c68d81270222125c27788ad064a11d446f41278222125c23f8013024e1a2c39a875b90c221e4438887b045713ec115473f8656239239ac49719de1cd427d873f116608ac45a473f892e166c056473588fe34da093c11108fe125c21c812710f22a4c58041278026044424b847f092a0714277812709f61cd44598c830c9e276239ac4fb13b2193c32e8c8313211bf65c386150cb631a422b412791560c9423a88dc8223004c0888127093e345448a88730b1625443658d1e824f044468d811112a622b419288df0cba0e6c50941118222345424f81271a2e36dc4344127824e0442365c62f06b5049e68a849f024e347a174c0410e5e0ba2093c4290b3a161448c41118222049c69446c38662217a093c01302221b2c42f86c3024d1b2e430834310f221bc1d6848910e2047415446c38cba21a4051823590ea164c43c41118222004c1a188cd118627843d987870f56085445f88b90fd20d141a3812d0d860eb424488c509f6108c2c48c55046a2f1a361c343038b071446645a58236022a115c6511905044608885a50456166c4a0422b891208ac336c8b306620c94196896111ca225c307c65d13b2364466c422b875a158c15488ab1a6e30946eb84f3045516962d288b3147222cc48d860f0b2e2562307c32d112e170e6ce865919b21a3c59345a598da167c45185391bcd118e3d9878708c5161e32884cd16ad15fe0c9835c8acb1a6c36580f88a730c9434783af1b3a174c32e8659165e19d2279c65d1b39044600984f3075a1224088853912822f2449f45398a721594459895d15d21c3c3e68a208afb0f8421f456597920aa2088c111129114e64668589119513ce5678dd0896708341ca44639982062435c869f04061b3c00181128897167445e439b93b213c426e839a8797059c65f42a78ae615b40ea82a687373724639437189f6131c4f88d2c86b714fc5f58573002a075458d42f79196160c45e423587422d1439c873f03721b4c11a42f582c6037c0bd861514b10bce17282e7021a1a62163c5dd042e15c2154c45b13c21eac10a89b51b1a31544c383fd0742194c32a8d650e721314353429981123682115c595128d0896044818502f600f425984f284071eb44ba8bd70f5625ec34a8bf3084e0b9c069844083f3231424481c58b3e22f20c6c61501bd05de32e8278823b13ec430886f10f20d0c08e413d92f626d465d411d93c2320c3d5860512f608544da82e518aa04662b485fc8223044424482250b1221c2088cacf1235028e4ec84f109ba37245ce409186860cfc45b408b8866362a040c28d015d011e1c58031841a170a009c0130062011c1828a42808f00c40098047115a020404883710c6e022a048c2330c6e2014182806700da024408c811d004602bc0888a6a812318dc17f408b900a0c140c88157037e0c940578ccb11bd020602388ad1b76011c45688a7002600c40238951115a0c140408805064a0cb446f88910cba191c4ef40819202011e0458a3b011600c4009804701020c1469b809101fe063453c4091846618dc6b740478116302c04580910062004c051861103f2114c22a84db027a011c0338073196231a40bb80ff02320bdc0e2836b04062fd20bbc8f3172d04f6308845307560c140a9815701fe0bd40bb8a0f038a04f44b241f9811602440188305002607e4023806d00e62e5c3ed80ff14ae02bc0dd815083f3022c0488d3703f203fc11582978b0222c2115c4fb13c21eac10a8bc719f507e601883050026054a051c09100620c140098a2d014603fc08e81f900da01cc0578ccb038907e6051811d01fe0c140ab81bf015e332c0e2844b12c9028e182815104de1eba048c66d0061022e04880a30115063627d8215136a117c30183ce824308cc31b8c8f1445028e01880a3161e20fa088c54716d9028e1b880308123004c018808b060a18dc51680810466198c0b880911ade) (ReplayFast.packedGroup 6 0x315c28d860313750076079801d02860bcc13884fb09ee06c4264832f0b0a0d0c45888ab1a8a0d8c392872d046a1e1c105427184e20bce19788a884e313241a181b10ec5050e0a1801c838b06640b6414380260cbc44d40a3857217845bd8362803b0074051804d002620fc427834306620c94196885b060220f432e858510ae09c44288143084618bc29f85d3176207142ac84bd0eaa2c12138c32d107a0c94180833110b619742c28857024e050e2c88854824f14fc2e98bb11766156c2ac83ed096503ee195830080d3161407d401d803a013407985850d1a01a407dc9d5116101a62c289d513e50076026801d00d22e0c1804069803a0134009806909f624e42d288a90b0a24fc093813e80d3028c00e804d11520d0c079801304e224fc07d8069027f164449e40698c5e22a411d853f00d204fc2b6832d111a0ff40e4413f915217ac19687b707fa223207dc343115209c449f82b911e21fec09685a5024e24f4196888d07e61edc01287af034625f41b187250e4e25ec4b787f50eae086407d41278c5e2ecc1ad81c91ba9007602680a300260074093814309f622ac5b4830116e204fa151c2a3050d050e093801d009a004c5b484fb115618c432e8585116214fc5d9861908d210c44138b731aa1049e00e804d13960cb427d8013024e223c1f983fd0f2a172459541278b0a197419684f7009a03cc00986310b4a049c6918d1f074a021c5a6801588da050c30b89fd002a2faa093c12717661b2c59a81c987e617241b6416b8a7e18c432e87f5042e15bc2f589e906da156401d8b64824f22541f985c90f21007602680a3003a0c041a186570d061f4c38a834d042e014407f82cd0c560d2402187d10eca25dc15c832506c6069c0dc8127115631542ce8b44824f22c42ce8b40803b028c02680f30026049c2c288b103922da429f823b00d20bcc1fe801d02d6083c5b98b6485e718bc32e84370f3501a629f89d5071601a451783c90aba19ac65180cb167108ee66686ca839319740e485850b3a22c43f388a3074a021c2318b4d028627f41e383c5002a0e14487823a8393161409fc8b117662d8a093c04d01e6004c093813f068619b417981c907fb19740b18c01064209ac132857f02f605fc04684dd003d0bce1fe8401124631544cf85fc85d30ba43ff41c98ece2d9c15c82c506862cac2c883f311fa1e3401281c90efe1e2c4bd821512ee0d041b181b905e504fe00980f3009a049c32e8343027e0fcc5d885c909e213743e482710a311f260b18cdd003d14661b68c0d0f2104fe1a1832d058a220c444888f057209c444a862f13aa14fc2ce81c5110e1c941b181a3034e06e409f8519003a058c107817f0cd62d9228cc62f0cba1dec21bc5eb0c3234bc21b81db12e504fe012806905e6053c07f872e824f1694093866d068609c468f8591027d072632e81c9097a19cc37285d70b9e059c00b41c980d2022428d85190346102c0c284f109ba072400b413f87e6169432e878d12ae2d34043813f0f5f022432e818502f613c426e8161002e173c1358d25050d1d9e1d68d1e8cdb0cb4307c5911125049e1a1812707e617242ce876b17661e44138c27115d1172632e8bb109ba13c4044820d14ca005a093c343065a16744438bb315da225413887f48147013400988c31082028c0098cef09f6226c4e588c5065a21fc0938b5a88c718c45488b4c8147004c0518b5a8393299401d83c88147004c2318cef01220cec096865d1136172446280a3097a33d468240a38846024419d865d18020d1c45c87e907861dfc3c0821512ea1a1422080e501ee2af4366869503921e74196887f01462ec22e4c0911136049c196887e88c733bc44d832d10fe174c19283010cba049c33988c5097a339c211854104d616dc2ee85fd0f9625d43b3843e824f174c32e83f30b4a19cc3ce80a399ce08340448a64809b004c02681b1014621943ee886110de21e41a184c90c7a1eac3da87b312f626d44bb878702230d8c4dc84c10a4213fc1fd828f05222fdc17240bb89f626e2029c0530175028e2cd824d009b03cc08883430146216441d87d9108a213c4f087ab0f5a1ecc4da89830f0e013442d8651098e34b455a86810b92162427b84f909fe215c11a8126809b028c427885913c21ecc3c387ad12ea1eac4da897b108a04440268851074f13ec187404d814620ec42c804d0b2a2152026c0a3107621642c4885700262ecc026430f8686010c2fe8401061d0de60dc82b306c50c3e1a1868313ce17f432786030ca6195417289d9052612f428c851b087e0f8415b83cc84e31c3c3e68d98846b26d44bd83a515de078607f8576823b1eac4bd80430f661e1c3d689751982118c35c82e717e618241bc40a382220d0c00980a303c221ac43287dd10de21e4438885f13c213ec08e82a90f561ecc641897b042a26d43c386530fea09c42fe8293169e0adc2f941e18b3619b20e2c4fb12f608544da87f518aa07842fe40a3814634a4051859b1475028e0888013061e03cc0e2887910be27843d5832512f6218c5fd865d0b4a03fc051823510d236e41f983a70f11167e51888b2838b071424ac8b3065a225c192860f11c907160888013061e0d0c079863d0f5616244bd89b5038a125431a83a50aee03fc5778a1b09ee185c4f385fd15e60b922bbc63505c60b9c10b860513ce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ee4ec84dd09e2372453b422d8616067e318864a832308b42b9412b861603ec03380890322055c0a9803d037e04ac0578be5057a36241c940fb8c96174c1048cd281e7004c44d80130fd6198c001832f065a210443f8325116e03141fe879d040e02245328ce7030a2acc0dd8079015d01ee0a0814b04b601e615e8cf88007000c45680031b7601e4001801301e60cb44488325065e237c09e885280f3000c68d8003115a000c439880b000621cc009832d112201ec03c85d30b0a2544317853f04762d945c68205041a0c9401188df07fa19746648619095e13d203dc00300f601f64a7859110e501ee0018013115a21cc19688910ba616144a88bb316ca28bc1068395064a0fb466488de80f3000c68d8003115a000c4a98a1300060c9419788df10a619741cd4077936a25ec07f846b0aed014e31888ff08aa0e1c1d48c0508e6067c62640038006014c694400380a601f45d080f300f6014c03e80130006226c1a18079116a0cd407d8651115621f469687cb130601dc3f382a508a6115425e84ed09b6363c332865f04d616e43e4836b011200ec14442a580ee1854216842f04e20dbc4d38089002e09ac19083f512da0a0c2dc803b15d6199203cc0f3000601ec029807d116a23fc26d84ed104e18c419a887d0856115460f8bf10b4a01dc32f826b06d6022401d807880fb014c03e88ba84e301dc30a842d085e0dbc18e89a704d6005a03ec07d0006014c079801306621aa45208077102a0434229845509da136c63b87c906d6360458c822b92b6165c48e410d902a01dc30b86110c2a10b4217836f134e022400b826b063a0c840cc83f512da0d742e682a51a3a34f203ec00300f623fc26d84ed01e618c40298a41139610ac22a8c1f0b4a01dc1b58d811632022400b803b05de09ac03cc2890b561862029c01300a6000c079885f15a22e7c09e8db880a701e403d800301e6004c138805306022cdc1808aa5085a0c9c43e8355028d014e455889b0fca227c45284fb06860d24115883f0e4a1cac39681b112f626d43c389e7130e17f417282e70ca619542f182b90432043408787a70a3a132c5ab874b0d2e01f402943498cba2a946b684ef027a185c216867316e627a41f785850bb622c458385ad064206641ae82a51a5d09c603d800301e6004c4e58271065a36f4197858510ae18bc1a48453069210de555840286931974216842f038a128c13586730bae2ca20e2c31d038a0c82138c65d154a35b4277842d0ce60fbc09e8270853b29dc5c3889284e30cb4138413d9ada1974277867307de2a94216813d0b9e0f7a138ca77170e183a09ecaa5028e01dc1fe842d06de175c2e7801680f3000c0798a1700f618c4215801300f2226c1a1822b0e4a04f445888ff0856087626c84eb1556209a09ec97b027a2afc10e422b907e06c4105cd4506c501e6079800300f616141978a1710ae10ac318807883c3285c25641c9916a08ac455417d89f60d0c5268c830f561ecc30286530caa25ec10a89b50f0e0b941a085fd0a3e0a4c3d3407b80f6217c03d816f8b3622ca0b5c5991239059650d83a503c103d619488e480f7004c03d80f50eb6166c51c40f5800603cc07a815f15a103d607980030b36057c495407b800603cc07a8d2908560594198807a82cb11541c3833102ca258207ac00301e6285c568832f000603cc50b88590b12215c31a817c809b1a3c131401d8c5e34bc2b985dd073a2d442fe40158e5e1fe2001c01d01ea0074694801d1076004c02680f304e2217c27b84fb10e218c4570886110de04b40b7851702d621a400a887700061c3c3e6832d1736217418083f30415000e28b81b909f613fc3ee886b17f616c411182210d3e0d2436786e90eba1c24001416b931205ac3868975065a217414e858f10ea07244e5429d875a18c4437842908da21d4210896882d721841a18bfb01fe11bc2c7887502d62e7a0b7c4f709f621c43188ae1053a21a40b7801597662d341d2801515dd05be43b832d10ba2e7c1f987890b9205ba001c32d00050a76430886f068613dc27d887109fe13e43ee886510d6262414e871312f61c3c3c387250f9a2a1c1b18c4f098a0aec1f8cb5718861a0214ec3ad10c218c45fd80ff08e21854196885d024e338a138c01d10be013400e883b002621844378271086e069c0dc887706861f74432829d07e21c4c38787870f9a2edc15143f190ee21a431783430fba219443585b108c6085c43883f10efe2edc15187d10eca31541ce8b450ae215cc1468b5287e308544da8c5518b20e82151c5fd0d0619545ab429d86861f74432886b08d21f4c3e88787065a31bc42e84bd0b1e1c5414e82170b610a7631788750a7e174c5c38d0d0ade15645ce829d0bda0fc415144698bfa1a0c2f1860318be310a21bc01d009a09c44378013086d118e5fd8aa30b6110de4308343086e118c26284bf08d21c4c4bd870f0f0e1c943e684b397220d8a234c86910ee0d0c3ee886517f616c407f821714be21c408784690e4a1cb44da87870bfa147c2098b5688d30d8c62789a10576368a231c861068616fc28d443790c20d0c1b6c5bf0be509c600e801304e1000e089800301ca15e40ff8a0686b7108c213811286931f74435869f0d9e0bcc505811301ee2b7a179c0e5147909c6196885d0ac62e7c1f983fd04171e242e48d228287) (ReplayFast.packedGroup 6 0x50c29086810552355a088c1890221087e4da889f0fca0d0c30289e71bde13dc101c2351161062625e89d90cba1aba088c45b068622cc4f087b512ee21f41bc83330f661e1c3d689750f5626d44bd889f0fca04b405e80f905a2046c08888ae81f30b9407c82e6823718241678441087e0df42b241119b0e043e34783ae817303cc1a1802d0006004c088824d10b202e44a584fb0846005408780ff065a225c2e1895902361d543bf8189087e146c1bb81a3123601cc0a7411b8006170c4ac842309f6203c48280f30686004c4bd89b50b621a0c2fe8b6b0ca6195414988e50f4e0d2408d891b097a0ddc64340b9822203cc1268859005a000c009832d112e170c05c8189897a264408dc5c30cc60d2406283fd0f42019c1038089007a365c1c940d188ea239205cc959112e116c1268859058a035406887250e821d543bf82f3017a02e41ca811a81730d0c5fd80b90b6102f627f80bc82371c3c3e68959112e0d0c12688591022203c482866312360ddc21f84210c061094341868109ee221408d8143034606243d080c51321062603382070531050e1b1852105220fea068c2c512b2035444b845b0686093442c897b136a2fec2d880d10f161e043c1897712ea1d0c17980b909fe069c1a8814311ca0ddc1a4891a8173203c4828931025a044c36686d10d9e1a5439e821f04421a7c19283a3037212dc4728363069202e448d8377076903464bd85b117f626d4162895901aa04b4068820281ab03dc1be814b131e111a068c97b17f606242d889b5112e0d0c1268859101e241433180d101ca035417984ab0eba0c9438488e5140e0d2406281e30f42019c14c81a30a423534154c28f07f5080e0c4821701fe116c407890512620bbc08c822119822574343891a82330bbc089821f162104460798343005a198c0018013025a27843d587b512f625dc5fd80ff0222363419682b7184a223c6ee80c507fa080c08c87950552019c1038089097a053c53281830346059c1b1801705562a3215bc34313c21eac4da82d912f6010c10a84fb02fa04741a081b908d10ace16c8b4f056e12ca088c45b01e627843d58343005a004c09681110406046415484bd1bb6276430a864f07810aa61a189e10f5626d416c897b0b622fec02187b30f0e1eb44ba87b512ee2f5c179818902260bbc368821f0d7a08ee0dc83630172148208cc9e10f6a1c2407b8327140d044607989e10f5625ec5fd80ff065e00b4096811102320cb4449832511021974043857b1129052e07b8c028233116c3d5897b0b62085c1a189b505b22fec02187b30f0e1eb44ba8a61065a292c441883d112a19741d7822113b219ac25e84dd09e20bcc53b82ef145203dc53a411182220cb44498593110d0446196823a805b04644548119116603cc08c802d09420eb40a5402d81e60d0c4f087ab136a25ec02187b30f0e1ed44bb8119113e00b441f81b109920442016c4890232228c01681f915e9096633180c507fa1e6a0fcc5d3159a13c45e28d9c805b03cc08c802d09420eb4459814b915604764f087ab136a08544bd834309f60aa462a85fd13ce15a4172402d81e6046424488b3005a2bd4451402d9b0e116c0968171023a00b425e89d9159a196c5b9402d868627843d589b505b225ec02187b30f0e1eb44ba8bd70312052c07c82e50c120b3c168843f088200b4177414b8f661e1c3da8977037233041b182b3110d03e616c80f90882180c1ad86810da20a4c35e40f985b2034c08986cd0da21b1c35e80f9052600b40fc411d868627843d589b505b225ec22d805105c60b9c30282cf13ce1a0427f8293113a1eb44ba812d0cba276425e8bd7023a228a08cc0f30cc6000c009811904b21fec478894113c21eac192897b11b62fec2d8832f01fe085c42780c507fa1edc03382070112172401e8a6506aa12240a5838502fa1f8c0d183ca86ab081c0338089007a00441aa829886a703945ee42ef8d421a6c34a86d102260264049818906a6194c5a742598232000c00982ef094209641268859072b26441a4c0730cc603141fe87a1040e02245328cd90dca059c6bb803c84b3000c17784a1075a03cc1a182c505d20464009812d13c21eac3da897b042a26d46c687090b620b6410b8349072a281c1938258872b27843d5897b0b62085c1a189b505b2363410a83ad058a0ba407b8259829605f41548341037218a20a5c0730cc6377461280c507fa1e541038089007a29941c2825918f2052c1e5434993c21ecc3c387ad12ea1eac4da897b074e080a177c48905de0464001801306922044331832f10b20c9447280c507fa1e84033820701120a6401e814106ab052c12d8393057a2a321a4c68f0c910bbe22d80f3023204b410182ee864f198c01281fb0bd2304c06283fd0f190bbe2448c9e85b310041ff85fc840727843d5897b0b622fec1a185d305de072c3d5897b00861ecc3c387ad12ea0b6456684bd05e606242238113005e080c36642ef8f5625ec2d88bfb0686010c3d987870f5a25d43da870912ee26d416282db01ee039456684bd17b22f5c0c4830f022613e436686d11a62087c35e81b906c60a961fd85208233375419680f3112e0d0c4f087ab12f616c408c8489110e225c11d8593112508ee197883d064a220432e823a8233225c4f087ab136a0854250888f075a13ec62a81190551)) (q (ReplayFast.packedGroup 6 0xb4024800300620c2c03d80ad06860c2c24b83311176290435480f3129a03fc00a40ad8062004c50e407b8d1a2742024c031005a004c34580ad009201ea056c013005a00c434580cd000602b445988b5066e20fc2158bf107ee16941f9879b00ce081c0448d81007a22bc1c48593114502b6016801300621a2c0668003143a10ac345843906620cbc45d8a410d5202b440a83f30b4a1e940338207011200f41c489e10f5625ec5fd80ff029e22140cd80df0dd6060a066c47f019a01ee03d889a819b11fc024ca1d066202b4024894c806300b400180130062033424b830b11da1ee4050c0a10cfd037e0ca850c819b00b401880cd107e30e4199865d10fa276426c84eb0086209a066c68f09de271433a86150cb619644048826806300b400180130062125c18588ed0f72028406640d18b9e31e2066c497065e0cb419283bb060204f415840a18616125c0398a9f078e0e04050404d8f7210ac3188afc806300c4016832f065a057c41e8d490cba276420180438b9e0132018c02d006211fc3318439065e0c94021804908120342024c4fb06860b14174863d0f5625ec10a89b51b1a16c40be834111a217f40dc8569052616645a240439bba36b446e4031802600b419288b708721974331832f0c7e2762016c031115200c40168cfa8063000c018802d009203340098003005a00c4021830b114630bc2c188b0819b0cbc198802d0062004c0018043019a0d0c185885b01be0c944a68301002a03fc1fb80f3902a03140a9815100ce096c3d2826502c6063419040df805a00c40098003008608b2066c01319dd01263468a3e8087012424f848b0c761cd4677834300860cc445583711145010e1a1848b061620544a688b5064a0054520830101fe03141378043019a053412d82bd04b903360a480670f4a058c56d4043818a205410387a502c60bd406f8615146d00c601680030026010c0248cef006228ec1a189e10f56363415b8d36806328ec67783f7006227843da89770f5625ec1a188bb06621aa45fd8815019a03fc0338089040e361407c82248087010c024c32f066e22d2021ccef0092010c03dc1c91165010e1fb8031825a22d4459883f0fca227c263863d00862fc43d6860905a216941f98975087e1e6c08d837300ce00c4457404984da290407986a9019a00440338089040e01ec02440f389420eb469b8331023a2582024c26d14821aa402480cd8b4a0fcc6d34049840e0892016c04911520cbc0248003005a0c2c00980f3019a30bc49f88a90686213c0c48939075600542c180ff122201cc54f812b078d03364548343091624e400a80ff1b8a127c4888d151152160c49f84291baa272c24f866303420ff41aa87b68143107c05080cd047e1802095c3e7083e06fc0aa411191562f94451405590922f94428404981e60d0c0168003061601241978055185e22c40cf88ab1442274c05d4055899205c4245849f1a2a08bc45588a31162108c05d84290f0230dc457404981e60d0c001802d0616004c02a8c2f009222c441f822d075622ac33f84fb144201cc54f87d1078e1d941f3841f0d0a06fc6254049800600b41858c2f01e606240888049139504461d583430616214442b8015184e03fc0398a9f02aa0f1c06583e7083d0126001802d061630bc1d580f3002601240398a9f078e0f9c323841e80930cb41858ccd0686198c0dd87130f0e012427d8015022203fc06283fd03f2080a024c663111e06c40d083fd009204ac3ca41bb999a0d0c3318bfb0b6203fc10b81b1022203141fe81bb04071dac687812a837713ec18581bb0efe07e60a881a30be506ee27d8215136a31542fe839f0bba15d46a1812b0f2106c61858663111e06841fe844d0f290626001822d005904ae103812a80ab127c68a8055114619fc21481458b1e22ba02ac9cb1a2a127c2458055065a05144248c2710ae10a42c78252828b0d0c00a80ff1a2a127c3318111018a0ff40a083550ed6163c3c641418ba608242e4811387321582088c8870222163c449411188520eea02ac48b093e21446e98663018a0ff402a87950282051410385c90531015633180c507fa1e542e48354805b000c079802d00aa2504089834311e21fec33180131152278400a817d0f6a0c9407f81b112ee236c427832d111a0ff4088411392720d0c33188a90c7a1eac3da832512f625dc46d8bfb065e03fc42785a51baa044606287b70022019c10380891b0a053c07cc1a303760d8c05782ab19f102e62a085cb0ab502660e5822680870d0c4f087ab136a25ec02187b30f0e1eb44ba87b512ee02645eb80f881330adc1b2861e80ab03cc0168663002604b405c88b30fca227c15b88ab022209d40c484bd0992376c41f81f9115e015416782d1059a227412c80250e39015645589e10f661e1c3d689750f6a25dc3d589b512f6229444f87e506860b9417380ff00aa2d3c369809902260d6c069844306ee228c14884f70af6080a148c5fd05260aca04cc09909fe0aca02ac6530a76320c02a879e831322cc4f087b30f0e1eb44ba87b512ee1eac4da897b113e1f941a180bd031222bc07c860505a2279c340811b09f206c40a140f9868608ec05e82e501f206c4260822186c60aa42904189916627843d98787017a1eb44ba87b512ee1eac4da897b113e1f941a181f9061e20fc27c81b106c6) (ReplayFast.packedGroup 6 0x3c40db813b01f21c944da8c33015503e60db80f1027629f40fd81ed06c6313c07c87d10f0e17cc4c5805f0202292207cc1fb18662e44055877e81c3024400188371282254c0db832511ca1974408880f120a0cbc1968859112e03e44ac80e103c605343aa875d0d4a25ec4da89770f0603ec0a189df119a0d0c08785b0828719740428a65028505360fd81ed000620dc4a9832511ca1974078880f120a24c45c78d07088e1a5c1bd874b0b46050e66c89d881c302441978859065a225c07c8959000620dc4a9894101e206dc4078905126203843aa875d0d4a26d44bb87090d5a1e0c07d8a0705b629f409d80bd0a42146c30282cb016e13ec08a86cf16ee04960a1868081c303c40db880f120a24c46848adf088e29ec54a84210c06252c1be837b12361c043838705136a1b743c3872914fa04ec05e85210a3603fc05b84f70e9225746548def13160d0c0704091812224ec19288df0cba09e4092414b8c06194c4f5412b90a60c9446f80f1100a200c47c8927140e0b6c46386050c12277c1f28a6f01620df4412876f16ee129c2674125800620c431e87b5064a237c3d689750d5a1eac4da897b01e2200c47c8d070e06342456f84470c0610940178125118e16c45fd81071906072c3ba4125865a224419788530cba201440188f9124e000c41889df016236744a781ed0d2e1ddc5bb8683175a1412056c09301a90246001863d0f5a25d408d87b50d5a044c3d987870e1225dc3d5897b065e0cb404880ad102e213c425883d036e2a8409280f100de04ac25e84c5029a17a40668343058a16c45038363096e052c0a7c1cb051e2a5a095c63d0f6a1ab4427812501fe03c40db8aa110961ecc3c387ad12ea1eac4da80bd0e063424290851b15be111c01484210c0602dc1d984f71bba21244c58749195237aa056c12b0159047608e84d10ee21a7432986830d0213fc2f386bc829b174c5664149805204660e58a9681ab182416482cb14de00ac34a86910d9a1ccc1bf83b30762147c62a8b78819b18f43d98787036e2ee407887b50d5a049455087ad12ea1c243d5809302960b6c0f680cd068e279453780ab0aa202cc33c879e819b18f43da870901e20b6c0f6814b0f661e1c0db8bb90d5a049455087ad12ea25dc3d589b5096e02ac3018c9913c902ae0558a6f00be1544359879f0ca61a9a049c60905920b2c0558a6f06fa1a5435986cd00be024c5d380b2815b0c94001863d0f5a25d408d87b50d5a044c3d9878712ee1eac4da897b017a03ec06683430b622fec11d810f036e20b417982b701aa02b4410410f817a088206ac2c517b220cc06a8118819b0c943cb80030c7a1ecc3c380bd0f5a25d43da86ad019a207c46181b7154204943818d09015a00a44f281ed1191033632e8091065a25c4066886f111a1bbc4ed82bf010a2764079c4f109ba1f8c3f885cf050d033631e87b30f0e02f419687ad12ea1ed4356800305e602b406680f3036e2a8409280f10e063424290802915be111c4f28bbd022a0ecc0f686cd0e620dfa079c65d0006206406f89d881db2b940c280890f45037e33180c50cba13c426e87c91ae61e8c2e7826b15c5033640d8893036e2a8409287031a1200a40f689e4815b19746ce810e81230cbc001863d0f5a25d408d87b50d5a044c3d9878712ee024440b884f1b9a212c0db8aa10cba016413c81b7017a341c06f4091800618f43d687b50d5a25dc3d589b512f6033404884bd015a0d0c2d882d90436086413c865d170a14e44ba811b0b2a20cc17581b71542015c56340ad864a11d445b4091864a1eb44ba811b0f6a1ab408987b30f0e1c244bb87ab12f62f6405e80ad104202445c281b71a0e08ec06fc70319ca0ab2056c0bd17b20cb408d8113015a0d0c2d88bfb0476086c34f80df09e603cc3ab80d30d3203b407b882c81e7046c41982eb127a341c6728a0681bf046c40d888d1a0e339438140ad865a02b406f80f3103e328446140cd85ba0334095c4bd064a05dc1088a4a823b195427c868282370da41b288f114de208a066c325065a000c05680cd106e24c4407894110222394078865d13be02c407c89590eb203843c58cff0f01038607881b7017a146c15684fb0d9e03843ae8d07152a045438386dd0249038638486ad01c2045409240f98cc60c9447280c50cba24cc2e484f109ba1f243d040cd864a000c31e80f90f661e1c05e87ad12ea1ed43568821019a2e12089c0410ff604943ea40fb8caa13e41e1868281f3000c19680ad0c7a1ed43d687b30d5a25d43c380bd01be1654079c833019a24f206fc663018a19742e489d909e213743e487a30f6e033638181251a1207cc0f389e4815b206c446889713c21c0c3da87ad0f6607cc0f386ad12ea1e1c0928d09017a2792050c5610ab60e2c5e6402d8a8e0642009c9770e2a0d8c3fa81a703721a62001c02d1a3600b44568013005a000c0508497061623b44a8832d112203ec2bc894e814300b44c6802d00261974197888b10a5004e01688ad005a263401680a1114e00b40098003124201cc1fe83f30046081c0448a65007a0e14639816709ba060a050c013005a000c197832d064a214c44888df07fa0fcc0118067040e1724044803d07260fbc6a8407b8ba6082408940498a82172c55d4031885a30d2016c031005a000c0098049061623b403d83ab0142))) (q (q (ReplayFast.packedGroup 6 0x3b402240ab81be03c45c782d90cba06dc0c687290e561cb436c878714fa04ec05b84bd098a2ec466488c90b72173c0d38b6f09fe02aa05bc02901e2062405b81cd03960abc2f18294831b037c0788b8f05b219740db8c4f008a12f42628bb119920fc446485cf09fe06345b740ab82ce02aa022c1b7189e0b6407880d50882111c3c58603005e1ab434086830276177c27f8445131500fe0488013036e0c94180865d0132043c078800305ba00fc0c980450fa61f2c3e889770d5a25d43c38c4f06c629f409d811b17720aac15c804f015a078c16b80b7097a13145d88cc90b9e06e40ddc30704b906e60db80f1027600a45c78a7d10ea07b45ce810502ce21c40d8c0ab086213dc2fb40b7836e2ee405e80b6832718cc1f981b701620aec4ef8363003200445168729060e1b645968788808b0b6416e81b701e201141b3800b176a1d543ae86a5042a25dc356878318aa313c1b18a7d172213fc676404585b206dc02281918e4e1e040c8414d833e03e6262840d0a4101164b7897501f100fe022803f02261b5436d86d9042a1d143948ac506c60ae43ee830717ca1fcc0a0840f076a0ddc40340f981e22e3c16c81b7064a0c04319809907e619740be81e305ae037c0a68307145a277c04282bf0d8229942dc85d30326152c30c84211a1229bc1f281a7036213fc4ab80f906ee29f448c810917ca25220c9c23304a905360788b8f05b2197408781b7029a12f42628bb1199221d42dc85cf034e2e7427f818d82ce03e4055414d8882111c21086030c322d2c340868310ee178c2ef853f16620dec43a40df81e206dc15c87fd133102661968889110606dc192830101e2063406f887f058a0f644e7888f0c6205344b7809905b61f4c4bb86ad0e2a0526627836302760b9405a8148829b06dc39386d7029a064a04cc0f1036e273c07f82c507b2223c08388890fc2220c4b7897505b62e3c0dc84bd098a33242dc81a7012a0aec209836318121c942f085df12f62d3c17286f10131069e5ab83f1034e0a8a0dcc8890fc21104301847716961a041ce88950bc6177c1d28887087a111206fc85d0fc2220c0db83250602197407882dd0c660c1c4b88a2d199602bc058819312ea02b40f181b9112a037c3e989770d5a0d8c09d82ab009e097206fc8890fc2220c0db80df097a131466485b9036106e61838233058106c62f08c450bfa069e15785151811067e627836307e213fc5c840df88822b7c301888f16961a0406f8894832722243f088830e4e1e043e58191989e0d8c0378b9109fe0fc41fd833c815b06dc078896f12ea053c16d817d098a1f4c3e886ad0eca1e1c53e80ad0275063619687e1110606dc07882b913321c943938729136a25bc4ba86d902762cb4123817c831302f44f2844082fb2e3c16d8a950c0a279c262868102ef13fc5ab40df8bba3242009c0910cc6000c197832d064a205c40d8301018a19740878013067630043d18af719ea005a009c09100060cbc40b832d10360c9418080f700261d3c06f80e482a7310c4e68b570a761afa087c4f10bae19ca066c27f0641004e0018091064a0c04066801281ef197433180c51762172427884dd0f921e8a066c1a30cba198c1978817065a206c06280e5079613c406f87c910321e8c2e48d628027000c19283010faa208c41480cd103e0b140098a070e021c1c382897b136a26143c3872905ca2e3c627836305762e4408784ff01db13141f84013865a206c19788170faa208c41480e5097a037c009881881cb197433985d70b9e35cc049c1670796060c042827f038e064c18d401381ca03dc15c80930026104c3c58520819b000c196881b064a0c04197881701da12f406640ed8faa208c076814f0e4e1e043e58c4f06c601bc05e82a4829f25bc67e40ed8cba198c1978817065a206c06287d5104620a407b80cd09e2137406f87c910321e8c049801103dd033632e86ef12e2198c062867301da175c2e781c71ae602145e1409385720d8c39287270e5a26d44ba878701f602f42908a87081a2d5c34086030ca610fc3a587370b220dfa048c09119f602440018a33066222ec52086a901e225544848813126a25840db863d0f561ed44bd89770d5a29f409d809305ae00a4066834305ca0a0425b814e819b06dc078863d0f6a1ab409d83311212204c49a809300520b5c0f187ad12ea2e3c53e87b30f0e1eac40a832d119e054c1a38345016e13140af80cd12b605dc058805b13be379c3098d7518ed05de1a2834716ee310c36786e903fe00240e8811508461e7a0afc02901e207d402c805d02ab079c5d240b7805203c468484470a4227941d980b703ce262a0a9c331119e078c078863d0f5a25d45c781b70f6a1ab409d87b30f0e25dc3d589b51026242414084b70556091469480d5098a03344ad815318ee1754534415392b6205449a88131212277c36089e9189e31144af81518c6e08cc4d640d581e22e3c0db8d09017a180c092409381e218f43d68975036e1ed4356813b14fa1ecc3c387090f560854503870305b6131406a85950125053625b813a8287194c4bd89b505ca1a042f282268203194c1a185e70d021f4c4bb871515620d8a070c3430e021c1c382897b136a1b7439482e502760d8c14784b707e10246048832511ca197413c80e081f31b5436c89b50e521e0c25940ab83f6) (ReplayFast.packedGroup 6 0x1c3e989770d5a1c5436f8bfb05ca25140818107039601040d181b3005e12f43398bb10b9e253c63981fb002610c42fb8903010a142c040402f900623e44938447005e2c7c34886e70aaa07fa020cc4f06c604ec15d8029152d001e078896f140e25d4429865d021e200c47c8927000e273c5fd81a30366069438986dd026e010425e86730b9e31cc0b380cd0025010601480f10882111c30184250d02178c5ab815f06ea262a003c0f112de281c4ba88530cba043c40188f90cc603fc0858103128a001c25e86731762173c4a78c7303da12940b38c3307ca133c0fd86a10ee5001e1f980070112022c011400b812200041968891065e214c19283010cba043c001883101e220144ef808500161f4c4bb86ad001a068c0098c730b9e299466481e3097a053a009c4dd1a0500363198363026a0aac3e380ff060e0bfc11989510af2253c1048cce80170cb4448832f10a6201419283010cba277c042804512ea25bc08780f10cc6001c25e86731762173c4a78c730256059c0f181f5030221cc4ff80c30375001e4ba814f0882078c210860314ca1a0c63984f70fad00060008091002606dc0788003000e1f4c3e587d10f9e1ab44ba87870ed2044c53e813b023603fc0db8bb901e225d45c78345068e0d0c19d832506021974197832d06be010404b809500aa2104006883b0c6629fa003c00106be0cb41978345068e0d0c19d8091002606dc19283010cba03c400180070ec21b5c3c08799022629f409d806f177203fc04a8b770d9e002c0208097108218cc17e8307107607642ce8591109221542e98bb1171a12c427a400b86ce002c62a8114812f0cec32e8c01036e02545dc806f068a0d1c1a1804107e601143ce80250b92018c6754095882602cc04a852080c7163c2c8898a808321fc31982fd06060c741838bfd10ba168c02c8bd10f4e0cf2003c00106be0cb41978345068e0d0c19d8091002606dc19283010cba03c400189750236001c41e88410082104c03186db0db21da43c185210a3e025625e867d194a19ca031c63314fa2cb407f8a7f1075015642587d912ea25bc32e80f1029e0b6c04a84bd0c122ec4537837d10a9010619283010cba0c7c37786331612212c3ec897501e201040f1800d10760c1c51682fd032e036405788fb0f1e018c12e400780020d0c19d8091064a0c0400387e9008a1f82003c09100260c94180800106761974600800312ea046c1a180f1000e025c058841300aa0fcc08780450f3a0094044809503c6299467a8b6e812b25d45c7896f0cba053c16d84bd098a181430388250ce60c743a585b904be177c35f405592ea1974078887f0c6625c418f831d038e059c02a8095097a19cc5838a7717fa174417d830703bd02560db84410a4210843c586190d5a16d453e8bfd16fd015632e831f02ce03c40a784bd0ce62c1c5368a76800f0c94180833b0cba30040788975171e0d141a38343000e0fcc02080450f3a00942e48ceb03da22fc4ba8345068e2ddc35c86f70b76098434b8153098a341a022c65d021e0fcc3198af7063e059c283404192ea2e3c4b7865d029e0b6c25e84c50c0a181c3398b57063a2e8c2dc825f0d7e2732003c32506021974600897501e2198c444887f0d4618cc18e897104be001c006885d03420c1c66582fd04e604a42d18be5169e1114443400d81e216740fa81f302a9001e4ba8b8f12de053c16d84bd098a2d3c30286070ce62d5c2dc86be8003024400981b701e20cbc19680070fb2212c42280010fa61f2c4bb87090d5a1c54627836314fa04ec15c82bb0082078c16b8029001a02b4420400d86c60ae441d813b009e0aac0dd4001836e211442587d900021c9c3c0836300de0aec0a64001836e211442587d901e225bc4ba8b8f00aa210416289cf0206281c00680950576104c1b187250e521cb44bd86d90f0e0b9409d8b2d0a42072c00084c50d2e1a543a586ed0285003607881b7139e041c08182c5171e037c02287250e5225ec36c82e50276072c01486970d422a5c34881010dce1d2c5a7800d03fd01560db80f101320aec20983630e521cb436c878702762cb428f805b107613ec1838054813303c44ba896f108a1f640be80df10760c1c10988571442160c02a403f812a06dc25b813b0daa1b640a18783169e08ea006c37b088d001e0488013036e0c94180865d0132043c0788003007e003400387d30f961f443e789770e121ab438a89750f0e313c1b18a7d0276046c5dc82b9016a010416b8029015602b608c82e4815706dc078813b00522ee45c78a7d001a197405b84bd098a2ec466488c90b9e07b45b7810502ce06c4462404181e2281c0564007802603c40db803f001a024419283010cba0264087863b00060b6400382bb08260d8c39387290e5a25bc4ba86d90f0e046c5c78a7d02762cb4290805b000212f42628cc90b7230242f085df0e961cec41285a105b607b42aa83530d2d001e07881b7001a001c055400d8082273c3f44007836e03c4003800b001a22e45da82c5139e041c3aa875d12f625dc38486ad05ca313c1b18a070276085c1218a0b0556078c027825681570b640db819105b206dc078896f12ea05f416b80df0156273c0818107008a1c94394872d12f61b643c382e50276072c01486950d422a5c359810100be2d3c543404581e22e3c16c81b7189e)) (q (ReplayFast.packedGroup 6 0x44420988a3090e0c1c44d80e10daa2e24590407b800222b403e809110be03540db88a5113e1f9403d84c5097e021c3bf878b136a25dc1b18c4f057603cc1f84087800222b403e809110be035403d84bf097a05c40db80ed114602c44578087060202b43e989770e2a0d8c08088ab09f626aa080cbe5060e226c028834d01fe085c2bc8a5f1161021e45681b7114a227c3f28663062619740808725042a26d42bc88b100ee22ac27d842308be261c28f85fd0212194c2f187a680ef26d44bd8be5090e0c1c44d808700ee0592080c1b706c60aec06f84ff135502c642f88ad036e00fc060887d056a0d8c3928215136a17f42f088b10c5e02c439140ed800222b403e809110be035403d84bd036e17cc0a280c1915a13ec45584f710be0124357803f841200fa024c6310cc60684060804880f705c40db88a50fca198c076877f0f1626d44bb836305560ad415d887d00f60eb4056831301be03ce27f85be80f7228c0a2807b0ba6082468040ed836e01bc05e851b0a4203e454384f709f6104c45181111156121c183889b01c21c942fc836281c3229444f87e512f626d410f823507e20b9411188b081bf06dc1b18c4f056a30fa024c65d16e619cc27888270a8201244ca879a81ab0004456807d036e22cc4f087b30f0e01bc3da89770f5626d404888a5113e1f9407c80cd067e227432e8279004f0d1c1a181b713c21ed44bb8c4f0f661e1c3d689750d5a146c2908d070b3213ec2098b770d9e045409c8135004e262a066c3630576067a060c4dd082d02b64518301047a195c19f8631090e1a0469586830bba0e9458a84f716790246048807d000222b4056883f0992025c1a1889b16d222b41208d4101d603046b088aa81832d8405bc5851161025e0008097115902b6048807d000222b405684bd016e0cec19f83010cba332418f816716e62da205bc4bd048235144cc859d0e4a228c10a8585116218bc05ac0b10e462da2058c39d074a315445540ad800222b403e82410122350404b833b067e0c0432e8c01063e0c740b3809916d102ae6ca827281331f9c5b98673014213c40eb88270f3616d45af4097848235140db889f0fca26642ce87250e4e1cb445189b512ea1e1c03785210a36102c206841309f6161400388ab1162180c24383a515a610fa01ac33b06860cfc44d889d05f200d432e831d05fa0a7c63f40958c7a1ecc3c387ad12ea1ed43568977036e22943f280eb099206a422380bd0a420ab41f087370b2a2f52048c00102dd022e32e830080fb000c000881c80af161441a40558a7e1aaa01fc5d30fdd00be32e8670800f1a040bb86828003001c0008cfa80132e94004811509f627dc1f1837e801b015c09d400780021aa400383430002024419d8331119e34443468a41184634a44de8331161618cc322858512be14fc64283b9145e15742ea827d18ee0c72003c0011b7622ec0018091000228cc078868d066206dc48489351482001c694800d143a0b144e7802f0fa625dc38486ad0e2a0524503402f86620b141ec894d01e206dc4e78107020624d44098909005e281c0f1805512b6300c0f686950d421bb42bc895f007e1c94393897b12ea0b942318227123a04045a78a7a807f1bb40db8c4f007e1ae202ac6310a6a191448e858312be2d945f18429163617342ea837308ce119400b8c7702ce12ec25e8dc1088d00be07881b7139e041c16287070e0a26143c38729171e035426280e0801b000c3468a33000e308c6944007866224d44098909036e03c415c859d0502247439287270e5226d44b789750db229f409d8b2d00ae05f40f38535129a03042f18104800300046e280010122001c006833b06860cfc4618045060100360008ce9000224ec001882d001a230c0178939002b042c00a402f80060244000893b000e1974006802f1186043c4168055055601f433985cf0fc6059c21888a10a1602060b383cb030602140e3407d87e6197426e80f30f922cca02ac631127606dc1b1897d0e4a03fc4bd89b500aa24442318487127e17842fe857909ee24f42388617145501561d681410b1e24f2017c8c3058a20b40db886f0572306c4be893f021624e4093813e801b0244003865d021e0004377897113b60214006886f060e0afc07986730b9e1f8c0b380130642030c13e825c801b001c0008091000620b415c893b133219744b886ef13b602c40b881b7123e23c43fd8663005e13ec00689388083161449f400d8b3a0032017c72d0f0e1c944da83e3023a146a006c9110c660fcc2438a810f6e172409f40079baa00060008091000e0cec1a1833f118e0c04197832d10a601144484007800600044188091065e0cb419288910602001c393870d0dae1f2c429865d021e003446382c517f6040c0838041034606cc01784dd02ce004c0668672805f19741f9880511f2249c63987c9005e0f6c4398025163d0106162865d01e2200c47c8927189e0d8c3e382bb005e129426e816718660fc45d883e5148a241c3ae8709140d00be32e83f3100a31cc3e4802f040e0f6a006c8530cba043c1f980f1100a277c042800d0346004c63987c9005e0f6c106820700f900be32e83f3100a31cc3e48a6501120f6a005c5cf04d60a12003c97512de0244000832d11220cbc4298325060219740878003106203c440288f9124e002c46382c5140e) (ReplayFast.packedGroup 6 0x195c42f81b7114a227c3f28363189e0aec00387d30fa21ab438a8787026a04ec014806309fe0d2c08485f3113602d61838110805706dc080802a8127020421c800110fa0124001881d00b222d403f809710be021c41f88a5113e1f94189865d021e024c25e84bf098a332401f85b90b9e22bc4138167016a1c9439389b512ea30cc2aa8442816b06dc1b18c4f067201ec15d871f000e1be434e87cb0bbe14ec35f81cd04c1024e0db81010226041406f40818872000443e80490006207402c88b500fe025c42f8087036e229444f87e501c603bc04083010cae024c25e84bf098a10ec01f88af001e14f439387810f960332049c1b7020a024c39287270e5a26d44ba87870205024e32b81b718ae13e427f810501c6313c35c86e1187a057416981cd062a1c6438b87870f960492040c43900020124001881d00b222d403f8097010e20fc32e810f010212f466485cf0126209a040c0590872000445a80490006207403f809710be021c41f865d021e06dc0f1810501021c94396878700de146c07c8099817a2a1c27b84fb114622ac0888487060e038444d4081862620fc40e81b7114a1f9445a836301be0aac0c3800b104e1374040408790be06dc452889f0fca03ac264808702021e04079802a812f10e40008059116a000c40e804900fe09046a2859d0b0a266445188b10e4a025c3178215097a02d203fc81d00fe0d0c44d863310be0c1c19f889d06760bec11988b105fa197418f8c8d08b6160c088407f867e227432e833b063e0c740cd807f03e222bc199883f1802059c04c8b6280ff0cec19f889d0cba0d0c44d831f02b206dc43e8045161220fc075882b01d6167445184c90686226c3198347068a06dc45287e5017603e429088ab0826121c5bb86b902461cdc35a879b00fe00943ae8b4681cf18f43d587ad136a25d416c8bb501cd044e0db811281f706dc13b836281231ecc3c387ad12ea050c048852081cf06dc3d9878700de1ed44bb87ab136a039c26280cc81cf1eb44ba8a99028500ae0db810501ce313c35b86b106c6315c27c80fb0efe1e2c3c089b50d5a25d4340813b0056111a07dc1b7020a039c6278a8701f203343e986ad03fa04ea06bc167173900260db863d00121ecc3c38bb8801306dc31e87b50d5a00343d987870f5a25d41a3834506860cfc5388a7d165a2ddc35c87370d9e1c6c00481f103d20ce4264818880b310e400080030ca2131c40e87e5036e016406b88b3028618f206bc6630d1a10e400084c70ca2000c40e81b700b2315c27c84ff0cc6052202cc0fb000610e4000881d114a1f94263805911660c44120802680b310e40008343113603ec001881d0092078c183885f00b222bc26386510cc61a345b1853511561f0c21185f10b721a94582856080b30d0c19f81b7114a227c3f284c70ca207dc0f480590d360b5406b87c3084613ec2a7851b0f0e182a06bc651022a016626380e3084e341c02c87550d4a035c3e0879f0a9e199208ac1e903ee0d0c1a283470ca21a6c3688115027d03ee0018439000220740db87e5098e194409888b30c7a1ef43d587b3136a1e1c05e80fb0a42050c44f87e5068a0502098c4390002131c3288003103a06dc0988c5709f613e427f86630222000c40e81b7029a2a1a098c4390002198c098413f898e07a402c8c3d0d7206d436b89830aa6199202cc4c700b104c61a1889b0c66190202cca7d0dae25d46388557088d012621c80010092016409f40d9933e279a006c0ef00190166001814f0686226c3468c23116a207442f8155067e0d0c44d8633068a0d1c19d88b5098e19440db88a5113e1f943bf878b0f02085435686f512ea260c6838665066e0d7c0988059036a13342de86bd01b21b8c0ad415598ba13ec45585351a8104c627d842315be117c09880ff154d016607f811506061b4410b86bd00b209220a7c8b5098e1944001881d036e315c27c84ff0d1a05260a4814d916a1944452889f0fca1e2c3c0897713060a042e38664829322d4328881d098e06dc62b84fb11562a1c29a88a2824710cc0918470827f000c0008049027d050e62b84f90f561ed43d687b3136a25dc4ba878717ae04920a0c5bd0f4d04fe40e88b50fca227c45288b3036e1944263863d0f561ed43d989b512ee1e1c07d812b0482009c092c0bd024904ae45981298b36217a093c4f105e104764bc836282331de454c41138226039e3968787036e039a089c7290e5a1b643c381af0275041615d841315120d8a015c36500560ae45ab837500bd040e32b8c5709f203e45eb8006820313fc05e8c570f0203ce4ba8a9881cf148403787250e4e1ca44da89750db22efc2238a99177a0d9400340d996622734621851b084a1aec3c040d58ce21974614407f8d5a0b84073807f02e502465eb86030afa01ea03ec4b7027101ee32b86530caa0ce439083cc80930354000809110be22b403e800300f60cec1a1833f11360c0431983070cba0c7417e8ccb14d60c7c0cb80d90336323422d8111081e012441f816d0d8a06b41ee8cc9194e22ba024c30708b60444024814480f70004456807d0122217c06a81b7113e1f9403d883f01d61324043877f0f161e044da897712ea0d8c6c3844705760dcc07688af132e2e3c1bd8603000d03b62e98af0810f132407581b700de26e405d80bd0a4203e454384f71156)))) (q (q (q (ReplayFast.packedGroup 6 0x307444d8ab911560d0c0858423005e0c0432b8098805f00bc056883f056a06ac075811c80fb30f4007807d0d7103362d5854a817b0c2c40e40bb858a0d0c05e8a9c80af015c5cb4093903a22c424e830b185d015e4008009004e015c0968093116a02ec2bc895f0c5e00d446782c5019a163c48e849913aa337c06d80df153a17f44a687d30e2a118a06fc0270a2613dc05e894d074a2cfc240856b0496093c5ac85a90b660a1452040db8bba19dc54e894d074a2cfc63d852704a10336162862f004e163c48e849901821f4c38a86df08c62532060c2c501e2009c28986810d0617742ef84f7167e253421186df065e1c344ba89ea806b0c1c01a40bd858a03c436f832f0e1a25d40a540bb80120cec1a188cf0c660c1c17d823300b1026e24c89248127015c18980090482009c32885c101760c1c2bc8331066a227c3f288a51162226c1a180bd0fa61f2c3e887cf12ee1c544c187650ed2133433284bd0986030415d82af0126026c08382e705c6181c16782270dda1bdc35382610b4d026e04d81530df6098416781d305c9024e2ef8b570d4e041c376809305cd030632884cd060e226c1a188a50fca227c2e0851306c6068c0d281b30b0e17ec2c7840b1146105424c87530ea214cc35386b709ee168c14687bf0bda22ac63d83a504a102f6198889b068615e445287e5113e17043288681156a177c2f184f70182133433284c30d4e1ce400785f5068622c401383630e4a08542c788a3074202f2007c1a5001d030627b85e311360d0c3e289770ace1eec44d83431162009c0d281b30b1e08543f2889b11462d1405ec499046a13f445540bb804e15e4198833707ee22c441f89c1185e14bc295809080af002402b830b196d015e01380571072127461780598af2257a02bc009004e015c198881d00b222c202bc56306620cdc1fb881d107e12740b481c102ae0244033806f0f35002602b80270012022c42f4057804e002434480bb00ae04b45398a9b0c660c3202bc009004e1a2405d849913aa009c02b808b00d102ee01380090116009c00486891a3e02cc35780bb178a27b2058c65d005e02c205dc4e50bae19d2059c02f19e202b204ac09513a9022e192808b0d120cbc196866880d31a2403440b18cde19c468985cb09aa2ca41998a7680d3127403440ad90fa0c4c32e826301aa344c2e780ac805f13a401740ad89aa209a04cc2cd00a21bfc38785370f9a2b5c2b6409385c60b3c113406193460142024ccbd011a018a004c05f0c5e024c43d8099065a2264585853f11762e5c4de8009145e157413e85d50b9a31dc5e580490c3100260628383071631dc3d280090c31016e06281c1093a2054184805b02ae01bc27387a518ee01844ef4099916a024e0498d28809721340258a6081270cc4049812d00be009c21c809916d20c3404b409980be026419583010ca20cdc15c862f004e10e45b4853f012e1f9c1fb883f07e602b42b9856f073a2ae42ee86810fa61f444bb876506c6068c05985b90ab22d941068d410f3621341db806f016102ce32886810f9e1da43e887650f96260c3f3859d114619942fd884d097a102c058c8ab0a66108c5f340ad8fce08e4176896b19ee2bdc41384e70121026602f833f06020cec19b8591115e0fdc41f8af719ee209c2ea8b8d16c5025e3178c2f1732025655c842881271b0c0138cb506620cd41958337060220fc0e0887d07e60244037879b0b2216744578047114502461f9818502fe02240b1879a810f058c037817e810321ec2c2895e80ff25d44fb407b98ee33d45e5405f80be34a203bc265058501be26b84e700c71f2432f801e80bf16146a3405b95660c640bf4059893a30ba024c4b9064100fe319849d0fee30bc4af4035846618cc67084831572036c2ba402b8c6e2a2a014c41b015d009e0038439000222b2007c1b30d71002630a84350f91001e21c80010006012402c881d0fca227c452800711660024013863d0f6a25dc3d581b701f6039c07580e301de024400784c50876073c0e8807b0f3d009e21c800100b222d4004833f113a000c40e80071166197413c88a50fca009a004c0030872000440e8007116618f43da8977036e090410584390002016445a8003103a001c459863d0f6a06dc04a883f04820c44356800d114a227c3f28049067e0d141a38009006a038c07f81b516ee1ae434b871b03ca0ce2003c0030872000440e81b7114a227c3f28059116a01240f1807f012e217c01580fb056a1c94394872b0e5a26d436c87690f0e01bc07c803f097a0204031813b0052001c209805b016617ec45184fb0bc222ac45880ad0cba01da003c007034e194c27f86930be61ac402f40818b72171433987ed115d018e00184390002207407780e3036e016402488b500fe025c42f802b01f61c943968787007e12f43958769056a021c41f88a5113e1f9403184130bf6147c2ef80c1169e22bc0f586a080c7000c21c8001103a03bc07181b700b2012445a807f012e217c01580fb0e4a1cb43c3803f097a03e403789b5010e20fc452889f0fca001c0d3865309fe2d3c2f986a1114607ac05888ae807f03e403781050132146a015c4390002000c02c88b5103a025c42f804900fe06dc452889f0fca21f404080930602195c01584bd097e131401f88af00c61c9439489b50db202b45e7800680c7) (ReplayFast.packedGroup 6 0x19431186270c3a22cc44d88b10096217c61080350d1901ce18382331922332c2f6854501ba30ba025cb9700520194313889b0482353c31188b10c3a22cc2c888af009634fc4514047808e187403288b300fe011c31380651136353c184807280ff011c032881c80fb120c3fb407389160772023c047005200244778b9300e6013c1928093110101ce03f8047173d01be3d5863c808f030401380090052011c03780730cba036c0e084e90b1a037c03e865d0131037e27481c10cba0cb407340db804e0024014804700de01fc039883b01ae20f42c0858d10ae314442a40d7865a20fa060c06f102e009c0048029008e01cc060881b01ee1c2a060c32d103901fe2cd80c100de011c01380290012166c039407d87fa0fcc5d881330f1901ce41b8859038213a42cf83fd07e601f2037c32f00fe0ccc014859b10be013e037887c808f011c027802900e6292c192809391ca16042c688e318a22382039c047009e00a400488b30d5e01be2c0858d01b5011e0138009005201bc06f804f01c6011c19683050b0216342cc80931126221c44a849b00e60fac0904047804e0024014806f01be013c071804706b20d5c3f380af00da160455788b0809f035c027859b173d035e02780c180122e4a027c0df00de00a400480270cba038c2cd85810b1a1664027883b0fbe21dc43a886906b20d5c0e084e90c6e14fc24d80af170e049c30c841b173a12d4299406f96aa002441b8029004e037c40b84e90b02163406b80c100de20cc1ab8b870bd9020e1e8808280ab18dc02a409f9882278a041c09f0105012e243804a81bb18e45c040b193de02c2026c47d0099031603289ce8177150c3a6402d8c5e00b2049c65d0cc6024c27480c51762359c00c80ba81271974377809310aa139426a85d3165209ac2a08321038a16dc06e8b0d0bdd02661e5809881cf22bc1e5807a81c7197442c84e9116628c4070c8111acd037e004832f025620744598581161e22c206dc8af18a222c206bc8370b362062060c65d102e20d4037883309d23004119863713d2323c3f740bb80221e32050c4e909ca135441e8af71651026614e81271125024e42a8bb1107901ee5b98672809f19742cd858d107621d4274831f024e2e1c06b4047903a0c1401582968053002401385130126011c4098909126a2584014863d0f561ed43d689b512ee1ab44ba80bb01e2013c04b832f00cf02643418bad0141013e00489610c7a1ed419288e70d5a2054013833b0686233c197885b017a03fc520836115ee2a8403d804f011a019c30686ef13be25ac15f8419019d019e181823300cd02f6078863d0f6a1ab41b081348177011c45a4095884a1412033c58112bd00a6004804712c2024c0138839116a290445d86a9038203142c0895f0052253404387a500ce081c044803d030a0dcc04a4029890a20542c6859912b624740398a61074a0f1c118811f0051011e198804680df20d40a88832808f1944049804700de01fc31e87ab0f6a1eb44bd89b512ee1ab44ba898317462ad434084cd0bba177c2f18097017603bc44f87e51a56140445580bd042e08cc44d82e305ca0b3c54b40bd8c6a31ec4d68c9e81772eb45d58bd2812f06cc15d836280df0cfc44e8093066a0cdc19d8027107e21f41f98af719ee209c273808d00de081c65e879a80df2bdc67b8827011a139c3f3809100f225aa023c093103a2e5c19a802700120cdc459858d0b321f9c41f887d115e228c0e083f3093601cc0238a0500de0242049c0090126025a04cc6530caa0262050c6810d06178c3b640998c060462006cbaf06c22ddc0068aa1104a057c16d40938662024a04bc17910f5025625e861e8127217c2cd807f801222ca03ec18500af02243d040398b0a21ea017c58510e100260178057004e10e4004808b0d12036c45883ad01290026017800900ae009c03e812d0072024c4af862f0a7e00d44678a4111761aa41048be316ca0dcc1f785cd16b22f2c55c84d706460d0c07880270a26253466680bb00fe0302049c331007300bc0048057004e22c445a862f0a7e0cdc41f8bf107ee0fe41048be316ca0fbc2e6882709ae059c01c866112fe1e6a03ec02f00ae00240138439012620e403e895e8127009c004802f0662024a03ec30b012d00be01780270116160c03e80570012009c0178de70662290445d86a90412142440a80a10baa17345e5407d80fa160c0178009004e158c1d580f10a2635ac6f38499124a28741a1833101e602ec5a5407d805e002403e8583004e0024017856301320eac198883901c6247203ec30b146500be004802700fa1a2460e8c23115602f444d8343021600bc180806180c22e6a05ec0bd143e207203ec00900ae009c2c1807d116a228c19b883f066a21f45f882090a121f9c05085d50b9a209a050c56101420e0c031407d804e00242c180e10ac60eac07388ab01be227c3f288a5116a226c45186510216126469587d30fa225dc35687150eca1b7c17187bf059e088c281807d01e71f4c356810b00fe318c09b407f80fe1f2a06fc0e101bd039e2b183ab017a207445180e3893a28fc03983c70a62055a070c09b1145037e1a1889a813318c4241864a80af02640138057011622ba04cc02700ae022c02b85790131036e34488a3116212644ea4099804e0024049812d0d1222c431780350c8a)) (q (ReplayFast.packedGroup 6 0x33341a18861117a162c465805d8c5e14fc2b682a716ca27242ae85a90c3219846344025866218cc23e8ccd0cfe14fc6aa856d0bba009445681b71146217c3ed88aa804b11f421c8651066e22b40db883f0fca2294451885f1156017427d8bef0fa61f443568787192a04e428f80d301fe10445bb86c901fa0094047879a809f0cc402740b780b23332016c62f005a2d643ce865f016d0386247842b180a31845f440598856186432f80590a4611e2007c53f0c66003a06fc42b14b6219c649404f816a013c03fcbf1066e01fc1fb40b7885e186203fc07f107d013e39f80b5091e000c096804f1a520c3461780b6809f02d42478035066e1f9c1fb80df107e1bbc271804e81bf197c330805909be209a06ec68d184502d619880468143001443740919152353c00440358006012c01a8091014221ec05a8955017a233c1a180c1129a036e23e86311a4d03060328014817b24743468c211a7102d604880350096028443d80b39322123c034c32f10b6138c40a8a4100aa0fcc4e3842f0f4a081c04480690309025644c809511750286048822a812f0cbc4e3885a812b138c40a805506b20d5c4b58bdb015d0246198803480ab09c44e34035916a22bc025800306560cdc4728055006a11f4318885f07ee20fc03f8d26806b0cdc4558d4f10be0fdc41f803511360d0c085807f115a13ec696872f133e18b203fc3f30fce123c27189c7085e09c43cd820701120244034c18313fe2bfa01ac12d1156217c3288633060e00d445681b719aa22c411983cf03161f4a01ac85f006a280a02ac5971145013e4b580908097011c032800919f500fe002893e8073042c4bd807f058e0b8a006c5d70b9e0b7c5914003801a22cc0258039007e20dc032800309220c9419688e5065e225c09e8858809700344598991007e003401c88b300ca20dc00184e10cba0cb4197889701c2216201fc00d147500ee01d836a80730034014c005128100360068029009600e4185864b0c36000c50f8cd7181500e602a804b001a00e401f804f00ca000c045804f00ca000c0148069070e0cc44af862f13aa14fc5138a2f1912134c26f852d17960f242e685a90066083c0ea856e80d30194001806909c622ea034c33112be18bc29f809508b63334034409588720f5a039c62f0a7e01a65ac856d054e016e2d48b64807f013c032800306120cc401f4039801a012c02780650006022c01c800d00960cc402740598c2a197c330805198d21142027c0510006217c02780691169013e028804f0005015602c800d00960154032800300e6022c4ad405980e60034025805500ca000c014805b061623b402c806789c2019c3fb405b801a012c02a80730af2016c032800300520c94472808b148222ec27189c711fe043202dc06500062604344895f064a239c520805b1175024e2168b6e80e70034025833100a9019e308845280ab0144001804f116a1a2427080b30e2101463138d4f02ea226a027c33510fa2fc419b883f0382138c048404b801a011c032800900060cc40458942808f00144544029891612746a78002801b207465a883900ca0024416800d064a2084045832d065e206c0728816801b13bc006400f8b5e3212006c32f102d002e27684db00c50016023800d000a03c4005832f00cd002e002800b13210016006800b0052198c023812d0872227c45287e5113a195c025861d0c7a009c2c087ab0f6a1eb428988b112f626d44bb834f0d021a0c04b83290bba20fc03384e9000a013c0d2812f001e1a8c0288c3d0efa226c31b8233135a22bc29e84230129013e005800d0096187431e87b512ee227432b87ab136a159c34040059a8a099c002404b801622cc00486230c4a189c458889b00960c1c05a80550289012e459809300110036005833f0f2d002e01480470096002c30e863d004e1ed44bb800d00ce03c441f84e90142013c32e82b506c6068c1e580728143002c0258047001a019c0788128801b002c30e80470c7a1ed43568027009600a419d8343018203c4006832d06c204d407f80a110fe210432e8c0116121e7404484e90fd60c74132896b0309028632e80a1017a036c5d8896481b7160444a40bd8c6e08cc181400d808e002c30e863d0f6a1ab406080f116fa04b421c87ad12ea046c1a2834706861c2431d8029062202f445f800d10c102f6096833b0cba0c7418f83d5053e076c63f82fd01fe02f2060c00b00521874013804b107e13a432e833b19ee01ce03d8a628017002c30d80650c46189c6a788b3113622c4039800b00ca22cc049c6231162189c44d8d4f10be34fc4518b6116d1002e0258029004e00244598859012628c427488110cba0fcc04c87a10112002c15f82bd015e25ac056c16103010266408816318020c84150896b010d002e40882070112002c141828b04ca175c4b580131645024e0048879116600a4013804b10b213a432e832d112e2ec4326404b865e024c02580290666013a049c04b065e22cc00486230c4e226c10988b08097012c1978128809700a4126800900ca217c0258333115a1a2405640678c3a011c31e87ad12ea1ed43568b7d176a011c30e863d0f6a25dc04b87ab136a0b643d689750d5a009c28980290cc6019a030c06111c901fe313897b136a2fdc36f404b808e17fc15c80eb132e2bec3ae867b1ab100a6023812d0052) (ReplayFast.packedGroup 6 0x28a017caf704e23274229401d8006003c02680010926353c328833117e234a419b83f7115622b441f84fb036e00bc3198aa9009e0cec1768c57097a114c30b8421003a028c458404f8fce2bdc1388d8f08a500ce1c383c5077e031c03a803313f10136001800f025a01341868cdf00bd0136012800f0932013445a804f0d510136012800f09320cc45f8833707ee1f9c41f805506b20d5c4e380af12d610b420d851114a10106583831f063a32340eb827d015500960238331004900e63468c2a806f001402040019a9e0004048402b8d1a14d2012c9431af20022007c00f11662644012802b001e00dc32e8c81009a00e444b404d801e010e19688b280732764021806a806f003c01b8b8b11661e4c0004037801e22cc4c8800f004a22cc00289410cba13843398671065a225c00685cf0bae149459187b102ce24aa016c72f0dbe0364316402b8052003e012805b001e320423e8c53075218c4015842b065e10dc508402b88560874508400f80b600ac0078025000600dc026802d11ca01c4016c05100720164666805d0a7e314452e802d0182248202ec05905ee0cb4060810b11220174104892f0172100a02ccdd301da0824497838d0172136463c403980ce333445588ad113619fc0db80390efe0162028cccd19a2249433f8051065a0eea028c0ed089e24ba026c03700b60144012403780b600ac00780250006013401b88e500e30c9445188ad036e08f44e9805880d312b444d4037999a00dc109806900cf019c45e40698c5e01a403881b709f60db2038c65d115a0cbc429832d09de2244339810f0b9e2d6463986170bee0f2c0ca850e80d3163c4a34037995a00dc17b858f00cf228c48980c1122900de319812d060e2a3c5168ccb0cba19fc19782b1065a13bc4b883bb199202bc08785cf019a32bc4cd801f006d013602d802b001e00940018689091e019c18389d5009a2394034807d059a1b7c038407d8cae1c3c3e683251a5501c604588aa80d323242bc88ca80b700ac012805b00d2189c0048c1d00f9016e02d802480bb06ac07480c4805700ac04a802500e20014437847d142e017407a883a80e30254015802500e20174472859d010d02c60028072813f00145c240718b3a01c204ac02b004a347c04a885f00ca000423e832f142e20ea04ac85f00ca0024640886e80e722a4032807c80e30014488402b801e00940018d4b012a2394015807310e6345c0db862f00e101ce4388625001221bc0398b248057027c0158086813f025404f8051891e138460b86150cb2196c028409f9a9e00245c24095812a21c442f809f10e606dc06088610c6601c6438887309f621a46668d170be614fc2b680710efd027e3128009009a21ba04acccd012a16744518913122a030427d88bd0c6606dc15c80a313322464392853f0ada01c64da8070812b1a240584087864a228a03ec001115100ae192802a80e7123c20e8615138d01866bd8009127500ae455802b115901664558cc51159013632e8c16805706dc3ed400f804a000c19d833f06862394026800f005618c40348c1d0856314c1d4853f136100ae6a78009005601640308ccd05ee14fc52e802c80c304b4319807280b3230c00086891845003e0018025067e2394026800f00b20176215847d0c6219744d8853f0752017427080de80b301640328046801f000c012833f11ca0d0c007844b10c1003e19d8343009a353c02c8061025a0114666833b001e345c2ce8a5280c3226c666800f0cfd016600488a900021a244f78dd4809b0d0c02c806100d211f421589c3009a0c1c0f0889a80d318c402380650002002403e83071185018602c865d06860cec0968061117a18cc034406180b20d0c19d812d00b600ac1978061008a0672039c65d00d30c1c17e8c8d063d01864208213056100ae44d8307005619fa02dcd4f0012016c454405980b2018445180650012244423e8a1714a5018602c806908fa285c0308d1f10bd01a6023806500b7022c000405986860cec0968d4f001201644518911117a0cbc022884880b304b46a7805b0116000402c8061865e167441d405b90be165c4574059808a167443040458c66011432e84ef141219cc18e8c8d160e2ff4181405787e606140438056804b009451d403580b20fcc276808d134e00d202ccaf719ee2c8a01accbd0f4100960018035004a01640348b9700e618c402d8d7f0012018202dc631124a0ef402d407392aa253405e88cf0686030445a4069804a1182030c4071285016e6be8009128611f402e4059804a00d40028943091e01643188be901c20ea429f80b7172d0166012803500b200144a1848f124a233c0018ccd129a042c02d895f00d2018202dc48f0c5e14fc6178c0f16b215b4125805a80d300144a1848f00d222d202cc025000a250c247803510f60254039842b0c6216144af853f13aa01644e384a911c901ce43d891d199a162c039895e812b009460388e5000a250c24788b5009f0cb404a4025800602d4027802501b6037468c808f866200be3218651113622ac1a1810b09f630c2012c04f004a00ba02ec42b00a500be6088d170662228c2c588b0804b013c05a803500061cfc198847d199a009402e812d011e027c012808f0ca2034c01784fb130e1f4c3e887150eca18b444d402f88fa00bc4a440d3922a162c4a8408f88fa))) (q (q (ReplayFast.packedGroup 6 0xfc43e4041803e010201fcd9b003e049c357803f09de005453b405d80d2224a01fca410b96269201ec04f0cb61d7c02e839700ae04ca015c42f007d005e1c88089007a009402180170baa00ac3798a69018e01da037c58d10a9004e1a1862100de13ec310897b042a26d44c385fd13ce180c2ee82e508ba085c1ce8569002501ae4f7892f1752013a029c053006d01a62c6800280cf166c001406582ce2fb45c288a9066233ec006800909ba13c43f14059865a22a200ac66102ce0052010c42d00b2259a00fc01f0cba027a00fc01f09d61bf200fc6590cb631a4032801f0042008a032c65b0cb2185400b84eb08ad018600f8021002e008a02fc01112c50176027867080b7144c0e34027837a009a02cc4d3004d015e297802680ab138c01340538386009a028c4e9004d013e2708026809b123c013404b891a009a01ac5d10069011e2c08002808b185463b84ed071e115a01cc2bf057a00da00ac015007205fa013c0271159010e13585cd0511009e19880268083004430c4027804e22b200dc01b0077006430c4027804e00044aa868f064a237c11488a6804f009c49d400f801e00ea004c00f001100fe007836e8073003c51b4037801e02ba015c38f04d1008e0018dc711a61e6c197800f0cc600143db836f07b63274229802b004612342cc876a8057003c00287b70cc60f6c64e863b0a2611d2003c02b000d00d65c680068067289c003402f846e001a00dc547000d006631b8006802715c400340118a7e001a007c013002200bc32e800f05ba029c052835d006a00ca008c7e70036004400c80368027006c008801911a5003e3f38325014e029404e8ac10072006c00c8011001e1e3c19787e6801f00fc40a809d014e029400289db0452000c31d868f007e205432e809d014e029400d8019002200144ed84ef0ce608a43f3832d0ef6003c21681670bee0c84294827f002500fe331802e80731fac31b8633102216040034037865e1e3a01ac0a70036269418e8cf7160e34841ef40338036004400c80050f6d001e01b88571a6a257c002893f11620cb4192889511c6001c4a884e11992175c2e78c5b0cc6203401940079bd634d44af800709de00fa003c0070005003e00785cf1349001e4b28d47000e24fc01a8bb11aa500d630a8c3b0069009e0328026800f144c4588065000d00de19788b0806b196c32c8c5a8067059c004402f9a221f9a016c3df0042005c00f836b06de1142015c63511d5000631d80008053043c60a866e804b136c5e1401d811200f42ec826b050500560c180bf02fd003e0878adc801b197c66e4009830605fc0468085022d000e00080250012000c275806b09c223640148d91112d000e01280090002003c001800d119a189c1a1801512a600b44a5847b188e0e0446c89d8802b0004004800f11660cbc42c832d112e00744c8400d804a00040068859092a0024000800d10b2003c24688b30052225c00a899080530004021400d801a009400480010d1e0ccc44b8b27065201ac47285cf04c50036000800f004a0024014848d09c20ccc44b800d0ce500a624684e10c2a1d1c46c4025800228ea00ec4e3091a20441f98a2512160e2404c836a802b138c408803506ae25ac02b4009805200060078001090e002421580151902314c1d28053001e00042438009002a320462983a5085634ec197801d154a215200ec42b0af22a9442b40158002003c015800f003a00040048487085600dc1988096801300040258005183a01ca000c00f0012005401c84930002190c0018033068600940168ddd005e22aa016c10b0059009645688a709de0cb4448832511ca19740124033801e002400a84930002226c034832d09de21fc19288e50cba332408784530b9e024a00ac003003a00040048033002a346c0208331016501060018001003a002401980151a3600de03f88b480670004677402f865a13bc447845309de1854216810f01a219ca012ccc9021e173c0188c72802b190c1a1808f129a005445a40098002190c0048003118624e41a1810b004a00bc030802d89f600b2000c00f003a18cc1838bff0136000200ec00f003a00dc0238c53074a124c2158053006e011c007801d18a60e94691401d801e011c2498003025a00741868c2f006500760208b9f0006007400780470066217c096832f107613bc3198bff09260112020c047001e00cc615801d008215341c38a2f0cd6199c2e885d31a1610b403d832d05390106001804f036e01040198563001e0eb415c89990e4a1cb410a89b50f0e0b642c888fd128e13ec026404f808e18cc007803317fe00dc00e8493000604b4456878509de0c944728045808a33243d482ed149e34ba020c00f0066011c00e8003025a0cec19f88e50cba013c1c38a27008228ba027c003008e0074096833b067e239402285910bd100ce0078047000604b41d580331a45013646885fd130e0f8c1d085df0caa2fe2019c4930065011e0588037803a003c24c868913aa00e401b80a080731264270890b182d00be0458046803b003c00e802b0072003c00e8005128600bc04040398072003c015801c8073003c00e80b5007200bc1988d3a807310ac2438cda805f0e94070401d801e01340008039003a22d4520804d12aa21ec001800f0002253419288e511760cbc27d81b7102a124c4af802f0676) (ReplayFast.packedGroup 5 0x5e04e816302c21e9401b808900ee01ba00ac08500da02540df807d02f6033c0b383e917950036354832f00020cc4196809d07a60f74048800d00c605843d2808900de003e0338d2880170cbc000832d0d52027419880530872002c3d28089008a003c2028091002a02a40b08971063615fc0bd40158662014c197800f1466008c4a6800100aa06dc25e89a906620cb419780010d52014c04e800b0f4a10e40078405012202240378d2905720154519878b12ee266419d8096801f0cb419780010d520274198805300161e9404480a50306005406180cb0192003c04e800b0f4a0114044802501220c5c5e580830039003e1978001065a1aa404e833100a6002c3d280a5002a0324044800f00e9005604e805300161e940448183014a063c01b8049002e009c00a401780fe005a007c331065e000419686a9013a014c005800f08b21e940438d2900fe167448e849300e22582013c05300b601c4026896080470cb4354833100a60cbc000809d00161e94215802312b610ac0138b190b1e2472013c47d08f605ac4b04023800202241c8807f0086327422b4005800a008c19888a88047016445480811706236c4a1802900ce21bc02888a90046019404680a300f200e401380ac80cb2e0c46d89431152019404e806710de0264030808f014101965c1806511b500a64a18b8311b61974001863b1bbe22a45d4832d00510206197800080471974040808700460cbc0008163064201dc04980270301028632e8a15064206641978039000202840b1802280e3256c2ca887a807710b432d803a80df00e4043807480d70cd445a4049810e01e200ac0771216116418e800f0091002e0058014807b00f4018403f80e22ea401f400180022164037883f01ae0c9442188bb000a213c000806a80a700144a1404985420a6c03a4015802a012201fc053007d029e2af803e807b00f401f4049809200fa00bc017007d01ae035803e8087010c01f4039807200fa052c133007d028e546803e80f701ec01f401d803a00fa03cc079007d002e005803e805300a401f4009801200fa006c00d007d0286523803e813f043c01f406380c600fa04ec3f3007d020e041803e813702ec01f40998fe200fa04bcaf7007d0256559803e810b021401f409384f600fa048c26b007d023e2e7803e8113022401f408d811a00fa045c5d3007d021e103803e8103080401f407f841a00fa03ec2bf007d01ee2a48b0280e301c401f407784ca00fa03ac283007d015e02b814680e7081401f4071803e27b202ec209007d014e00f80511761009e013805280af015c0c2403f807e0fda010c04b004100fe002888d00ba)) (q (ReplayFast.packedGroup 3 0x2e004800a801b022c0064035814e0032019c073001900c6020800c8053017c006401f803e0032010c0210019009e01a800c80230044006402581360032011c5cb001900762e8800c8017000c035812900160036034800c802f002444d4015885a209a007ccc911dd003600488ae800f001c455400b80ba000c02380330891000627780008013000c31d8009065e000400284ef065a0c9406a8ba90016003432d866700c2023402b400d865a000c004863b000a0cbc000803f064a002c27780d51752027c0308031009600f2005c659011e26940024009865e0004198832d0d52002c006800f002a005c0048c9d0009) (ReplayFast.packedGroup 2 0x2380050006002c00c801f0022000400e802300762b72000c003000e0ccc000800e800f002400f8007004a00bc019807b002a006a003c011001a00d400c802b0061000e001800b000e00dc02780290042012c01380230059001e0058039002e004c1968011003e001a01cc003001a00a401bc0090891))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449825 : (runProg 6 (evenMask 217) (s2449825,get4 s2449825 0) p2449825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h44 h52 h56 h58 h63 h74 h89 h90 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,Z891,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,Z1121,Z2254,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z494,Z4093,Z494,Z494⟩,Z1392,(R u63 Z2394 63),Z3563⟩,⟨(R Z702 u94 94),Z1749,(R u56 (R u52 Z2652 52) 56),Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,Z932,Z2064,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z321 71),(R Z4021 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2270,Z3327⟩,⟨⟨Z529,Z4115,Z529,Z529⟩,(R (R Z1498 u89 89) u94 94),(R (R Z2461 u44 44) u64 64),Z3604⟩,⟨(R u71 Z751 71),Z1788,(R u52 Z2671 52),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R (R Z2140 u44 44) u58 58),Z3088⟩,⟨⟨(R u71 Z363 71),Z4040,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1232 u96 96) u120 120),Z2333,Z3390⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,(R u32 Z1559 32),(R u121 Z2519 121),Z3652⟩,⟨Z797,Z1866,(R u56 Z2764 56),Z3876⟩⟩,⟨⟨⟨Z178,Z3982,Z178,Z178⟩,(R Z1044 u5 5),(R Z2194 u44 44),(R u121 Z3150 121)⟩,⟨⟨Z443,Z4059,Z443,Z443⟩,Z1361,Z2367,Z3443⟩,⟨⟨Z628,Z4165,Z628,Z628⟩,(R u32 (R u30 Z1609 30) 32),(R (R Z2593 u116 116) u122 122),Z3718⟩,⟨(R Z859 u89 89),(R u37 Z1906 37),(R u63 (R u56 Z2811 56) 63),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3928,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57)⟩,⟨⟨Z290,Z4006,Z290,Z290⟩,(R Z1127 u94 94),Z2258,Z3302⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,Z1430,Z2415,Z3570⟩,⟨(R u7 Z710 7),Z1753,(R u52 Z2656 52),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z944,(R u57 Z2076 57),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z330 71),(R Z4025 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R u37 Z2291 37),Z3335⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,(R u32 (R u30 Z1503 30) 32),Z2471,Z3616⟩,⟨Z769,Z1814,(R u101 Z2729 101),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3968,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z991 u28 28),Z2144,(R Z3101 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4044,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1244 57),Z2342,Z3415⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,Z1564,(R u121 Z2532 121),Z3663⟩,⟨Z811,(R Z1870 u116 116),Z2778,Z3881⟩⟩,⟨⟨⟨Z182,Z3987,Z182,Z182⟩,Z1056,Z2205,Z3187⟩,⟨⟨Z452,Z4079,Z452,Z452⟩,(R Z1365 u28 28),Z2371,Z3491⟩,⟨Z637,(R u37 (R u1 Z1677 1) 37),Z2613,Z3733⟩,⟨Z868,(R u101 Z1933 101),(R u63 Z2824 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z912 u90 90),Z2029,(R u121 Z2937 121)⟩,⟨⟨(R Z296 u69 69),Z4010,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),Z2262,Z3317⟩,⟨⟨Z514,Z4105,Z514,Z514⟩,(R (R Z1446 u90 90) u96 96),(R Z2434 u127 127),Z3577⟩,⟨(R u71 Z736 71),Z1758,(R u56 (R u52 Z2660 52) 56),Z3806⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z950,(R u121 Z2102 121),(R u121 Z3028 121)⟩,⟨⟨Z334,(R Z4029 u90 90),Z334,Z334⟩,(R u32 Z1193 32),(R u101 Z2310 101),Z3351⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,(R u32 (R u30 Z1513 30) 32),Z2481,Z3620⟩,⟨(R u32 Z774 32),Z1822,(R u101 Z2740 101),Z3861⟩⟩,⟨⟨⟨Z152,Z3972,Z152,Z152⟩,Z1004,(R Z2164 u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,(R u57 Z1251 57),Z2354,Z3427⟩,⟨⟨(R Z595 u74 74),Z4148,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u63 Z1569 63),Z2551,Z3689⟩,⟨(R u1 Z821 1),(R u101 Z1891 101),Z2796,Z3885⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,Z1067,Z2219,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z456,Z4085,Z456,Z456⟩,Z1375,Z2375,Z3506⟩,⟨Z652,(R u101 (R u65 Z1704 65) 101),(R Z2643 u116 116),Z3746⟩,⟨Z877,(R u101 Z1938 101),(R u56 Z2862 56),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3940,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,Z2052,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R u7 Z314 7),Z4015,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1161 71),Z2266,Z3322⟩,⟨⟨Z522,Z4109,Z522,Z522⟩,Z1489,(R (R Z2456 u44 44) u64 64),Z3595⟩,⟨(R u71 Z745 71),Z1762,(R u56 (R u52 Z2664 52) 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z961,Z2117,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z344 7),Z4036,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 (R u32 Z1200 32) 56),(R u101 Z2320 101),Z3384⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4132,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u30 Z1525 30),(R u57 Z2490 57),Z3644⟩,⟨(R u32 Z778 32),Z1846,Z2753,Z3868⟩⟩,⟨⟨⟨Z158,Z3977,Z158,Z158⟩,(R Z1020 u116 116),(R (R Z2169 u74 74) u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4055,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u30 Z1305 30),Z2361,Z3434⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,Z1591,(R (R Z2588 u116 116) u122 122),Z3710⟩,⟨(R u65 Z847 65),(R u101 Z1898 101),(R Z2800 u120 120),Z3897⟩⟩,⟨⟨⟨Z190,Z3996,Z190,Z190⟩,Z1103,Z2250,(R u63 Z3227 63)⟩,⟨⟨Z461,Z4089,Z461,Z461⟩,(R Z1388 u89 89),(R u63 Z2385 63),Z3522⟩,⟨Z687,Z1727,(R u56 (R u52 Z2648 52) 56),Z3754⟩,⟨Z882,Z1957,(R u56 (R u52 Z2878 52) 56),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z285,Z4003,Z285,Z285⟩,(R Z1123 u94 94),Z2255,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,(R Z1393 u89 89),(R u63 Z2401 63),Z3564⟩,⟨(R (R Z703 u74 74) u94 94),Z1750,(R u56 (R u52 Z2653 52) 56),Z3760⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z935,(R u57 Z2067 57),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u71 Z322 71),(R Z4022 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),Z2271,Z3328⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,(R Z1499 u89 89),Z2464,Z3613⟩,⟨Z758,Z1791,Z2700,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3964,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z971,(R (R Z2141 u44 44) u58 58),Z3097⟩,⟨⟨(R u71 Z365 71),Z4041,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1233 u96 96) u120 120),Z2335,Z3395⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,(R u63 (R u32 Z1560 32) 63),(R u121 Z2523 121),Z3654⟩,⟨Z799,(R Z1867 u116 116),(R u56 Z2765 56),Z3878⟩⟩,⟨⟨⟨Z179,Z3983,Z179,Z179⟩,(R Z1046 u5 5),(R Z2195 u44 44),Z3158⟩,⟨⟨Z444,Z4060,Z444,Z444⟩,(R Z1362 u28 28),Z2368,Z3446⟩,⟨Z631,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2594,Z3719⟩,⟨Z864,(R u37 Z1907 37),(R u63 (R u56 Z2815 56) 63),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,Z906,Z2011,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z291,Z4007,Z291,Z291⟩,(R Z1128 u94 94),Z2259,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1440,Z2421,Z3572⟩,⟨(R u7 Z722 7),Z1754,(R u52 Z2657 52),Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,(R u121 Z2093 121),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z331 71),(R Z4026 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2299,Z3337⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R u32 (R u30 Z1504 30) 32),Z2473,Z3617⟩,⟨(R u32 Z770 32),Z1817,(R u101 Z2732 101),Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z998,Z2145,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u71 Z369 71),Z4045,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1245 57),Z2344,Z3417⟩,⟨⟨Z591,Z4144,Z591,Z591⟩,Z1565,Z2537,Z3665⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),Z2784,Z3882⟩⟩,⟨⟨⟨Z183,Z3988,Z183,Z183⟩,Z1058,Z2211,Z3198⟩,⟨⟨Z453,Z4080,Z453,Z453⟩,(R Z1366 u28 28),Z2372,Z3495⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),Z2633,Z3735⟩,⟨Z871,(R u101 Z1934 101),Z2845,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z915 u90 90),(R u56 Z2031 56),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z304 7),Z4011,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),Z2263,Z3318⟩,⟨⟨Z515,Z4106,Z515,Z515⟩,Z1447,Z2435,Z3578⟩,⟨(R u71 Z739 71),Z1759,(R u52 Z2661 52),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z952,(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨⟨(R u7 Z339 7),(R Z4031 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u32 Z1196 32),(R u101 Z2311 101),Z3352⟩,⟨⟨Z557,Z4127,Z557,Z557⟩,(R u32 (R u30 Z1514 30) 32),Z2483,Z3632⟩,⟨(R u32 Z775 32),Z1831,(R u101 Z2742 101),Z3863⟩⟩,⟨⟨⟨Z153,Z3973,Z153,Z153⟩,Z1017,(R (R Z2166 u74 74) u122 122),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2356,Z3430⟩,⟨⟨(R Z596 u74 74),Z4150,(R Z596 u74 74),(R Z596 u74 74)⟩,(R u63 Z1571 63),(R u52 Z2554 52),Z3690⟩,⟨(R u1 Z823 1),(R u101 Z1892 101),Z2797,Z3886⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,(R Z1072 u69 69),Z2220,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z458,Z4086,Z458,Z458⟩,Z1385,Z2376,Z3512⟩,⟨Z674,Z1712,(R Z2644 u116 116),Z3749⟩,⟨Z878,(R u101 Z1939 101),(R u56 (R u52 Z2865 52) 56),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z2055,Z2999⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4017 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2267,Z3323⟩,⟨⟨Z523,Z4111,Z523,Z523⟩,(R (R Z1494 u89 89) u94 94),(R (R Z2458 u44 44) u64 64),Z3599⟩,⟨(R u71 Z746 71),Z1763,(R u56 (R u52 Z2665 52) 56),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3960,(R u65 Z71 65),(R u65 Z71 65)⟩,Z964,Z2124,Z3052⟩,⟨⟨Z360,Z4037,Z360,Z360⟩,(R u56 (R u32 Z1202 32) 56),Z2325,Z3385⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4133,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1553,(R u57 Z2493 57),Z3645⟩,⟨Z785,Z1848,(R u56 Z2754 56),Z3873⟩⟩,⟨⟨⟨Z159,Z3978,Z159,Z159⟩,(R Z1021 u116 116),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z428 65),Z4056,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1312 u28 28) u58 58),Z2362,Z3436⟩,⟨⟨(R Z620 u5 5),Z4156,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1603 u96 96) u127 127),(R (R Z2589 u116 116) u122 122),Z3713⟩,⟨(R u65 Z849 65),(R u101 Z1899 101),(R Z2802 u120 120),Z3898⟩⟩,⟨⟨⟨Z191,Z3997,Z191,Z191⟩,Z1108,Z2251,(R u63 Z3230 63)⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,(R Z1389 u89 89),(R u63 Z2388 63),Z3524⟩,⟨(R (R Z699 u74 74) u94 94),Z1729,(R u52 Z2649 52),Z3756⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2883 56) u64 64),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,Z897,(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,(R Z1124 u94 94),Z2256,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z497,Z4097,Z497,Z497⟩,Z1428,Z2404,Z3566⟩,⟨(R (R Z704 u74 74) u94 94),Z1751,(R u56 (R u52 Z2654 52) 56),Z3761⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z938,(R u57 Z2070 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R u71 Z327 71),(R Z4023 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),Z2276,Z3331⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,(R u32 (R u30 Z1501 30) 32),Z2467,Z3614⟩,⟨(R u32 Z764 32),Z1799,(R u37 Z2712 37),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3966,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R Z2142 u58 58),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4042,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1239 57),Z2340,Z3412⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R u63 (R u32 Z1562 32) 63),(R u121 Z2525 121),Z3656⟩,⟨(R Z808 u96 96),(R Z1868 u116 116),(R u56 Z2766 56),Z3879⟩⟩,⟨⟨⟨Z180,Z3985,Z180,Z180⟩,Z1051,Z2198,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z450,Z4062,Z450,Z450⟩,(R Z1363 u28 28),Z2369,Z3458⟩,⟨Z632,(R u37 (R u1 Z1666 1) 37),(R u52 Z2600 52),Z3722⟩,⟨Z865,(R u37 Z1910 37),(R u63 Z2817 63),(R Z3903 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3930,(R u1 Z17 1),(R u1 Z17 1)⟩,Z909,(R u56 Z2025 56),(R u121 Z2935 121)⟩,⟨⟨Z293,Z4008,Z293,Z293⟩,Z1129,Z2260,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z509,Z4103,Z509,Z509⟩,(R (R Z1441 u90 90) u96 96),(R Z2432 u127 127),Z3574⟩,⟨(R u7 Z723 7),Z1755,(R u56 (R u52 Z2658 52) 56),Z3795⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3951,(R u1 Z44 1),(R u1 Z44 1)⟩,Z947,(R u121 Z2096 121),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z332 71),(R Z4027 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u32 Z1187 32),(R u101 Z2304 101),Z3339⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u32 (R u30 Z1511 30) 32),Z2475,Z3618⟩,⟨Z771,Z1818,(R u101 Z2736 101),Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z999,Z2148,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z370 71),Z4047,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),Z2346,Z3424⟩,⟨⟨(R Z593 u74 74),Z4145,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u63 Z1566 63),Z2541,Z3666⟩,⟨(R u1 Z817 1),(R u37 (R Z1888 u5 5) 37),Z2786,Z3883⟩⟩,⟨⟨⟨Z184,Z3989,Z184,Z184⟩,Z1060,Z2217,(R Z3205 u122 122)⟩,⟨⟨Z454,Z4082,Z454,Z454⟩,Z1372,Z2373,Z3500⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R Z2641 u116 116),Z3742⟩,⟨Z873,(R u101 Z1936 101),(R (R Z2856 u120 120) u127 127),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3936,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z916 u90 90),Z2033,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z305 7),Z4012,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1151,Z2264,Z3319⟩,⟨⟨Z519,Z4107,Z519,Z519⟩,Z1473,Z2437,Z3579⟩,⟨(R u71 Z740 71),Z1760,(R u52 Z2662 52),Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨⟨(R u7 Z340 7),(R Z4032 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 (R u32 Z1197 32) 56),(R u101 Z2313 101),Z3373⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4128,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u32 (R u30 Z1515 30) 32),Z2485,Z3633⟩,⟨Z776,(R Z1840 u44 44),(R u101 Z2745 101),Z3864⟩⟩,⟨⟨⟨Z154,Z3974,Z154,Z154⟩,(R Z1018 u116 116),(R (R Z2167 u74 74) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u1 Z398 1),Z4053,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1256,Z2358,Z3432⟩,⟨⟨Z597,Z4151,Z597,Z597⟩,(R u63 Z1572 63),(R u52 Z2557 52),Z3707⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),Z2798,Z3895⟩⟩,⟨⟨⟨Z188,Z3993,Z188,Z188⟩,Z1076,Z2221,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z459,Z4087,Z459,Z459⟩,Z1386,Z2377,Z3515⟩,⟨Z680,Z1723,(R Z2645 u116 116),Z3752⟩,⟨Z879,(R u101 Z1940 101),(R u56 (R u52 Z2866 52) 56),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3942 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R Z2058 u120 120),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨(R u71 Z319 71),(R Z4018 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2268,Z3324⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,(R (R Z1495 u89 89) u94 94),(R Z2459 u64 64),Z3601⟩,⟨(R u71 Z748 71),Z1765,(R u56 (R u52 Z2666 52) 56),Z3830⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3961,(R Z87 u74 74),(R Z87 u74 74)⟩,Z966,Z2135,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4038,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1209,Z2329,Z3386⟩,⟨⟨Z577,Z4134,Z577,Z577⟩,(R u32 Z1554 32),(R u57 Z2497 57),Z3647⟩,⟨Z788,Z1853,(R u56 Z2755 56),Z3874⟩⟩,⟨⟨⟨Z161,Z3980,Z161,Z161⟩,(R Z1022 u116 116),(R Z2191 u44 44),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z431 65),Z4057,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1341,Z2365,Z3437⟩,⟨⟨(R Z621 u5 5),Z4159,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1604 u96 96) u127 127),(R (R Z2591 u116 116) u122 122),Z3715⟩,⟨(R u65 Z853 65),(R u101 Z1901 101),Z2806,Z3899⟩⟩,⟨⟨⟨Z258,(R Z3999 u90 90),Z258,Z258⟩,Z1109,Z2252,(R u63 Z3231 63)⟩,⟨⟨Z465,Z4091,Z465,Z465⟩,(R Z1390 u89 89),Z2389,Z3540⟩,⟨(R Z700 u74 74),Z1732,(R u52 Z2650 52),Z3757⟩,⟨Z885,(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3927,(R u1 Z7 1),(R u1 Z7 1)⟩,Z902,(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57)⟩,⟨⟨Z288,Z4005,Z288,Z288⟩,(R Z1126 u94 94),Z2257,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z499,Z4098,Z499,Z499⟩,Z1429,Z2409,Z3569⟩,⟨Z705,Z1752,(R u52 Z2655 52),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z940,(R u57 Z2074 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u71 Z328 71),(R Z4024 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R u37 Z2278 37),Z3333⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,(R u32 (R u30 Z1502 30) 32),Z2469,Z3615⟩,⟨(R u32 Z768 32),Z1813,Z2722,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3967,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u52 Z986 52),(R (R Z2143 u44 44) u58 58),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4043,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1242 57),Z2341,Z3413⟩,⟨⟨Z589,Z4141,Z589,Z589⟩,(R u63 (R u32 Z1563 32) 63),(R u121 Z2529 121),Z3661⟩,⟨(R Z809 u96 96),(R Z1869 u116 116),(R u56 Z2767 56),Z3880⟩⟩,⟨⟨⟨Z181,Z3986,Z181,Z181⟩,Z1054,Z2201,Z3186⟩,⟨⟨Z451,Z4063,Z451,Z451⟩,(R Z1364 u28 28),Z2370,Z3488⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),(R u52 Z2604 52),Z3724⟩,⟨Z866,(R u101 Z1932 101),(R u63 Z2821 63),(R Z3904 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z911 u90 90),(R u56 Z2028 56),(R u121 Z2936 121)⟩,⟨⟨(R Z295 u69 69),Z4009,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1135 7),Z2261,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R (R Z1442 u90 90) u96 96),(R Z2433 u127 127),Z3575⟩,⟨(R u71 Z733 71),Z1756,(R u56 (R u52 Z2659 52) 56),Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z948,(R u121 Z2100 121),(R u121 Z3027 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4028 u90 90),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z2307 101),Z3341⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u32 (R u30 Z1512 30) 32),Z2480,Z3619⟩,⟨Z773,Z1819,(R u101 Z2738 101),Z3860⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,Z1001,Z2154,Z3105⟩,⟨⟨Z386,Z4048,Z386,Z386⟩,(R u57 Z1250 57),Z2353,Z3425⟩,⟨⟨(R Z594 u74 74),Z4147,(R Z594 u74 74),(R Z594 u74 74)⟩,(R u63 Z1568 63),Z2548,Z3670⟩,⟨(R u1 Z819 1),(R u101 Z1889 101),Z2788,Z3884⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,Z1064,Z2218,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,Z1373,Z2374,Z3503⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1703 65) 101),(R Z2642 u116 116),Z3745⟩,⟨Z875,(R u101 Z1937 101),(R (R Z2857 u120 120) u127 127),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R u65 Z23 65),(R u65 Z23 65)⟩,Z917,Z2048,(R u121 Z2942 121)⟩,⟨⟨(R u7 Z306 7),Z4014,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1158 71),Z2265,Z3321⟩,⟨⟨Z520,Z4108,Z520,Z520⟩,Z1487,Z2439,Z3591⟩,⟨(R u71 Z742 71),Z1761,(R u52 Z2663 52),Z3826⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,Z958,Z2112,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u32 Z1199 32),(R u101 Z2317 101),Z3382⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4129,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u32 (R u30 Z1516 30) 32),Z2488,Z3635⟩,⟨(R u32 Z777 32),Z1845,Z2748,Z3866⟩⟩,⟨⟨⟨Z155,Z3975,Z155,Z155⟩,(R Z1019 u116 116),(R (R Z2168 u74 74) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u1 Z401 1),Z4054,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u30 Z1293 30),Z2359,Z3433⟩,⟨⟨(R Z598 u74 74),Z4153,(R Z598 u74 74),(R Z598 u74 74)⟩,Z1590,Z2560,Z3708⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2799,Z3896⟩⟩,⟨⟨⟨Z189,Z3994,Z189,Z189⟩,(R u30 Z1087 30),Z2222,(R u63 Z3225 63)⟩,⟨⟨Z460,Z4088,Z460,Z460⟩,Z1387,Z2382,Z3519⟩,⟨Z682,Z1726,Z2646,Z3753⟩,⟨Z880,(R u101 Z1941 101),(R u56 Z2869 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3943,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R Z2061 u120 120),(R u57 Z3002 57)⟩,⟨⟨(R u71 Z320 71),(R Z4020 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2269,Z3325⟩,⟨⟨Z526,Z4114,Z526,Z526⟩,(R (R Z1496 u89 89) u94 94),(R (R Z2460 u44 44) u64 64),Z3602⟩,⟨(R u71 Z749 71),Z1773,(R u52 Z2667 52),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3962 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R (R Z2138 u44 44) u58 58),Z3085⟩,⟨⟨(R u71 Z362 71),Z4039,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,Z2330,Z3388⟩,⟨⟨Z578,Z4135,Z578,Z578⟩,(R u63 (R u32 Z1557 32) 63),(R u121 Z2516 121),Z3651⟩,⟨Z795,(R Z1865 u116 116),(R u56 Z2757 56),Z3875⟩⟩,⟨⟨⟨Z164,(R Z3981 u90 90),Z164,Z164⟩,Z1023,(R Z2193 u44 44),(R u121 Z3149 121)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4058,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,Z1358,Z2366,Z3439⟩,⟨⟨Z626,Z4160,Z626,Z626⟩,(R u32 (R u30 Z1608 30) 32),(R Z2592 u122 122),Z3716⟩,⟨(R u65 Z856 65),(R u101 (R Z1904 u69 69) 101),(R u63 (R u56 Z2808 56) 63),Z3900⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1112,Z2253,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨Z493,Z4092,Z493,Z493⟩,(R Z1391 u89 89),(R u63 Z2392 63),Z3559⟩,⟨(R (R Z701 u74 74) u94 94),Z1735,(R u52 Z2651 52),Z3758⟩,⟨Z887,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57),Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449825 ok2449825)
