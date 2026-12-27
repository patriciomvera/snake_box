import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2477327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294636) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 1712209) (lf 1144045712696983758)) (node (node (lf 385055) (lf 15302418532) (lf 385055) (lf 385055)) (lf 97318524526761) (lf 123709622493337) (lf 572024230268092478)) (node (lf 1677910025) (lf 68723570745373) (lf 123710025162911) (lf 3326271)) (node (lf 6644080675) (lf 8412670172895966150788) (lf 7047258185) (lf 1695879))) (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 5436219409) (lf 14362992726) (lf 5436219409) (lf 5436219409)) (lf 4094058533) (lf 14967070875) (lf 3162371)) (node (lf 981871590655615122) (lf 106115691372719) (lf 123710025212113) (lf 3342667)) (node (lf 6778331173) (lf 3837319128084159954952) (lf 7449976939) (lf 92369177608216))) (node (node (node (lf 581639) (lf 13893058618) (lf 581639) (lf 581639)) (lf 1062946280693907596) (lf 122609976533143) (lf 8523800663)) (node (node (lf 696339) (lf 139652204838996) (lf 696339) (lf 696339)) (lf 855785096552431766) (lf 68725718491165) (lf 3244303)) (node (lf 4228112407) (lf 12953526449) (lf 486445941139210276) (lf 3195245)) (node (lf 56627600613411) (lf 1679555) (lf 68726792478821) (lf 139648178307096))) (node (node (node (lf 92919001325701) (lf 15302393956) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 5973401625) (lf 68727732019261)) (node (lf 47832446984211) (lf 4501275802401721630746) (lf 9298167940976811344076) (lf 3309863)) (node (lf 15100797081) (lf 55531042021381) (lf 1071984270166769830) (lf 11543085063)) (node (lf 127005875364007) (lf 14832771277) (lf 130307497500845) (lf 138548935098396)))) (node (node (node (node (lf 548883) (lf 13087637548) (lf 548883) (lf 548883)) (lf 8560118009301034123428) (lf 6510223433) (lf 7449976881)) (node (node (lf 1187975) (lf 16913031292) (lf 1187975) (lf 1187975)) (lf 97318390276241) (lf 1008925627905638552) (lf 140754603065566)) (node (lf 14563877001) (lf 34638576148511) (lf 140202699579551) (lf 3227973)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 57731139051561) (lf 14362402902))) (node (node (node (lf 303109) (lf 116560447045686) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 6241853525) (lf 811059)) (node (node (lf 1450129) (lf 15302516836) (lf 1450129) (lf 1450129)) (lf 4026941476) (lf 68725987057755) (lf 3252619)) (node (lf 6241361947) (lf 140200686117023) (lf 6778806307) (lf 3227987)) (node (lf 6778298373) (lf 7969930299079227113608) (lf 7449960547) (lf 12886147096))) (node (node (node (lf 1630343) (lf 125356808634426) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 118761685827734) (lf 7986667575)) (node (node (lf 204805) (lf 138552827412566) (lf 204805) (lf 204805)) (lf 101717107875993) (lf 139103053766869) (lf 3227925)) (node (lf 1302683) (lf 1597507) (lf 15906676933) (lf 3285391)) (node (lf 30239724199971) (lf 1925327) (lf 7315693645) (lf 102265050841116))) (node (node (node (lf 110512261177481) (lf 13422362691) (lf 110512261177481) (lf 110512261177481)) (lf 16040452267) (lf 5973385241) (lf 68727664902204)) (node (lf 84023517546408279781031942) (lf 12752216234) (lf 53332690034775) (lf 3309867)) (node (lf 15100780697) (lf 117111747322053) (lf 1908841) (lf 12482723847)) (node (lf 1384489) (lf 15906611405) (lf 1957999) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 116559775957036) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 60480388137008)) (node (node (lf 1433735) (lf 13893173320) (lf 1433735) (lf 1433735)) (lf 483379) (lf 6376104027) (lf 140203706269886)) (node (lf 10404368998033204142098) (lf 69823216672815) (lf 1843297) (lf 3211591)) (node (lf 24741763391523) (lf 8486430125394151096454) (lf 7047028777) (lf 15301927012))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 1761367) (lf 2072789)) (node (node (lf 221203) (lf 16913129596) (lf 221203) (lf 221203)) (lf 531458844581576742) (lf 53332555767885) (lf 3326211)) (node (lf 14832345243) (lf 140200551866543) (lf 1876069) (lf 3244381)) (node (lf 125905692565667) (lf 647245) (lf 16040960235) (lf 10201194520))) (node (node (node (lf 22541666230281) (lf 1572931) (lf 22541666230281) (lf 22541666230281)) (lf 3154468903) (lf 53332287348821) (lf 8389615675)) (node (node (lf 696349) (lf 138553498501216) (lf 696349) (lf 696349)) (lf 101717040758936) (lf 139103322218709) (lf 3326231)) (node (lf 12819095707) (lf 811075) (lf 61029808365639) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 7315497005) (lf 109961632350236))) (node (node (node (lf 95117487743109) (lf 1695939) (lf 95117487743109) (lf 95117487743109)) (lf 8781505959783715651750) (lf 5973286937) (lf 16980484317)) (node (lf 118208171548823) (lf 4094124077) (lf 53332690001951) (lf 3178813)) (node (lf 12953264273) (lf 117111478853765) (lf 57731273498665) (lf 548871)) (node (lf 26940786647049) (lf 663631) (lf 7449927727) (lf 11274936360)))) (node (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 6107603027) (lf 1007735)) (node (node (lf 927837191354318982) (lf 138551887888456) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 6376087579) (lf 141304224555201)) (node (lf 102814874558611) (lf 106115691405495) (lf 53332622934104) (lf 3195211)) (node (lf 6778298403) (lf 44535120437257) (lf 128108474212521) (lf 16912539772))) (node (node (node (lf 1105927) (lf 12482797626) (lf 1105927) (lf 1105927)) (lf 130303739076749) (lf 4353854988144777773126) (lf 974951)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 855785096552431766) (lf 53332555702301) (lf 3227913)) (node (lf 1302559) (lf 9371810785588483047582) (lf 486445941139456068) (lf 3244383)) (node (lf 125905692565637) (lf 876623) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 79790579942186610048679940) (lf 1695936) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 6510288983) (lf 8255266875)) (node (node (lf 30238247673875) (lf 139653278580836) (lf 30238247673875) (lf 30238247673875)) (lf 67624193466427) (lf 139103053717709) (lf 3178789)) (node (lf 10671595673) (lf 55530505183301) (lf 4353900032388126785574) (lf 10469212167)) (node (lf 100617059377319) (lf 6241755205) (lf 68726792233005) (lf 117658213859356))) (node (node (node (lf 112711552966797) (lf 14362894422) (lf 112711552966797) (lf 112711552966797)) (lf 3288703017) (lf 123709622509769) (lf 69826438225983)) (node (lf 118209782210711) (lf 68723570860061) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 1008911880251736208) (lf 125907840311429) (lf 7047274569) (lf 13422362631)) (node (lf 468400752277372936) (lf 1712335) (lf 140203773485287) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (lf 128105521160357) (lf 53331750395977) (lf 1076488969238724782)) (node (node (lf 647199) (lf 15435874371) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 119311307448473) (lf 572022031244836926)) (node (lf 48380189523976) (lf 11658900734477227884572) (lf 140202699612375) (lf 3350935)) (node (lf 2886000675) (lf 1630279) (lf 7047258153) (lf 14227767303))) (node (node (node (lf 73733) (lf 13087719478) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 1744981) (lf 1007699)) (node (node (lf 1187981) (lf 15033172047) (lf 1187981) (lf 1187981)) (lf 499763) (lf 122060556427418) (lf 3187075)) (node (lf 981886983952629915) (lf 106115691372703) (lf 9445746397716005191888) (lf 3211601)) (node (lf 55528088969221) (lf 110514274869385) (lf 7315742819) (lf 94568200896536))) (node (node (node (lf 1122439) (lf 116560715481146) (lf 1122439) (lf 1122439)) (lf 1062944631225090188) (lf 122060287959238) (lf 8523800631)) (node (node (lf 1946361861) (lf 123159664394326) (lf 1946361861) (lf 1946361861)) (lf 104465886920854) (lf 105180088500219139439820828) (lf 3260687)) (node (lf 6375596055) (lf 17248559289) (lf 15906709733) (lf 3342701)) (node (lf 30239724216359) (lf 1794253) (lf 59930565189677) (lf 92369446043676))) (node (node (node (lf 110511187370117) (lf 15436611686) (lf 110511187370117) (lf 110511187370117)) (lf 16040468655) (lf 53332287332425) (lf 68727731888189)) (node (lf 47832447049751) (lf 4501284809600976371738) (lf 9298167940976811344028) (lf 3326247)) (node (lf 15101075615) (lf 97926090784102505085681668) (lf 127558852591782) (lf 11543830572)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 139104127393965) (lf 139648446742556)))) (node (node (node (node (lf 9518817198302440767492) (lf 109962706092076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 53331750363153) (lf 7449747505)) (node (node (lf 1302673) (lf 17046683715) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 1008925627905540248) (lf 140754603065534)) (node (lf 972878684850667656) (lf 69823216705591) (lf 8265145767599913156766) (lf 3293509)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 860233) (lf 15033171975))) (node (node (node (lf 565253) (lf 117659958689846) (lf 565253) (lf 565253)) (lf 1053944578930204834) (lf 6241820741) (lf 679987)) (node (node (lf 1712273) (lf 15435874383) (lf 1712273) (lf 1712273)) (lf 1499191) (lf 53332555816989) (lf 3260675)) (node (lf 6241624093) (lf 105015911309487) (lf 7181492323) (lf 3277139)) (node (lf 88255274378863047984037892) (lf 8560226109437932765320) (lf 8255299691) (lf 10201096216))) (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 999917878962077846) (lf 8523849851)) (node (node (lf 5704458245) (lf 139652339056726) (lf 5704458245) (lf 5704458245)) (lf 106115288604825) (lf 121510733455517) (lf 3211543)) (node (lf 1302679) (lf 565315) (lf 15906676901) (lf 3309935)) (node (lf 56628540137507) (lf 1794243) (lf 7315693613) (lf 12886179868))) (node (node (node (lf 110512261243017) (lf 13423370312) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 6510288969) (lf 68727664771132)) (node (lf 100615582834835) (lf 12752216218) (lf 69825498701915) (lf 3178801)) (node (lf 12953297041) (lf 125907840344261) (lf 7047274597) (lf 12483354682)) (node (lf 26940786663461) (lf 15906480269) (lf 7449960551) (lf 12886278184)))) (node (node (node (node (lf 1597573) (lf 117659287601196) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 123709085524113) (lf 495455339618631728)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 417827) (lf 6241869907) (lf 141304359002337)) (node (lf 10404369013426501148690) (lf 69823216672799) (lf 53332690051161) (lf 3227975)) (node (lf 2751766563) (lf 8486466157489704943750) (lf 128108608659657) (lf 15435874311))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 59926672416805) (lf 52232641470535) (lf 1876181)) (node (node (lf 679955) (lf 17046683727) (lf 679955) (lf 679955)) (lf 531458844581576726) (lf 68725987057749) (lf 3350935)) (node (lf 121506572230797) (lf 140200551866527) (lf 59930162520133) (lf 3277149)) (node (lf 95119098552453) (lf 630851) (lf 15906726059) (lf 13892780056))) (node (node (node (lf 40133852274697) (lf 1597632) (lf 40133852274697) (lf 40133852274697)) (lf 4228243499) (lf 5973401685) (lf 8523833451)) (node (node (lf 696325) (lf 139653010145376) (lf 696325) (lf 696325)) (lf 105565532782744) (lf 123709890928797) (lf 3195163)) (node (lf 14966579355) (lf 1614019) (lf 61029808136231) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 68726792429645) (lf 10469629980))) (node (node (node (lf 95118293082253) (lf 14227767363) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 123709622509781) (lf 140754468831452)) (node (lf 118209782161559) (lf 4094124061) (lf 69825498701855) (lf 3244349)) (node (lf 15100747921) (lf 125907571875973) (lf 860263) (lf 1597447)) (node (lf 468400752277372964) (lf 647239) (lf 8523735087) (lf 13892911144)))) (node (node (node (node (lf 1597587) (lf 139649520484396) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 5704933395) (lf 974947)) (node (node (lf 1187857) (lf 14227767375) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 4501428942933745877018) (lf 141304291885280)) (node (lf 120409073885339) (lf 106115691405487) (lf 53332622934096) (lf 3244363)) (node (lf 3020234789) (lf 3837319128084159971396) (lf 128108541542600) (lf 17046683655))) (node (node (node (lf 73735) (lf 13087752250) (lf 73735) (lf 73735)) (lf 792728653582860428) (lf 4353854988144777773078) (lf 974935)) (node (node (lf 10335994003) (lf 125358553464916) (lf 10335994003) (lf 10335994003)) (lf 104465954168998) (lf 68725987057693) (lf 3326217)) (node (lf 2080595991) (lf 9371806279240076607646) (lf 486445941139456036) (lf 3277151)) (node (lf 1368103) (lf 745539) (lf 7315742821) (lf 125354526933016))) (node (node (node (lf 79791760533807327459983364) (lf 14228652116) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 53332287348761) (lf 8255135803)) (node (node (lf 30238650343447) (lf 138553901154406) (lf 30238650343447) (lf 30238650343447)) (lf 67624059232299) (lf 121510330736797) (lf 3227941)) (node (lf 12953313437) (lf 55531042054213) (lf 4353927054535982366758) (lf 10470088732)) (node (lf 127005338443943) (lf 7315497029) (lf 110016824868412175078228012) (lf 123155772080156))) (node (node (node (lf 918820095555379332) (lf 15033172035) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288702993) (lf 123709622509721) (lf 572024230805094494)) (node (lf 6715326495144419672198) (lf 4094009373) (lf 105785658223678075989245982) (lf 3211583)) (node (lf 1335331) (lf 125908377182341) (lf 7047274537) (lf 13422878792)) (node (lf 468400752277356552) (lf 1695943) (lf 131407411994799) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 12886310956) (lf 548869) (lf 548869)) (lf 128105521160329) (lf 5436448841) (lf 1144045712696787118)) (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 106114751783081) (lf 123709622395033) (lf 141304358887647)) (node (lf 10268893321) (lf 1564735) (lf 122610245099679) (lf 3178821)) (node (lf 6644097059) (lf 56630687899719) (lf 7047258185) (lf 14228185172))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 6241820755) (lf 1007667)) (node (node (lf 1187977) (lf 15034081376) (lf 1187977) (lf 1187977)) (lf 417829) (lf 1810525) (lf 3195139)) (node (lf 981886983952621714) (lf 140200686117047) (lf 6913040483) (lf 3244369)) (node (lf 3020201989) (lf 128107668906183) (lf 8255283307) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 117660227125306) (lf 1237127) (lf 1237127)) (lf 1062946280693858444) (lf 999917878962077846) (lf 7986798679)) (node (node (lf 237593) (lf 125358687682646) (lf 237593) (lf 237593)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3326223)) (node (lf 6375858207) (lf 17248559281) (lf 130307766132933) (lf 3211631)) (node (lf 56628003282983) (lf 1925325) (lf 68726792478765) (lf 94568469331996))) (node (node (node (lf 92919001391241) (lf 16913006716) (lf 92919001391241) (lf 92919001391241)) (lf 11745452199) (lf 6510288981) (lf 68726792364093)) (node (lf 84022336846697872777953286) (lf 105015911211163) (lf 9298167940976408625308) (lf 3195179)) (node (lf 10537345169) (lf 97926681079912863791333380) (lf 1071984270166769830) (lf 12214255623)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 1135037413930598604) (lf 94569274638376)))) (node (node (node (node (lf 1106053) (lf 11543371820) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 5436416017) (lf 7315529777)) (node (node (lf 1433745) (lf 17047249022) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 1008925627771322520) (lf 140754602934462)) (node (lf 1269787) (lf 69823216705583) (lf 9371954918371161129118) (lf 3342661)) (node (lf 93469629776035) (lf 127008023060679) (lf 860201) (lf 15033491552))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 1053944579064422562) (lf 414379549934633028) (lf 549504032302579762)) (node (node (lf 1204243) (lf 15436734566) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 68725718605909) (lf 3285391)) (node (lf 414364153013288972) (lf 105015911309471) (lf 6913024035) (lf 3342675)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 7449960491) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 122060220711062) (lf 8389615723)) (node (node (lf 696345) (lf 125359358771296) (lf 696345) (lf 696345)) (lf 105565532897448) (lf 139103053766813) (lf 3227927)) (node (lf 1564831) (lf 581699) (lf 1062977070777794724) (lf 3342703)) (node (lf 56628540203047) (lf 1925339) (lf 8389501005) (lf 10469531676))) (node (node (node (lf 7379382255801213173892) (lf 1695811) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 53332287234073) (lf 68726725247036)) (node (lf 118207768879251) (lf 104466155389082) (lf 53332690034719) (lf 3211569)) (node (lf 15100780689) (lf 112713432342661) (lf 7047274597) (lf 1572871)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 8523735147) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 123156845821996) (lf 1204359) (lf 1204359)) (lf 58827831877675) (lf 1008921229322190992) (lf 60480119504944)) (node (node (lf 1695903) (lf 117661166649416) (lf 1695903) (lf 1695903)) (lf 417811) (lf 8255152219) (lf 141304359002305)) (node (lf 87421711769747) (lf 11732412989545260630046) (lf 53332690051153) (lf 3342663)) (node (lf 55528088969251) (lf 1646665) (lf 128108608659625) (lf 15436144742))) (node (node (node (lf 13221798021) (lf 139650191573046) (lf 13221798021) (lf 13221798021)) (lf 59927477755949) (lf 47834326425623) (lf 16913301716)) (node (node (lf 1812127763) (lf 17047347326) (lf 1812127763) (lf 1812127763)) (lf 531454995955236886) (lf 53332555767837) (lf 3178761)) (node (lf 14832345229) (lf 140200551833775) (lf 59930162520101) (lf 3342685)) (node (lf 125905692598437) (lf 745549) (lf 16040943787) (lf 116558433779736))) (node (node (node (lf 40134926016521) (lf 13423345736) (lf 40134926016521) (lf 40134926016521)) (lf 7449468971) (lf 48934106603545) (lf 8523833435)) (node (node (lf 10182981046451145162756) (lf 126459138850916) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 1531963) (lf 123709890863261) (lf 3244315)) (node (lf 14966579351) (lf 1630403) (lf 4353927054535982596166) (lf 10200743943)) (node (lf 100616656707747) (lf 6241787981) (lf 68726792429613) (lf 13892812828))) (node (node (node (lf 112711552868493) (lf 14228676692) (lf 112711552868493) (lf 112711552868493)) (lf 3288719405) (lf 119311441764553) (lf 2089087)) (node (lf 100615985488019) (lf 8389107771) (lf 69825364451415) (lf 3277117)) (node (lf 15101075609) (lf 125908377247941) (lf 7047274569) (lf 1105987)) (node (lf 3837138962656239321096) (lf 778319) (lf 69826438324327) (lf 116559507521576)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 6107619411) (lf 974931)) (node (node (lf 3288473609) (lf 14228774996) (lf 3288473609) (lf 3288473609)) (lf 3959840803) (lf 14967087323) (lf 141304291885248)) (node (lf 102815008776339) (lf 106115691405471) (lf 53332622901328) (lf 3260747)) (node (lf 55528357437477) (lf 3837319124235667931144) (lf 128108541313192) (lf 17046757502))) (node (node (node (lf 188423) (lf 109963645616186) (lf 188423) (lf 188423)) (lf 1062946280693907620) (lf 4353827965996922093590) (lf 974903)) (node (node (lf 204819) (lf 126458065109076) (lf 204819) (lf 204819)) (lf 104465954168982) (lf 68725718556749) (lf 3162383)) (node (lf 4228112411) (lf 12953575609) (lf 468429893160960036) (lf 3318163)) (node (lf 25841275035683) (lf 12175328519692063703106) (lf 8389501035) (lf 126454038577176))) (node (node (node (lf 79791760605864921497911300) (lf 14362869846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 5973401673) (lf 2072701)) (node (node (lf 47832447000599) (lf 139653412798566) (lf 47832447000599) (lf 47832447000599)) (lf 4501284810151336230954) (lf 139103053717661) (lf 3211559)) (node (lf 15100797085) (lf 55530236715013) (lf 130857454854342) (lf 11274616839)) (node (lf 127005875314855) (lf 7315628109) (lf 130307900350637) (lf 125354795368476))) (node (node (node (lf 253969) (lf 15033983072) (lf 253969) (lf 253969)) (lf 3288670225) (lf 119311441666201) (lf 572024230805094462)) (node (lf 7895918115861830975622) (lf 8389107757) (lf 123710025195735) (lf 3244351)) (node (lf 2617548835) (lf 7822338331541218279556) (lf 57731273269289) (lf 1695751)) (node (lf 92919941079177) (lf 1827023) (lf 140203773485231) (lf 138549740404776))))) (node (node (node (node (node (lf 286739) (lf 11543273516) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 6510223437) (lf 7449976913)) (node (node (lf 9961593105864873607174) (lf 16912449603) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 1008925627905638600) (lf 140203773386943)) (node (lf 14563877015) (lf 34638576148527) (lf 140202699612319) (lf 3195205)) (node (lf 3615787041520735256611) (lf 98530627489893313900199942) (lf 7047258153) (lf 14362001415))) (node (node (node (lf 4630585349) (lf 13893025846) (lf 4630585349) (lf 4630585349)) (lf 129205167055019) (lf 5704933445) (lf 811091)) (node (node (lf 11879456905) (lf 15301640271) (lf 11879456905) (lf 11879456905)) (lf 499749) (lf 53332555817045) (lf 3227907)) (node (lf 1286173) (lf 140200686117039) (lf 7181475939) (lf 3342673)) (node (lf 6778363941) (lf 8560262142083443769540) (lf 7315742763) (lf 102264782405656))) (node (node (node (lf 1368199) (lf 123157785346106) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 122060287959190) (lf 7986798647)) (node (node (lf 5704491033) (lf 126458199326806) (lf 5704491033) (lf 5704491033)) (lf 106115288719513) (lf 123709890977949) (lf 3178773)) (node (lf 423372451913875478) (lf 1153027620231119024) (lf 15638241445) (lf 3244399)) (node (lf 56628540153895) (lf 1794255) (lf 8389501029) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 17047224446) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 5973385289) (lf 68727664902236)) (node (lf 84023517438318590189256710) (lf 104466155389082) (lf 1826911) (lf 3260715)) (node (lf 12953297049) (lf 97926681115943859833552900) (lf 130857387475110) (lf 12214919222)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 1135037413930401964) (lf 100066832859176)))) (node (node (node (node (lf 1204357) (lf 13892943916) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 6510223377) (lf 60480388137040)) (node (node (lf 1302663) (lf 13422420040) (lf 1302663) (lf 1302663)) (lf 450611) (lf 1794139) (lf 1153061708313116862)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 9371954918370892693662) (lf 3162439)) (node (lf 1351717) (lf 7896134315035445444742) (lf 7047028777) (lf 15301640199))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 120960776315076) (lf 2072805)) (node (node (lf 188435) (lf 16912449615) (lf 188435) (lf 188435)) (lf 279253416822489110) (lf 68725718605853) (lf 3293443)) (node (lf 10537361549) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3178845)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 4501501009324950700074) (lf 109961363914776))) (node (node (node (lf 40133852209157) (lf 139650460008506) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 1777753) (lf 8389615707)) (node (node (lf 237573) (lf 126458870415456) (lf 237573) (lf 237573)) (lf 105565532897432) (lf 123709890928845) (lf 3277079)) (node (lf 10671579287) (lf 680003) (lf 1892455) (lf 3252619)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 8389500973) (lf 13087506460))) (node (node (node (lf 1155085) (lf 1597519) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 6510288921) (lf 17249050861)) (node (lf 100615985504407) (lf 12550750362) (lf 69825498701911) (lf 3326257)) (node (lf 15101075613) (lf 125908377215173) (lf 57731273498697) (lf 1572999)) (node (lf 26940786663433) (lf 1695823) (lf 8523735143) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 125355869110316) (lf 1335431) (lf 1335431)) (lf 10994520702001000833058) (lf 5839167571) (lf 59380607877168)) (node (node (lf 1695919) (lf 125357748158536) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 6241869851) (lf 141304358772929)) (node (lf 102815008792731) (lf 11732696719070832476190) (lf 436900847076180048) (lf 3162443)) (node (lf 3020202019) (lf 40136939708425) (lf 128108608430249) (lf 16912449543))) (node (node (node (lf 882795696314450053) (lf 12886425658) (lf 882795696314450053) (lf 882795696314450053)) (lf 59927477723173) (lf 52232641372183) (lf 1040503)) (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 531458844581478422) (lf 68725987057741) (lf 3211529)) (node (lf 120956816408716) (lf 140200551833759) (lf 59930162274341) (lf 3211615)) (node (lf 125905424130181) (lf 745551) (lf 130857723322538) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 1572943) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 53332287348809) (lf 8523833403)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 34638710399019) (lf 139103322218653) (lf 3326235)) (node (lf 14966841503) (lf 1613893) (lf 4353927054535982596134) (lf 10201653272)) (node (lf 127004935774371) (lf 7315529805) (lf 59930162339885) (lf 116558702215196))) (node (node (node (lf 95118293049477) (lf 14362001475) (lf 95118293049477) (lf 95118293049477)) (lf 3288719401) (lf 119311441764505) (lf 69827243532351)) (node (lf 118209782145171) (lf 68723570860077) (lf 69825364418591) (lf 3309885)) (node (lf 15101075601) (lf 117111747289221) (lf 7047274537) (lf 1597575)) (node (lf 468396903785332744) (lf 909391) (lf 110621361574202983892762670) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 12886392886) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 5839151123) (lf 974899)) (node (node (lf 5435957257) (lf 14362001487) (lf 5435957257) (lf 5435957257)) (lf 3959840787) (lf 14832853147) (lf 141304157438144)) (node (lf 120409073868947) (lf 140200686117051) (lf 53332488683600) (lf 3293515)) (node (lf 2751766533) (lf 3837319128084159971336) (lf 128108407095464) (lf 85772107743256))) (node (node (node (lf 319495) (lf 12482895930) (lf 319495) (lf 319495)) (lf 8707655931444491223180) (lf 4353854988144777674774) (lf 8523800679)) (node (node (lf 237587) (lf 138552693194836) (lf 237587) (lf 237587)) (lf 101167352037526) (lf 68725718556701) (lf 3211535)) (node (lf 6375596059) (lf 17248559295) (lf 486444291670442020) (lf 3309923)) (node (lf 30239321546787) (lf 1695949) (lf 7315742765) (lf 138548666662936))) (node (node (node (lf 92918464454789) (lf 15033958496) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 48934106505241) (lf 68727732019293)) (node (node (lf 30238650327059) (lf 139654889193596) (lf 30238650327059) (lf 30238650327059)) (lf 4501284810151336230938) (lf 139103053652125) (lf 3227943)) (node (lf 12953313433) (lf 55531042086981) (lf 130857454854310) (lf 11275395112)) (node (lf 127005875298467) (lf 14027432133) (lf 139104127639725) (lf 126454307012636))) (node (node (node (lf 647185) (lf 15301640259) (lf 647185) (lf 647185)) (lf 11215841098488869093392) (lf 123709622493385) (lf 572024230804963390)) (node (lf 1253401) (lf 8389107741) (lf 140202833862871) (lf 3277119)) (node (lf 2885984291) (lf 8412634141899923931268) (lf 860261) (lf 1105999)) (node (lf 128104447402149) (lf 1958095) (lf 140203773452463) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2477327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x259c1f4857f10c217741e784c70541259e2b4880512ce28fe0da854c8a43148451f4a478ad21dbc42c885308ca114c234885f10ba1ea4035852111b92916079844692970af415d80ef1295290e0b3817509c5290618285e90cf928fe23e838d147e138451ac49d088523762b988628bf718dc46e4521890a0e3427e8a3f075e27d41e78521082617ec51a844a947f0f8c1f083a6921b17a44864a3d86460c8404c4a3b834e066c3fd4a3981a21e7a496c28d12590cde19a8337013128de0ee89bc946b03c404c4a33894a28a2518c66b0c4610b2517c417087928a617e8a28945b102430b4a2b83b617fc2af44e585fa25ec48244e389ca0f0c2714a298b9e19b2513c64b0cd5289602280490899288e3b580989443035c2738446943f16d41144a1b835a088c11d4a0f84460632506c069041d1c6e20e84e908711a9e325867e8a2b05944bc42a190be116442b88510eda283c2e38a0d0812101c31d857f1436287c333866909521454353874f0e360ef4293853b0a7206640d482a106c618b4382841f0e131d44350800a8d4f18ec38986a70e1228840cc81a900160d8c20f8539087214941c44a218c76265429d83890c4e10e250fc6210c9e193429d8539077a06a438d8363143b1d3c3844a1b90be283c50cc57f142f171c5044a15860a0ac2508c24b0c21283650785c710be197434f857f0c1e17a4506851c941f217c32e88610c661a7c42d8a0f1421284e035820e942312cc22c851e941f2184319885b0966116442b88510812101c38b860d141e1fac43088550b3218cc42d84b3082e116442b8851080e1c5c319885b0b72173c40281b50a9a0d5c2164a0f90c218cc42d84b3082e116442b88510b1a034c2168a0b07b616f428c84e9141a0ef42f4871b0c2a1d3c204870906c9283627384ef0d12219a505c4b30c2e10241e987168d731d3c35c4a098966281e3368667054e271249cc2c512712816143834694071944500c4bb0cd51c8639083bc93ff06842c181fa93fb0a3c15a49fb88160e7a49ac2bf057a09ac49a494385ea250a4fcc06b075927de295852d11e127d61c6855c93e70a3c4d549f181b6036447b49d586b627524f7c409074127b6273844c93d7037432482b285cf045c17349e982d60c724f3c3850ab1279614582830131278e21b839e8dd709fc37580868d7f1afc04349e18a4a15524efc1dd0575273e2b689ce93bb102428f49db81ee0afa4ecc63d1069275e38d83bc93ab149429c49d381e611224e8c35b0b0215024e7c5250b9614ea46ec63911b9273607982c90579272e08282068e67075415d471d8e661ab61de86ad0e3927260e183070561271e132818b04592716310853a93830bc44e049c3844a090a4e0c291120926fe2c78409073d26f607982be93770e342c985629373191c0e382b0936f165410449b5807a00fc15a49b38c82192c4ae49b18ae2071c0f949af838e15f40fb49ad86320baa4d5c2fd055116ce1f485b3079d26a636187490dfd269e2e38668934b02a404c49a38016035435087510d8d26860dc81b1003d13f627e8442933f15fc31987dc933b03bc04c499b831e0aa2031c06306e20eb2131c0a904c6026238bc6670c46193c326842d077a034c1b287170ea21c12351c6a30e2e0ef24ccc0f31289265e2f784ef0d012656292853a93271d4c3524991881e185a4c7c3930b2e0e3a4c6c2eb09421a424c5c64b0cd126262d085a90a71261e0a984a10a19261620b843a8d070e7404f839a8d031a0c30c86809307195c16e49818c3e189433f497f8c860c2c159497d8b7209024bdc6250cd525e64b7809912ef045c19682ea92df087c4b749758bde183a4b9c38d089925c608c80ba8e331c641de496f86560ba24b6c59710c525ae1988333013125a627f868c92cf15fc43049658616219a4b1c22305dd258619682bc863b0c6c18e495f843e0c6c174495d89de19fa4adc14912930bac177814d1291256619782bc92af087c19882e892ab076419582b892a7059c0b4885e92a30c9c1948098929f12cc28f494d86320af24a5c1d9013125261338098928f07741064945871a11224a1c6510cd525064958860927f075415f493d864a1a2a49dc01f07d70d4c1aa83ac80f708ec11e83eb00f50c7618e809892730764499493784c224d60a6809892670c8415c4931850a0764107492f8c662042496c285013124ae292856d0a7924a61d783ad07be0e02493c38d0ac51b4e36587530da524962e5857f0a81248e10c86e50db924860da85990415247e241810a8dcb1d4c372487590ea007a48ec785113a026241dc83b0ed6007a48dc69310bd2466430817511991b9e3a486e6922f054c0904915861619fa489c087077a1afc3a9871880df01bc12249118b2a157a487c14f017203ea486c4e70cf5135626a84c7079d242e043805d0d7a1d4435a49098c8e155c31482b48d8b1c54359c0870d661b12483c4bb0a3124160cd82a892070bf4480c1a7055123fe0c581e691fb058c0bb809891f7068415448f9848a09040c4822c91ef002c04386a50ea61afa47ac00b0d531aa435348f385220aa2478c00b077a1a9c3a7871a8dd71af43a886ea91df05b40ae809891db192406e845b087923ae0e685f10aad23a621d862b0565239e20384b90a3d239625584e90a31238e22c846f0f6d23862bf857311a9) (q (ReplayFast.packedGroup 6 0x256a1f5c3eb1251242e01d890a88ab115455248eb8c8e23aa51fc595147d018e24180629387177c4e14ab18ada26524c7c355131d25fe14b897e92630b1449841d3807e074a0e7c03f039d039601e80e483a300fc0e84421869e1082297c3510a5d0d961a583648bef0fdc2fb44fb87ea13ea27cc3f509f10d9e1a5836686c70d2c1b1405d8076017202dc03b00b5016601d8058871701041c5438980820e221c3c041070d10461f8841081d300f407440e7807a039a557c32f0d21098e1ff826286fb0d4c1be406d808601b220ac3f9082903f602280fc81f7011407d48ff84ca23fa0f2c04703c9180e1ff860283c7011c0f141e7808e079a286c3fd0a190dfe1a9837e8c030ffc300460587fe1812285c3fd0a15143e1fe850e87270d541c9438f86aa0e3a1c8c3550721287e1348a1e930f0ff44c3490f808a243a556c4010c292aae2f78aa98a4a155a553c2ff097e289a552c41701ba10ea4fcc38d13f11b0e36180869327002c4c986ca954703443ed4a9f8cfa184413b8a9e9543106c3164a9f8cf618440a2827d135326a418a4a9d81ba0ad254dc5950ab92a660ed82708d4b1a940054a97819a1eaa54ac4b314a92a4e18282b113722a460dd8a72951f17bc33e4a8d838e07da545c3510c592a2606b8448950f139c3484a858966199a541c65105ea19a253ec28f05612996288869a94c3194452b4937815224da52bc4b30cd5290e314853a946703dc15e46a1801606ac35087510db1288e08c82ea9343035c0dd82b49337088c17446a98222002c35486d4826728cc0998a569297139c22144d58c9a16f433341338266252c26a40f981f20af24a5ca6114c91c5e16382bc8b67011402382c289c30b244a544d58266131e06887ca826713840b78132866f03cc22242cd808a011c15c42619082288a099c4e110b2214c26a833710b21384099826110a6135416684a5098e01cc53e876f10a6089419782ef10ce046451885b90b8e090c4d08860898f1dbc42c82cd094a02641968a7c8267138442c885309aa04cc19bc717094a250a099c4e1059a2164429876f098e129409985b90b6628c4433832f066e20dc039829105ea266c11d4a318c96199a099c85910a612940998a7c8ed71e840d087ba89c3138416684a51462290c4a1876a9487011c0228319058528c6270865d08460b342528a311486295253fc0cd0f7128c632e8423063228c2270c4a509c229f64a1883689c3197421182cd0ede29fc43386370c96217c42b88510eda138425286670b9a16f453e864b060a0cac19686a70cfa026427984eb0be6026c4894a818c0e253a53fc32f14fb04c41754a7785fe0bd43e44a6782420baa1f4c31f0d1d0b361f482cd14ce29da53dc0cd0f5d29e606b844c94ef23741f4c65d0846290c1f44a75863e0ba227bc4f709ea244a539c567115904ce26a8225026609021f4c3e9059929c62c28a6f86b6282c21642cd94660b3452bca5714b529b61c1844894d317a43484a57946619742118a43100929260ad8098859b0b34252894314d2291a166c2cd14d2295c5244a6b88921e22524c65d0846138c5248a3182d628c2534ca610599294e33e85e90acd292632e842309c2294c18e42cd859a215442f84a508ce2772166c2cd14922984533c16f14cb034424f4a63819a1eca102c20507512986211865d1485297e06887c494bb17a42b04a51838e17bc2ad444b871a112a524ca33059a29445248a5b819a1e8a52cc0cd0f4929265298a571492197421184e1094a294c52a831d14af03343ab4a559286291a529c65d084605ac2714a518cba108c52182cc949f09dc13e8a4d862e26a64d480868d871d243614a4b881e09f430a4a498cba108c25289431462291e06687a69463138c270813102b6026410f82ec93b318dc4ec4a1588ca11a43dc4a098342205a503c28f137113861df83c709c1259e31d863d1055127e066879e87030d4c1c043e3851e23ea166c81f07c61fac166858d093d148620b84530859127e25280d1019a1f2c3d48521093e254a290c0cd0f5203443e581690a411c5e41b8661844a0ba2290c85710a20e54252885f08ca148438b86670c4610b41e9851e8a43119443080cd0f520304069828f0c7a21443b68395094a1484330842d082e217423e89670376071c4dd886292cf0ad40fb80d70096042a330c3db06ca1c1c38287530ea21adc350800b037e07cc0fb827d00b5148606080d3054e064c518800b07b61ac41b287030e190f8e252852107c6165c2cc886310c2171c50343e3903e14841f180cd07d21ea2099c13305dd0fa606881690f950f8e2528943106e0fa451988050cba217c232849f10c20f8c46e449f88ca18f414786610cda28c429b82a887c7108c25281b50a9a0f8c270849f093a259a330c2a71416282421686610a6618b2505c627084e14f24b3c76f10a606d42a6835706e610b420b82ef10ba088c23e801f01da111a1f4c28f0c7a28cc402885910ae21444298395094a19742dc83e912ce21842cc81b50bba0f3c24e866d0cce0bfc311864b0f96219c263885f0d3e119438b842d019a0f4c50587a90c1e09cc03585e904161a3c0dd8a14940f19b4153899492cf16e42528a068a43148446ec0cd0f51148652388dd00d615a451988050ede216442984a508461974290885d082e10b406883570f96) (ReplayFast.packedGroup 6 0x2ece31385549763195433d4acb881e2b2a5d7c0dd08b627ac315843a975b0e0c21f4ae9894e12c45744bab8812163c30a4ba98b9618425d3c62317092e965918302974709e45694ba1903a19444194b9f856a0ac43558141173b1b3c0734b9b8d4a2e663888386972f09940c58228972b0e1c5c9c71313ad1b162ab8555038a1b141c34b918c4a19f24cec2c7147a0aec15e81e113392dde2e18b76971f107420f88f0971b067413c89b097170a6414d86a497130d8c38386b6970f13bc28b45fd8bfa1a2a5c2c64109de19ea57bc64108722bdc33d4b8384da078a5c0c5390c4e10b25bfc5cf0cd12df607b894496f716a43164b7986120c1c3574b778a4e2bd2550c1430a3121c614e8870853f0a7c5504b7584b2093c0f94b738a4e14e24e4c29713912dc614b80db16752dbe313855896db275c29488f496d71d643e6891296d309f45984217842e16ba074c0e9020504f6185867c82230b8416e813d02212d9e139861096cb036c0814b638bda19f238ec38d0885130e38e84c296c30c1415e4b5f897a2d762e6866696b70fc41fa851696b304040fb4b57869e0d2c2164b55828204ec1714b53936a1d925a8c3f107ee183a597c529165d2d3e1928968969b1fd45a5c0cd0f412d262f58554832306440df81f2956f0ac455b82b2968f01dc01b4b4583f605f40fc4b4383a607e25a0c7bf167f033445f4b3d87b6185a59dc30905652c2e5808b0b0b921c623a2c7450bed2ce619282ba966f0c9415e4b3591620074009801b0f09202644e8808966718ec4c24b3186260c4435f4b2f832a14ea3b5c62f0ed52b7630b8add081e1afa012c1f3004a07e2596c05703ed2cae545829710412ca62538518964f14b42ac44ed89da146248dc91b0d2a1a64469491b9236219a592c3f107ee1852591c00b0ded0d9639086a30d621c1414e887106c92c861f883f50a392c7e459869510ad2c7620384b10a2d2c6e35286dc963318bc4304b178c5e236258ac419094e13ac24d4afd8cae050c57e4b1387ee0fd433d4a8b869e2a2a587c29d161d2c4632b84f315f92c3e0ca8529141618b256ec6170c22101c56e4b0d8cae0c342f9867c96172c042a0835f0e312c262f4855e960f17244eb4b0589ce2c0e2f7863f0cf52c062dd85270a752bfe2f685bb0c212bf6187867e95f707cc0dd855e9013004c4044af98376035c1614acf90b22b3a55fc013157d28260cd8a0895ef0e0c2f4855c95eb067429d4af3904e0074009801b0ec52bc632b895c95df195c5474aed8aba158c136860495d70d5c29e4ae98182034c4784ae784f2172c5164ae586b614f2571c6b115c3129c258872095bf102c2018ad495bb17b438c495d8c822572547c63f151d2b6e3578ad98e260e2256bc647038e15c429285589583004c5604ad589d613cc4894ad380ae163c0fd4ad1809a07da369c0130da52b3e00e801b00261d4a566c5cb13a12b2e20389129593139c1c18444958f16b4562c00b0dd20862369c01b003a1cf205ac0b502221b4c0734ac38616190c14b897f156e0ac2560c01d003620ea4dfc057137d2afe00e801b0e912af602b846d137d202600e8808956f070c55b445593d6115418284e70d191aa624c86a895771b540884ab981ba217255bc1bf13e12ad61f986c507152ace2e58616954b190c15849f7919a161c3fc49dd80e608ea394c5f90b6d0d261a4872911ed263e330801a9253229423787b2911b223445248ff8ee611843a8488d88b22282444c46f08d61eba442c11b13592206149829511e921f641182ea85cf0cbc174428b85060a2c17348798a4e18b243ac4eb09de1c8435686bd0d6221c6294862c85cf0c74173809890df19b433484af098219344eb486b8f8606843ee4853851e0aca411c11f0795202600d875a8db31c2447a86d913ae174c0d547cf90b2089400988590446089400d87528f5b11ac4ee478d811e24a222ac64908a9007e3c6801e8f0b1e643e747738eae1eb23b1c7670ee51d4e3b787528eb71e1443a47518f121d423a7c7950e9d1d263ad87488e831e443a0473f8f3a1cfa39ec7630e791cb63bd872c8f030fec4c743cf8f020f3a394c77f0e511c0e01c870286ab01241aa43498eea0d223bbc04711fd0e4e1fd8392871f0fec1c7439187f60e42395c7810e550e2e1f9838a87130fcc1c4438787e60e1a1c5c34d07150e261a68388870f0d341c343cf8eee0f3a00ec01d079d004e00983ce8037006c1e7401f90fa007a3e7c889003d1eb63d6801e8ee7208c00f475390a6007a3a8c879003d1d3e442801e8e931f3c00f47419102007a39fc88d003d1cf6404801e8e5b21ac00f472b90e2007a394c86f003d1c0e3b9801e87970f2c00f435586aa007a1a4c349003d0f061e0801e86a70d4c00f46b18e061ac2380c7030e011be638186f88ddf1c0c37746e38e061b8a36bc7030dad1b4638186d08d771c0c35d43bd8e7a0ef2005c73d00151c2e39e870a8d571d2435544218e9e108236fc74f0dbd1b6e3a786da8d9b1d3c36646c98e9e1b22389c74f0e251c663a987188d4b1d4c352471f8ea61d02383c7530e0d021e3a880868e1f1d44387452f8e7e14ba210c72908411b0639684208d7b1cac21043bd8e3e0ef2043c6bd010d1abe360808680171abc00546ab8d56002a358c6b1001527c601e89f092b70d444fb4929812a))) (q (q (ReplayFast.packedGroup 6 0x14ec46c49dd802e258c11182390b6e24dc4ee89e90fd6218c432899510c116de0d882430bba336211cc223002e258c03c8073003a0c744b582ef02a225e419c8c4b04de08e42db49dd8446005c0d689dd05de312c0a8809899b7178c2ef801c99b3178400e4cd78b8e15024fdc05513f52a961858aa499ab033c44049638236258a669c27d04ee2b52668c65509d619ec3038516999f163402b8ad303ee2ac42a08b2f04ee0d74666c6a50dba074a665c2f70cd10c6e18d82ec999323d45f74cc785220bf417082a9046219a2662c3050d4d330e03b8244998319fc12d867a844f0c6c11382e8997f015c4124cbd843e08ea65dc11b05d532e62778b850a3214742f684a9159532de2e98cb5896e19b2659c19f032623d2658c4ef0872301c1c4805b0d761c52657c9811371283e0d68a0e961306ec5844875951621d2656c0510205320e0298c82972b0d345ca400f802a003a655c04700921582654c3fb07fe158264ec4b3144d21d61fa887486cb0d2c1b24a9f96262a7a60ccb2118312b9e2c78ae697f300ec5fc4c8388da27ea601c34b19052b7e1fa8ade97b30fdc5ec4acb87e22b2a474c64911d123de01f88f6975f19245d747038c8e300a27bc3f509ed0d26381834895ab0fd456a4bb38c8a2eca5cac3f5172931be1628c6e98af005462b4c4d858a32724cac577132930861a58c20971f0d3c5c74b6b8fa62daa49acc7b12692f5623e899897071654626402f858a00ba501c2f914052cce13b8bd493ab164c5c1456f8ade275258ac65516292ad62298b328f1b010455a408b81161e32369c80f0da52b064208ac08f0301243c0439380920e4a1c8c04907212d2620c841b0d622d22653c18b03c92d2638a8721070e2d225fcc051009a2fe2652c5250ade2b92651c22505dd15d62048575073521f61ae81a90a7908a6292856f0a75003e08f8019001e0f3443e822905dd32862ba838517672ecc21e4c9f83ba326a62ac28d18a9249e0ee8597124d2e5627784eb17293276646816b1479326e2ca856280db0c14578402f92620764142806d005e08221c7c049071d01b6046806d1261326651e80f90131325e18c82ba992b076419582ba992713bc5e34c9189be19ca647c28d00be0842646c347050a29224d2c5750bde2692645c0f708993226205851c93cf15bc29289e6990f31145f74c8588160e82641c35906ba23c2640c64b0cf531fe06b8a2e8b5f0cbc34542158bd608542d740318062081a63ec5cb034e2ac263dc045008e0afa63cc1d9066a0aea63bc209005e083a63acb6f087931ce17a82f1103131c62e7898a81fb02e407e4c6f86320aec0ec8a4898db17bc5c24c6b836e0842634c64b151d319e22884b309de192c33385170c0e2e12632c30b15dd08a6133822898c70c641a34c618b8e2ac262fc64316621afc279867e955718fc5554c57947a315c04c4c5d87fe0ff43444c5b974e10ea62cc5250ad6155a62bc0f505793156034821081fb053c07e43a58abe0e942b342a190ba0a8443240a78412029c1064c5381a203143da4c5185fe2192627c64b140131360db81af06aa158a55fc7d5157d26961c2864109de1554310867a829305244d245658b2e0e342b24c4b84ce09ac0c64c4987f60ff42264c47851e0aa2622c64d0b8219a22eac5d5034e290c4d54c438baa0bf4373c1a70afe2f92124c57f051e0f8c18180c101a61bcc37a88f50dce2c040df8529030e07cc124821a98830a3c61fc2fb120112ae25584eb0a3130f64eb86bd0ca618b261dc1dd057d30e607582be986f102428b4b6d8a4e2db261ac5ef0aad0b0607782c0923f03ac48f4c3381e611dc2244c318d2a1a32617c4bb05fe171c3364c1f8c96269a5f8c769107220fc60f884d05fe2f7c0cc81a9017e23d443785d30b82275c257c4af17e12f7e17f82a9017e033c312829312f623d433484af09822f7a616c9ab0c4a19a2615c5b9094a19ca614c0c50f4d309e095851e984b12ac2758516984717a449e4c218e121c141b14aeb95d610ba60fc63101a2210a60ec5ff064e1a2a4a3c2c9128d306e0358483059203cc0854c19849a147c28c80a1028a1aba60bc6df0d5d305605f88f4982718a447d4c11855218a429e4c0f833223d2606c1a10a8129260b58a48970726ec5c189f4981700cc31983e706f92f8e04e809f0c2d098e192834717c6098a604c02706cd301e04f851c980b2dbc21c4c039372071c3148556980305f41544bff8c9a17143344bfd851e27aa5fdc385087d2fde06e810291ef070c0df88f681f7055407d4a6d856a156406b8a6c88bf191c06e845f070a2fda5fccb8b0d7d2fde15a862b08792fd65c582b497e712a45f8c64f0cd52fbe335866907ba2fb625489d697d7035c15f4be98c4214e25f3c6bf017a1a925f2ca43055126562e381a113292f8e0a582bc979305ac0ad8a3d17912f865e6853897bf17044eb4bdd8b0606840f94bd58aee2f525edc5bd0c9a19a25ecc5f30bda244a5ebc4090aea25d25eac5f10c292f4e05780e497a315d41c2839e979f15ac31f85ef13c12aae2b58aaa979b18843334bcb83be0b0a5e4c9e5068d2f1e204851c978b2a3c310855497870e142ad4bb98ca62ee25e0c1a110912efe20b8438960f16ec5834bbd86ba22025ddc5ef151e1a043298ad4977319544894bb786b20e6a5dac0d70889) (ReplayFast.packedGroup 6 0xffc54d4c15886233e442c43f9982a22442f7864b07f20ff45c288a508fe148c25286670b8e332631988a8982b17bc2b986370c9621643f9845d070a32842ad8a8f01ae06ec1568305104e0b1415c47f3824a1fca549c38508710efe2e6866c824b049442c424980ee04da092c249024a210432883be824b33cc413828f0c7a0fec1ff8a93024a0baa1dfc2f505220924436877d07de0f1c1e483bf0cd217342de82a91286064c0cf8c15157e339c0b787b3114a02f46644c15849221b43be83ef095e3052679c12504920f1c1e483bf10b233cc17a89ad158133ce42c824919e60f1c1e483bf0cd219ac2e388a90c66227452b84bf114a05bc55f4d01999e214a671c44d1141333e18282ea8a8b1734260866c824b1514092472b87920f1c1df8ac107fa0ffc18f8690824b02541e38121015a0efc1e48abf024a2b04124886d0efa0fbc1fe83ff05fe2f6c257872b116a2abc413828f055232cc43785cd13ad1cae124898b144e171c25f872b1151151642c81670a8924a62e38a84824b04341e3809505aa049405682490ca221b43be829105ea331c17082df17b60aa4014817f04a62b122a2c7b3021a0f1c04a85451082049405682490ca20bd4148892905c2094c16f4b698ca22bb617a89a692530924328886d0efa0a4417a8cc705c20aa45ed80c902fe2b122a2c2490b1a1ecc436877d07de0f1c1e483bf15da338c2a2880f031e340445a86371462262c17f8abf023224a445480bd19ae290c59783d9019203343528c21199e2b4c5b48d0c95db09242e388a90f660334395c6331139179647b82b48a8b09243d9858d1a0222d4325863705aa19743be83fb078e0f241df83ff19c6203c4c5885905fe2afc08c8d1705560c6454f899b0bde1cac45680770ace2bb40dd82a703e607dc139804b048a00dc2a285e49a2f0efc1e383c9049216343d98d01116a262c17f8abf023228c4671880f0c6e1df41f78827121e0a3c686830513361cac0108c491142118406e82b5037e345c30886170bda19e41ea8b8f0875345e0f781029a030ff41ff8aaf104e18f41478d0d060a1a42671c24907fa0ffc0cd82fd131622d455789f3104d2a461fe83ff060a0c2c67188b4866f04ac28c4249916218bc68088b11a2e18c444e8127066e209c1ff886d0efa0fec45481a1049209e463e8a9117b934660dd85668323064430b81fb0e12102420786b500b5345e1e483c7077e2afc45886311a35340619b8827051e18f442c8d17116a0c2c32b8d0d1a0219fc3d988a109de05d44524d1790b2337c458433790b20f1c1e483bf1a321ecc19b8167157d0cde68c87b31162216466f88b51a2e210468e88a5066e18dc436877d07f60fbc14882f301a202fc06782a9113a064c61986a511422c3458886bf09de347e207851c9a3b05d442c4d1b81a2227268cc8b1019a18c444e4d1790b222c418c82eb0c62227453183c7012a1c5c0758d1582ce048260bcc1703a5344e1fe83ff0d2134463118b029a1f14a40c341e38316078a686cd0113d62282685c0d7087d34261fd83fd089e110c4464929837206c439546b980b61ae43574337866e24a2683c1c7055d330e0d98cc29a0b0bfc6274d0387f60ff423b84429a030fec1fe8a79056533fe12581f6866f0fec1fe844f066d317631b8c5d116933f61ad854099f713bc4ae843b08720ab41cb81f699df0ff41ff8cee99f311844468cf782ea1eca19bc337111933d60d081f6982b30544eb4cf3878e0f241fe83bf07fe19443258ac1155e22d2678c3c707920efc17a8ac110b20b146314cef864a1a3a676c0af056933ae18289b287d30ff41ff83e899d30a6c06c82b499cf0f1c1e483bf02ea059c45284bb157d2a9614b8aa499cb0c7c671c6950d1d338631788a899bf1a5462e4c8d8376325a4b1c16b063a323231ac4090c1d0ade45d80cd0f750abe15b861f055d16de2cf85628473258c111823913ba197428985b70c69336e20b80dd0879312e314861b0561286e510867e93d32d5c06086a49327034c060899317a51c8e3528723082127764ee801712c6088c11c886505d2336c49b824093bb144c00b8963044608e42db82d502f6049c1458a1b0482336c12085b9045e22fc3cb888711ae1ff42c38cd9181a304c1b0830301822c8a289c01712c6088c11c85b7045e0b540bd81270c6227745078c4b13360c1466f82410b72144c3cb88af110e235c2c389e911be18dc66c8c0d0c42304c33e802b0be621941818319063a1bcc37a8833013623d436180df10a527a653a88648a27005c4b18223047216dc4ee8a0f1896337c4cd82410b721634182854f0846049c670864b0c6e28c43538b130cfa17cc2f689e9092209042dc876d10a2218460683d90e32275c261802b0e2228744d98ad50a260d8c1c589fa99c3277450782391896005c11189630b6e266c66f82410b721634182842302f6049c4f4886705ce25ac04d88610eda215c428881f0c7a0a3c4298c0d015e00ac55b89a299bf266c00b893699bb18c443242398472266a507c1d7141d312e00b822319ba18c43fe875d12c6088c2db87fb0fe2108c0bd8241047616e40c7857f19be1fac625854116020f64015816f02ce1fe43d084a9017a300c6104cdf94ea1faa66ec28b0fd527764ee899a99b3090411d85b9031e14ea4eec63113b9312e33386210c96)) (q (ReplayFast.packedGroup 6 0x26b408b896f0b6605ac04c47d58d361ff431880cd0fe91a6e26e869b15d62e8c19283270c7a1d9c3ea4ba389ba1a6c575869712d218ec062816f0fb12bae5d1869b0c6e23646248aeb09a603143f14c498c6e2a42575c6370c76232c23985870342186c5754ba389ba1a6c5d180cd0c7a312419286331051312631d869712d22f2631988b6974718dc3198a9096fb18c44b4832509b12afe3188a91819a230253cc2f30fc11a6e066869a9413066c5d149f785ea0aa234dca0913ee22e434d80c50fad26fe31788ba8d37137431c88bd0c7a20a42c6861b137e22ec0d0869b0a7622fc2dc86950ce6324449e84cd0bf220224dfc4dd0c7222f431e882908de163431d88b70c3214c431788bf14f2224c02b8409137e0e84064838b0e221c1c1b383db096e199a53cc9bb008e07844504a49818a1f7a4fbc633149229e446689f70d3529e63198a490c7229e446a85870d3529e6524846f0c66282431d86390b1a1a6c3c7887f14f2167c44b8057137e0e0c1c580c9017a158c38881bb0d4a064c0fb4a798c7a1634237869b105e18ec4628475071a25ac5be844309ce140c53c8a3d085d29e61b4837106a6077c00e8a738bf2159a1bbc3770025298e00d801d06a52926319863111a2235c2c381a10c762324237863911b6186c29e8a491132167c02b89bf03ee0e0c0dd856294930d5c23a838d088610bc2738a3d894a146251dc5f91279282631b88c10c6e18c446f858d0d36279631988d88d37186c34d437789b60dda38ec71d10c5137626e89e3819a216a26ec7eb0c62186c319886510c206842c384dc93bb035c081499d86e210ba4c7c63910c5261e31d885c92f318dc433496b808a0124224426384c624f24b1c141020524de1ab893692a306ec4a4c305057124de252842e926b28ec50487e481f703ec221492d8a3e124427d4095812a258a11cc095047123f604a892c91df02544ee4513812a144a0a4c095029122d604a8c6e9163025462b48ad812a3262454c0951899229604a8bc891430254524489d812a2672009c0950025006e04a801a912302544c7488d812a2792145c0950515007604a801c90db025451e4859812a24da420c09512d5209e04a895089c3025427047f3812a24d228ac0950a291f5604a88fc8f6702544a4477d812a25e218ec0950639026604a80988e57025447746f990360bf446f469b834213762e3853a89b3033441444c9930e111a255c86505fa20121ffc5e107fd0dde1bb842e87ff06e41bc854c87fb31443e543fb817a1ac21fcc5830a750f5628c83d50a390fa645f87e109b6132c59a412d89ba132426c8abe812b02541f488b118ba18dc45a869510b1025604a885880df01bc09643c9870a15d2084c09f0c2902561f488b1012a337c45a4097881e147a04ac109060a1fcc1fd8097012a0ffc33a83c910820cec57788ad03ba159a1e4c109079222841828319104e1a6c42943c9879205bc3ea80c519ed0f26084830507f60ffc4528af1132e21044568319104e346453e43c78df20c0a092c0d7057104261fc8827024a0424420872b116a0f241e387f3189222841fe8ca90b2e224422e8175192622921fec8ad0bde21b43be817502ce229468487d5132e13bc5c284ab06260c4428e865315950f1e1e3809505d602e468a43c9821221041fc83c907df243c17543c9824a0fec1ff8a7307f2042439588b507921ecc2f78c49114211841f788a509de316a1f7c16f018a1f521e4c7b3104e0fec1fe80dd19c50d16358871482130fe441383e911620fec1fe8297152204243d989eb056629e4450410987d222c41fc88271522049442980d7068a1fcc03588910b16012c06b83fb07fa05d408488a51a1211142048bc713c622821a2c7f305960fa44588a91052e0ff41ff810b02ea059c45287d505e60aa4068818f113a081c23b834511421a3c57888b4824b0fe441381bb024a32e4420412587f2298c17481670faa209c0dd8a7d024a340c68d412591420fa445883ff07fa339445a882706220c4c092886d0efa0fbc1e48777172e339c11781751152059c452888d0afe1f5427784ab0a3a103c56586eb15fd298e0dd88270f6632e44208a63114203744fe4a6394c60baa65cc3e911620a5c54882b094c70fec1fe890f08990fe61f488b11a2622d43f982c507f222b42f78a63037631646704a638fe6203e16282ba87f3277c3f943e994c621641fc83e902ce1eca1fcc3f9116a1cac42c43e987d2229442c87f310da1df41f7809707920b5432882f517b619ac4d38669096e12a445485b90b9e1c844078287036a08f4116817b182b02f406486b094c70fa445283f9116a21643ea8a030e550fa61fc88b510b21a5c67b83f9116a21641f4884119de209c14b83fd07fe1a3c1828c5d1a191a6e06b8c4887f3216432e867507f21a6c0ba8c1514c6227260ac6330cea19741fc869b10b222a42e3898b05fe05bc3ea43f987f203443ea8cb9182a1eca65cc16710b1305606683f895032a0454243f9913a33242bf864b10b21fcc1fc8827134e17546788287101d0fe62e383f9114218dc32588590cd20bfc17a87d51082059c15583fb07fa113406b890f1a010fe631b864b10b21fcc436877d182a0fe44568ce71152269c17e82ff101e1f54143816719e21ecc41380dd10a60c4c188816f19722292673c7f307f6) (ReplayFast.packedGroup 6 0x19e021806683170b0c0c582e883cb0b0c174826503c928de2778ab4857f217427781dd14ba188c5f5843a81cb217c43380e5146e217427782c903ba0afc15d80d7060a2b242418ab510b528de1648a369593217442f84870c6226cc4324a5d83ba257418282ba9457259c432498f8c62216a4c3c62b083e0aa40cf819313451d8e3b1865312b925a62c8883092cf18c4499c0d110b5230e0d08b1881cb217c433844f01ca216c23b848310ba324c42a40e590be219c227885110ae153c15580ff11860e5423e885d09de187c55a83890e221c543b186d10e02194c5c2895d198216a40a08315053e0392465c4b30f39230e3f5885f10aa230c43284b30f59230e227885f10aa1644428876d10ae20c62fd8b18901f1a9c3cec62f10c916ce65985b28ec714641ea84a70e31187e2778bbe8c330fcc56d45b399aa0aa228ac5b30a261454022800d008e1e643a88ceb058517ee1ad81a10a7a29bc293852915d116ce075897089bb07844bb809883c3078419582c289b303dc26480ba84c7098c46386390c7a20c426c87bd01e617ec461898f04c718f426e879d04c61f9c407882f0c3e16cc41986190b8e19a43b18c90901f18f43ce84dd09b21e9413187e70c3e1d9c2ca8a2b169d187e31e881f09bb203c2d9879d09b2186446581dd0c3e0c9416282b9059a03cc56487bf0f7613744d348cb901e098c3ce84d90f4203cc3f588c3864a1c5a407c2630f3a18ec26c87b70fee0b240ee8b39130d16ce31e85b30f3a13643d28767103e1a5460e8b4e8e5330ec34645b38f3a16cc3ea861f8b66261c079872b04c61faa2d9c79d04c613643d0880f0f51098e2d9861f04c618f426c81750f4916ce30f879d09b218ec13181750d2e0c944b487b684c7098c31e85b30e5220b441988c31196326441448cb8c32295a461c61f0c7a0bfc0b387c68e5316cc30f879d064a0b1c166872901e624ca394c63b04c6232446187290c32232c52b88b6919718ec13188c90c321ca44d3863311891ca63ce861f064a16cc131863b0e5203cc38b472991920bfc0b387d88b6713643ce861f0c7a1e9413187bf09ba1ee430c89a70f7618cc52b87b489bb0c9417a82ff05fa1e9c3cf8aeb0f45098e131879d0c3e1a5460e81e90c7a186c2d987d50c5e20bc2c381a10c6220a406887c709ba14ec41285b9071a19cc576872903c629ca3eac325058e0b3463745b38f3a187c34a8c1d0c7a13643d283250c6216cc62988a10f3d0076009801d14b9098e3ce861f0d2a18ec26c89670f6e0c9416382cd04c5187e26c861f130e1f5423d87a88fab261c30f879d0c7a13643d4881f10be11dc42d87d510ca12cc0688cb909ca1f2c41b8cc910091f564c3861f09b21ea423e885508ee216c3178ae510c1187e3ce863d0c76232c30f885d103e13fc522461f91961e7431e861f19c221840d087d50552337c40f47d599c221840d0861f0552338443085870c62216c671885506b61f52671c85f08ca33844308587119618ec42e863d103e03cc22584e70faa10ac28c4ce18c32276442f8ce10c5e295c4324ce18f3a232c31e881f0c5e337e62b83fd0956332619785b30a29305e01f8c1693b318cc42d48cb89b21ea23cec63b0c6e13644ec87c10f3a232c079886712670b1c5a781e1126532e630c82f514ad32a616481dd057130ee284809896fb05c40af81070132078415c4b4f82e2057c04c4ae583421372548c0f31299297600d87729493059404c47d58c360a9c29e406780ce0262395c2c918751a4e030810a89bb186c26e45af83760e0c52e44dd8b122b9226cc5af0d2618e431e87d50d2e13644638b4f1061136634985af0faa1a5c31e84dd152213fc52484d90c7a137434987d50b5e1a5c54884ff14922df4419872b1933186431989a7105d2df626e85af0d2618f43ea8a910d2e2df2395c69709fe29243b38969183a0c7c40e872b05e61f1a648c2ff0f8d316e31888c095930b140ee89db124e16545c1802f014e22b2524c3250d191a4e4f18a250d2618643198a4910c91e062b387810abd29264d38860944b18c44f14693931e316c2d786370d26219c4c38c57065e16cc1fe84ff0d2217fc39546938b5e18dc4338693130e13fc4b4832f1492289419a872a8b5f16bc31c8ac9019a22f2637c69504c52b262d7863d09ba1f54564880f09b1317645f82f5108518d62c5863498b718f440f4c5790ca0bd441b4ba3802a003400b875295db133426f8af2959316bc4f14a49906e0bcc3e5484b81ae2b222d7c4dd0c3216bc5d186390c7a20c431988d50c62236c5248c4d15da212a626c2c5116b22d40238c96918f18e431d88c6974718f42d787d509ba18645d180c5189a1f1c319882f134e1d8e3b382f505fa1d8c40e8801050e06cc03b823b043e22823b1c2f505fa2074400831f141e288c3b14c4d901e13725d1c63d174631263188832974713743ea880f0b5d2a464b3880f83ba0c9440745af8faa137431c863b0c7a3374431885d103e249c42a863310c2217c2c2863d103e197430c869f134e171c20482f50c1e20dc2f485ae825b108c09683e892f3076404c47d58c6e2a4431b89d912f213742fd81dd058a325c42786190c62237c17a869b8c66269c46c44dd8c6e1a6c26e87d5018a1f0c06687f50c661fec3ff863d0fce0c9430c89a718860bd43f287e915d7)))) (q (q (ReplayFast.packedGroup 6 0x216c23288cb0a3213bc42e862f130d0abe42d80ad08ca207c3b6880f10c2161c4b484e709de21742638863055e254442a49698b0e216c232876d10a2215c33f89810c42194c15882b306f606fc4b480e10d622b8428c496990b61194353886513020acc06b8caf10c621744a28968901f1f2c42d880f09de2174529898790ca192c54285b9193a2bb409989870955294e056881f09de2174273885b08ca281c43182af12d113665c882b0898f14942b881c71a0e035c22283830ab10fae1f5803507590dee0d1837a8973009402d42af871a112c06b82af056606ec3128a52866f217c26384770906136422780ad10ae21443b6881f0fd61f2c42e885509de322425c831306221abc22784ef0eda214419b85b2897313bc64488e912ba26043408c3701c60ac412c84b91771131e26c84c710b5291601e803f055d136642f84d9090611dc22780ad103e1fac42e8a4515c721542c88865136613bc325851906263204571886107c6068433285410a76189c67d4ae3895212dc42a85910eda214442b84230a6210245ec85ed00aa1a8c1d08705149300ac1b34a458c6213624e9c03306fd136626c885e933314a42938ae289b31fac26c80ad103e0c2c41b844f10b603fc4cc839508fa21742778ab5055a14644e984b30f3b1e7443049d3882e161c0d08cf501a610ac4958cb09333113c42d876d10a2215c24388550b2217ec430896910ca192c0998c9d150a12ac2dc898784721dbc4b88753037201dc1218245026e087c0a4497181da25c226cc44f015a215c428881f10b6281c4c3839508fa217430f838909b21c424c3c44f14fa070c42d876d10a221544b488650c9612cc54286a70cfa168456f851e92d3214442b876d12d2216a1a2c345071125460d0835b14de14f406080d30962129c310835116262db219cc14d06711d8e1af85210d930f742a044d989de1d8a1fec35b0a8229bc29e83dd094e188429385291896275c33e82590dbe07421bdc3610a7902b6056886686ab155c3108b02857f26141bd40ad815a217a072c3fd0f9502b605682c901ca13641aa885d08b20afa26cc0ad01ca218c26c885d059213bc22c81df10aa1b2406b89479a2210ea364c06b0d91077e2bc838503bd1b26164810a89b3039426c45a983ba16545c1894686ab077416480f313a6276c49f869306a913661648af08993010c085437b887e0e14449432d8c4a0aa20efcd0b12a1063636480d4815b217c19688630fd61db442880e501fe132421184d9106e195c148863110ca315c6828943055200a4252818f0326068421789a310c20dec05680b10ea60b840ef82130319136626c89868a2b341443244dd828210ea26cc86301ca18c4432864b09b214544328805095631c226cc2d50ede1db442b82ab01e611244cc81e10706111c42a84e708d6164433f8cc113f626a409c8a4889931fac196885b09ba131c42d8465106e27044028b110522195c431876d10a2215c264885d09de105c21c8b850a32330431683830bd212c425385a90ace157448981bb0ad209f460381f88993216c23280e501e6111c27380e509b203cc41b86570a3219fc252830517961d4c03b84c9026d137623280e509ba2194259851909ce13bc522885c89bb131c3b7832d10c62ce442e84ef156a035c0b284dc967311943f5876d10a2215c5ea896992d22152196c32d10bd16ce05f85b295e303cc08580a50fe5261e3e5863110ca0ff61fe8c4e865b1fac4c3885b065a20dc148863118ae0aa40d08ae98c662182196cae910ca0cb46288c4e865b2194325854f01ca1f2c1968c6d10b90cb6079832c95d3261c4c749cd87b63082196c449031601241964987930e035c0798a3710b9261e4e688370cae2bb423287eb0a9e0394574898710b92bb64328c571939261e2bd8b0309ce11141c18986939b153c0c584c70ede0cb6196832b1491265e2758b28930f17bc2aa855b0c4206ec547830505850396072886692c3107c057843c92ab076410340e581ca217a0f2c6a50dba073a072c0e503ca139c277885d01e611f41c8844c83cb0394431844f03ca035c079885d12aa216c2418bfb10a9255655a885c83cb039443181e50592113c4b087cb12aa2174068885b090621542bc838512a310e431186270cfe25442ac495588ee255442d49618ede039443181e50592113c4c3885b08ee120c4b0885d10aa20dc2bc838515e20c1415c81bb1809261e072886303ca0b244aa885d132e0c1415c81d90ede25e24aac1e505922d840f2867f0cae20dc26382c918f625544e6832d14912586164816512aa2584196809892c30b240b28961059925e60ac8a48859b0b344bc82b890630ba415d831584ca329a0f2c0e5089e03fc41888510eda219c3f5885f10c6219468281e5193a216c23b848310ba261c42a41e590ca192c431885110ae113c15582f515da217427789b3170a330428c85f5096e12cc254871910b61bec241831503ca2152576c44f01e611dc23e885b072212cc4f6851895270d341a7887709de10e24c3c4ef130e2a4a575c477126520c63f5844f01ca218c2bd883110ba263c574c85f10ce13bc28c87eb10c618bc43081a1085624aa418c85f0fd61db44288857089e11dc23e885b10622152572c4f1087d07960a08bfa8317062c0f24adb807a010421f4ac986560ae452ec26505d1) (q (ReplayFast.packedGroup 6 0x12f41df44ad8c9e12b24eecb430a79090e03b824287cf012c4ee403387ce00ca4d5c8f51102065c4d54bfb854e27425f5c015001a1dca5e5c1a1182614f25e2c2b1056607340e589f0975f13bc5d74bb5832e1ac42e24b93921e128a2e2c5d90b8a1c825c8c52b0aa9261e321898692db098c4b64b7d808200ec1cf4b6f892e130a50dc657143625fa5b6c03506a52d2626d84cb101d2d1e020803f0ab11d36371874c968b174c29c4aed83ba0b0a537c8390cae2caa29fc34b06a214fc43f44d98be6070c26c413b827e04ec4c082b28bf7105c2fd44c78c8e131a4f4c0d313d1118e2318a6e93f3194466342158b7e08522b8c6470ae118762cb89f88bf718745a445c38b862bb219bc263066d16262c485fa86ab18fc1aa40ad8c7e02b215fc645057d2d0e1a88b6c96130b1c5be4af98c8a328210ac659042925a600689788ae315c44b449f988fa27e230cc0410c31279e32289e695230b1c548485384c6214a53ec26314f9039628880e493a70f9c4e941e384ca078a571c58d0f412b6631787dc953716340fc4a9797160aca538c2810131299e57c81028e4f016c393841094432d145a14a15830607424f0c34b06a214e208ac05703f103d607a81150175273e42c8ca893670d341a88554895b12b43354999972e0f345334989833a273a0fac05b03e9261e5528b090cf900ce019837c91f309a447c498584ae155a393c6bb0e4d25c646e885a92db216c04088dc91df301c08148cb91021084316471d8096082a364ca1d06c519de2ef82250479175625884070a3d145626f84cd00390ff635286b700b90dde44082a886731954275867e855f2a5c43942a187b21b22072c46f142a1ed2040c8670102217a056c5ef17890206056881f01020abc1fe8865051e1dbc15080e509de116468287cb13661464182830b094a12a441b842f06720dbc1b888610baa266c51183528673219422c89b30626192c2778cc1170a10c442a838f0a2a19da072c2a110ca0a3c42e871d060a0c2c41b837710aa18cc43085d501ca01ac19c81b306e22d1a2eac805095624021bbc8651a0a1f2c31988610b0a17541bb88048e3b217451088648d83069c62342a188ee0a8233bc8630bd21db44288357153621842d7861f959614722d7c585131114562bc8385087e10e41568b6e87fb18c4040436d8d621b02040c08110b50ce64b882390ea5020604080d108ca2194259864b0f962a1428c84ef10ba261c124c5c710c1020642d84650a2a0a3c3b6885110ae0ce41578081060a0c2c41b836d09de105c06889850c3e038428c82490962129c465880510c2034c0d38b6d0c5a10ac329892b0a7a275c2c28ad886db145419c8081061620dc18282af07fa2014068824993361dbc3e58a230ea60db4252824902ca045c33b436d836601843e58077006e270c232851909ce16bc1b68acf0236133425145af8f5a21521fec0810eda214442b82af03d218bc43080d3034e0ff4060842b0962129c5b6853f8afe14f21fec1a710ba0c44232828f0a32139c33c85af07fa0ad442a80d70a7d16be060885d0eda214406981a707fa21542d786b10d4a1c5436e8387090e07422d7c1cb0e3914fe222844b0706218c243c56d13c10ff62328a70810311944288857055e07a453e808109de187c4ae868112da16bc2a9865304b221542b488630a32165457088610dc60ff40be81d08103214c06b8a7d01fe217424384650eda214442b80d301820202243c46502fa072c4cc8863128a215219cc85b0a7e113c28a865d055e02b4571848710ba01ac27780d10c3e1f2c4b6830b0a3220dc25288ef06721d4c0d98077049200dc4e1811b06da2b3a571c44f0eda214442b828f055e07a407f843108fa21544cc862f10c216141ad81990352030400586a501021b8442982b506222cc40e8840b0d060e842a9809d0c29020635886ab0d4a1b3c073808100fa2a8462f865315c126663b6885110ae034c060862f10c216141ad8a6f133214f22e1c3f707ea1a0229fc85b0a2a113c402885710a21db4571848710ba0e54277861f130a03845c88861034e034c28c84b1094e10ac5b6892b0a7e0e242e18b9292db13bc53e86810b5e154c4b64b9189de232c28c45af89de29f434085af0aa6218a571c44f0eda214442b847d10aa18bc43081a70b0a0d6c67e853d14de034c06085d7094e2db228ac0ad103d144e1408cbc855f0abc42f43379436214a157c337055e14543e542af8c620aba19bc0ad0fd6207c15783370c62144c42e84ef08b21464252842f06ae219427784590a322b8c1b788610b0e06841f186650a81144e3f5881f10ca2884182830b106e18cc43083e309560dde17482eb0a26089408d837694430a3c510451392e2144c3a9495185d225441774b618c5e205a510c2b314421a9a59cc3730a990d562f783548b5f11442d74b138b020d6c1cd4aed97b22ee433e4a53882e106c073495182a204822fdc4630bf516be53e861f0b5e1a0219cc11914460bbc10f8338901f0464651801a855f24cc157467785d2087c04c44c7838e15ec2ad890907062ed2157c85b015a1fac232881f0eda214442b8337055e131c4308587101e1464275867712a125a60e38aa892a30a3c0d080c101a6282c216862d06be2db2407c5870eda214442b84b1094e068406080d308562db429e44c78f96) (ReplayFast.packedGroup 6 0x24743188633085e1e643c88357051e2ff406280c9017a12dc254890316860ad418287490e7a044c1308cbb05d208941e783690ef616144ee8539020605f40f685c10db1044e3b3828f0eea1dfc01c82f513ee19440be8cea80df005c00a800d00de1d6c068811280df005c006801500de3014089cc310e9101be264876711fe0a3c4b58789002e003400a801f011e02243ba877f00720aa40c78c2d0e9205e405f88e505960d043af83e3120a16cc3c8873d0daa18bc3cc8907140612ec43784f1022616e40374c3182ce1d4a616c1670edd301617f8a6b8c621e6247fc049002e00340228015089e23fc00f845914d523fe2278049002e00340228015180a112447f4c05802e003400a81750ea5233e0668bea8ecf1dbc3b38047008a0b0c19e8c7a90c71dd401c83170dfa1e4e05e88f487bb0f740cf82a88b471e4c46785a302ea218a1eec65113ee19a40c983dc8e9b1d342fb4bf581a603045fa4a1f895e2f6c60247bd8d161a343de8a1f05d11ef600c891705d5168e4318793119e1ef406285a2908319444204c058a8a16cc4eb48db85fa31c246ac0f312722d3a45ec32518610e9e32b83a6915725bc5a742df8cae0b7a441c31905d11f7e207827d0c2d1e4e65788bd11b6218c60288d50b8e245463587df1156220c3c98c2d054e06a40cc8bdb0cda12dc0b388f1017a1ef2616cc0511c223542e3891518d61f7c455879319ae313c29d802b096e2d0c05e8c2c995f03343de8c6b0fbe059c4314ca38366144a635cc6b01a222f2635cc0511aa30bc46d4745922a2f6c4c5866d096e1c643a24107969e041c49c4c05980a18cc45e4c2d82ce1ef2602cc05019a1ef2602c86301a2059c3ef4bf5935630125bfc06b0596084255cc4b50a312abe0e88a7c945312cc51444cb8632132a46dc63111b527de14889f693b30b2c4c14729904e1ca24c6c58517c925f60308c6a83ab0754651497991420c6c10f812f048125b614882e09197098c46549579596147a48ac64f0952199a26cc31109b123ce32b891490830bdc5bf480f8712186438881c317e9168e0b787de8b031a6433944cb858a1cca1eec2910cd60f741318169084a168a1bcc5c70b0214e2121c0510a3e02840fd408181022184265885f048611944ec424391e62194265885f01022184574885b12da203c09984b3108208e43b7851f0802255c3a98077026e046c683824306f20fb2420c2390ede06e406687530f52288c0b288408b47168c31648f390ca04c440247cf89661392265c4cb019a02044ec886082630bf40cd8130899714444a987a882d30304557413588a62632098c5cf185902060d0886511e602043d48587188620140d080cd10b61dbc0b484a5026a04c426d84cb0f9e0bb4627885912f905a6621880504721dbc0b4875312af046465741698b0e0684066885b0b8e14ec2a0862106ae199c217844f0342161c01080cd10b602f43b6885710a20a842e38b2f0a762ac42a086a518422d0c1ab86dd00ae2b4c254842f03ee040c125885f08e62ae40e940818342219413188f3188620143b7816912f2255c040420d80d6165c1064d1985ea0334328829104c6250c622866907ba130c29a8d17892618b2407c83710ca315c53042438472203c3e782430ea530165ff8c05095a275a27ec263088613f428180809673166459c4d1584c60a4432b862c971f09dc13e86c281db03b42244b4589760c024c1c34702e20c722d6c41f083a2e3c6018b4481cf0ad4158814101cd0b7e672802913060b7c33e85ad02fe02c456243a799ca00a4185897f154a260c33e80af02fa2b1a102c205074d298e62582a886e30dc41b48a6294f329dc53c4d1383a6251e1b1870b0dc1190632089469a231b840e84d0d8be207142ad405580aa342e13e81f89a130c2c50d413d8cae04f2683c5e10bba2b3a681c19b03e53406328862c99fb014c0814cc38b72330a479c83718ae23ca2f2c29716e2179208ac57d02292fe60e38d070ae20ad412d8bf899f709f413b89128603173c180866c99f319342e086668e4b28743924aad85d230ec345430f89de10fa09fc30f05be04fc33f43ab955a0eaa119c2330c2933de5ff8cf38cda12dc4eb4b918bd62e42678c291034e0bc4154431b9142087c18d4cef8afe335a675cc870cd223d429a80b299cf171c1964ce5861a0b7412a867c99c718244d8432d865a19a227ac453082e0d1427a89d711e21c4c070838908790d162298417156a10e4070834499c310ec21c80e30c312efe13c8bbe99bf17bc2bb81c71211118e2c280c101a6326423144c9808a132266ac861100a06743f54cc9988a2ffc40b474f8e9e15b43a041438286214a663c173169e020265cc63b070a15e42ac4cb187b214e2059c0b30c5932be64087b2995303744644a71814e29c41044ca789ce10fa4f6c9ed178d328e0d782088aeb0d341a588690aea220a650c9d70c9e2fba607c1a9181d326625884a708562772648c18502fa14ea640c0a3026d313e5e6853a87f318841fc405f80be06cc01b4c4b851e0a4440e4557865e0aea169c5730aad0af616982bc846f184411b81f2987716d41348602977f160c0ce81f2955f12b44784787913e1e1a4c6c63b177d245e250891690ef2abc4c689168f0f21dc3c38912980b12f46024c138b6a2e5a602c5d90cd9086e10d8d0e877f))) (q (q (ReplayFast.packedGroup 6 0x4f6131813c9207076c44648ff90be22e40b38aa2841b0b240ee820c91fb087c04c48ef94820aea470c1db0131235606080d31685097e52e888c8153318c12f814b0152026235cc1c7051e098c15a8a07028226c467a824d013a1ae2452c8a502be203a00cc019044608e44a8408b81160262006c00d11a922ae00688aa820f003408348cf801a2762394c00d0e51231e0068978915b0034663431b801a0c6a1b8c00d06e122a60068b6c914b00344c148a1801a29c23afc00d0ebd22760068c6e911b00345a74601801a180204ac00d012921b600688fc829300340a44863801a22b242cc00d115120c600688a4904f003445044d5801a1352411c00d1045203e006888c86a700341a943cb801a0f2a3d9c00d12750a2e006828a878300341e04799801a21b23cac00d10b11e46006882689c300342704789801a1eca3bec00d0ef90c76006831c8133003404c478193e621bc0d280bf13551dfe1c38b26892f0bc43288669128627e424b85c48ef713cc28c477788ea110a3bac2790c2115e61c285790bde2be406b8949015903ee07d84488edf0ba42a7c54f187516de2a78aac8b4716dc2d1420d841a168a2bac54f0ae91d9e4c385a28ebf273c2d1475795da168a3a7c9df0b451cae64f85a28dc7153c41845a98b52168a0c5c54f031507860f085a28c57153c463461d9222168a301ca3b0b45180658485a28bff18742d145f98e56168a2cec7810b450c562a783148897112c2d1459b924e168a2cbc9730b45165650785a28b272f542d145658aca168a2b3cc9b0b45158e5c185a28ac330742d1455f93ea168a2aec9d50b45136e57b85a289ab22742d144c995f6168a245ca990b4510ee51f85a287fb26dc2d143cf9376168a1d5c9450b45076e0ed85a283af075c2d1438d871a168a1d2c5ff0b450e4e2fc85a283bb07742d143918b2a168a1bac5970b450dbe2c985a286d3153c3bb43498a9e180a0f3c54f03cd0d062b385a2861f15842d142998abe168a130c5630b4505e62ae85a28213153c30040918a9e2382047c54f072501be2a7859a8073153c1c840178a9e167200ac31f0d1500363b78039002e003400a806f02de1d22037c0c502ea1d5a021c0d10e9100e600b8015001a00e43ad80d1008501260e382d2808b12cc26a4043801a005400b87530086003400a80170089011e0f9809d03ed00e65358ba30086005c006801500720bfc02240399746010c00b800d002a00e4022c1670e9100e63b3828f055200a40c78ba300de010c23b878909061dec00b800d002a007c02384bb095e02fc336866b0c42011439e8039032605f40cc875f19721e441658287136e1e5201cc767051e0aa401484af017e12ec335864d0eea1dfc01c854511e101163ba877f00722ed2021c01717d6003400a8043019a1d6a021c00d002a005c00f80430f1201bc23a877b11fe012402289ec8113015c5464043802e1d9c47f8beb01ba040c00b876717d62ff400b800d002a007c3b3863d11fe2fac06e806f0862122c244808f087613c447683950eea00e4021879501121d7c656804d101d022602480470b2e158a021c017001a005400f87670c7a23fc5f580dd00de10c42458489011e10ec27888ed01121dd43bf857300861e445fc802301220e543bf82570aa6242c04e81088087005c5f587670c7a23fc06e806f0862122c244800d002a007c044808f11da15cc21d84f1072a0124021877f06de05e412b8553038e1d7c0118599121602741d541798ece18f4048c2b512120a6414d829704b60da2047c7670c7a23fc00b800d002a007c044873f072a0374315841f13d60ad4182809109ce13c42198179195a1d7c081809d013e023c2d182610c661d3a130ca691765023e0378049008e023c64d85e90f2207b62bf861482f3095c3b388ff0eea1dfc01c80870d6a040c01188f700b902463b3863d11fe18ac4f580dd056a095c20e841f0c4e005c0068015003e0e5421f8091038e072c477817901920d220bcc7750072258c01183fc82272ac401685388123095c1ca88ff0092011c3ba877f0f2a0e2438a87130dc602443af81d1193605f43c8857f160e14ea048c7130e2a095c3b387750efe00e465681bf0d5e1ac40268962811f011c1d24089872a1d9c06e84ef175e0c3c21d8311062618ac31182b5170a154c2f487950c3232ac65685970ebd01be037896b0f1101be0448091011e05e448e801700de2fac3b380dd022618f447f800d002a007c1478bfd056a095c0f682610b46072c318879912860d0420f8369028a14621b4c77500720c5c37e8103004623d21a0c76701ba0a3c15a81cb17fa095c21d84f10192218a130c017001a005400f806f17d6044c3b781ed0e7e1d9c31e88ff17fa037414782b504ae0c143ba803904c2188c21d84e709e213a434686950f3219344ab4261802e003400a801f00de2fac08981ed0e7e10c40448091011e05e448e876717fa0c14024804714e6098428583cf0d1a1a543cc80c50cce1d242e384db0f220dd421742618122023c0448017001a00543188799128603141308cbb0e9107b63b3863d11fe2ff406e828f056a095c3ba803909de0c4c28b843b0c4610745c285ed159505e600b806f119d044e00b806f17d6003400a801f12d61e2447f87670c7a03742528091011e02243ba877f0072005c0068015019a) (ReplayFast.packedGroup 6 0x26a22fdc0670bf51bae03386ea915f019c64348a780ce30f2451c0671805227e0338bde9137019c570488f80ce317a43dc067177521be0338bee90bf019c47b485780ce2f9a423c06714991b1603386c4907f019c56e480d80ce2de23edc067156d1f4e0338b308f63019c489436580ce0d92261c06709851e1e0338b0a877b019c1de46a380ce1a8a356c0670d591c6603387188e43019c39046b380ce1aca361c0670d851afe03386be810f019c04346d980ce275a357c0670d5d14060338ac289af019c36c44d180ce21ba234c067149d0fde033895a87eb019c4f843f380ce242a1f8c72b03ba276c1c743b983ba18721dbc58b0fdd0ec620485ef17ae08d430a4249893e1f5a09ac24910c902162f882750c29020e27d807f80ce1ce439b87130e320e1c5c840678fb6019c1fb88a680cf019c268888e80cf135c40683b900fe021404183b1076e019c3d881350f0e0e34423889b08d2135c45788cd08f213fc2214135908e1f4c44d4067908e226c1fa83f300ce04d444f4067908e226c1b7838d079e157c13683f1107e11f4280809900ce104c1d7483f89ae22bc25988a287e311f41c684d7115e211c44d83f507e2112c078809900ce0ebc20984b308ca145a406c80d11650fde26b88af07ee0fc441f484789ae22bc1fb83f10c66229c41fc5c710bd203645783f507ee192c3fc4777871a1dda3f8c0ab003d135e26b88568fa70fd41f9813489af0fd41fb83f104c621ec42387f109ae2c7c34c88a3096a16343e9867b0c2a195c13c883f0e4a203226bc87b0fe2211c1dc83b707620214041807f07ee0fc42c6860f0b7219cc25288a309ae03445b5499d8c860e9a27bc64309ed0d163248344897f171c25f49878c8e2f124bcc6431435077e31f81de9207192467048778cae339209fc657027d118e26884628b130cbc43b457d89a21622044c57d0111136632184d883cb00fc0f2413b8c8604ea094c2cb025123ce2bb8d0c80ab163c02a446d88da33f2076c47d01d9234632188f2915b0234456469f85aa29e2288c48313391236288848c8913144424445238a221a7a20ac51108291436288850c8a171444285450f8a22143a271c51109c5007e291801e82e705cc00f417782ee007a0aec15d003d05860b0801e82c7058c00f417582ea007a239c473003d11ee23d801e88f311e400f4485890a007a209c413003d1406280801e89ff13fc00f44cf899e007a269c4d3003d05b60b6801e89af135c00f44818902007a34bc697003d05be0b7801e8d331a6400f447f88fe007a451c46516b521ee3178857114e134444787db11461ec443d801f08de2c82451c3750afe2c94139890312f121ee42b81750f62229c43d869907ee0fc426b86730b72217e2bf860e908f18c444d4581871a0982268c857108e007c26881750f61134626880cd1135134626885b911a1134642b858b108e007c5a888a30b8e22bc2688580908f211c44d885f114523462c58b5090bf211c44d83f707e2161430785c710bd211e23583f307e2211c58988a6908f211c23588cd89662d6a42fc631115d116e22d80dd087d1f6e466889b10be007c23287db0a4a229c5ad84b3108d23363ed8525114718cc453485f90be215a43dc0c50fa5217e0ba87b1018a05bc3e948478c5e22ba3fcc2630cf51f6e131857307e60fdc2aa47b99642306425b8bec8f1731146794403880612dc28f476786161d9a27bc67d0cf60c4427b4397925626bc1cb8ad687f306845ef425f8b8e0fe4333401f90be097c468801f05fe0bd43ed88470e4b257c41341b9851e068413180bd15a61a9413e8b31156d007e42f801f0ff22344451887b0f161ee442388ff119a06e439248ff8b8e06841964725943e1f6a0dcc8ff04be26ec03b81b90e491ee646888ff0ca2269c4c343779966034c1bb428b851608ea392c15b104e203c65e43dd85ea0a441ee431b85120a0404c4129911a07644e58938803f234400f87db0636211c17c865103d2097c11788a310f619a42e385cd0b7a19ac25789d70db60be432889f7019e04a439281aa8637217c18d888d04be257c42f431b803e1f6c06287b8803f217c4e7884704be08e4413831b023204bc651801e939f234454188d105ea19444a987b904be217c0938287114621ec2dc80cd139e23340da823d042625b433585cd0b7a2dba4e7c5c711a126ee12f8239003e04645a48c810f1126662e38c0f0659260e16782108e4b05fc4b6441187a60d8c39284108d93194466544bf8afe19a431085390a7619b42a2886f005a12fc36448d38a9e1a4245cc2971a0120b60b88790902b266444144d582e2135212fc81511a6217c4c1882d1172205446885cf064a0b1c4688a83108e097c2ab49b785fa2fd24d8c1bb04c1260e4c188b98f72033445c88d1102a310c4c3c6331199260e46888150b9e0bf4451887b0f16217c3c081670fb51b0617e86c092f30b2c50948d391a2173c17e898b11a525ce4078117063525ae17f84bf0cd903b61c680ec92a311d41d548d191a218c447f494986ae24920a4c2c5029124960d389248dcf172c3734945862217cc5088a7c92772a944bf81d101b22c6a493c29105e60aa212ec31d05d5052618c82e9135a318c12e8148923b057c43646a98522034c06880c1158a1aa4171491183760aea483c2791a0523fe45c88ff14fd)) (q (ReplayFast.packedGroup 6 0x171c2c780bd165e303458089151145048e0e389fc8217192463a871b0ab203841fb4109882e114427784da820f0b1c3d181310f7d02de05b80dd084104161a38a6513e103d62398448806b053c2514031806a00c2077c2c506461e644368a0c81d704fc357406d80da0b24079893f001a03bc3a989db14662bc40ec81dd08fa00e407540ef81e60b24077808d0fe503be00689690f96003407982c900c22bac08540eb85922bc423d80f301ea02ec6458151094227644ac812280db003442e4043865e0ba4175891711a500461408954801b003408281fc801b0b244ea89bd0022003449c80eb0252059c03681b7008501b608381710592059c4468129127203ac00888a9001a05d423284d5011e2754036886d041e01bc1d48401082a0f0c1e283c1024206cc07785790d2a147c25a84b30fc103be190810904e20974115401182ea041c26a808f13aa0b24036886d001a108c0948011031206bc077888d02e20c8463c827102120f141c08415075103be09481af13aa0b24036886d1546083a006c00d12622232036c3230581003626a8129059207fc077800d0b32023c1f0806d0906247c10083a9082605c43cc84150e660f02209c4d5001a023c24183a90592104c3cc82ba84030b2448f8599025207fc1008357115206240ba845d064a1cca22ec00d09aa04a40c78171111a1e6413885e905d224ac46c88c510920ae632b8b8480db135409480ef001a16641f081ff116e22ec0ba8129031e13541648ab118c2172c45f8811115606b4421875b0faa03ac460806d05710f86047803503661174241851102ea05c41d483e10829117645d8c7d102103be09481ff09aa03bc22e8adb02521354570875a88bb135416480eb05722cdc182831911822bbc42140ef89aa00e409481ff059230cc5568add08ba2b0c1e5873f064a01bc15c8c97036a03bc41d873d0af21a5442087848af30c94346850b02e9117656e8aad09aa00e46198ad102521174570875088bb135409481ff059211742bc4ae1835e01ba56ec4d502522b6e0db806e883b107421e4ad182522ab4561872d036e2a8a561c129035e2a8a556c0eb12712a8e03784d4927324e444641fd82520b240fe80650f320ae2094c91d025127560ec888c933f267c55588c4933f13bc1aa449d893a142a378c66b0b0a12dc33485c113aa02cc437417387b60f5c1cd416182e6058404c41d783ae1602225c581089606ec1f9c0d713f90c3e17a87be830b2a4c3cf80dd08c2040c42983130eb20c4405e80c915462ab43e1828f055203343eb89fd037625fc3e684310c7a267c18783f30d5e06141ca88f50fba0e3c0e58566861f027404f80530c2a1f442f486790bde0dd418741858d5e021c47a86f1030a14ec2e385cb06052ade1e38720955b1e7c4fe87cd195a217a551ca930f3e033415387d70c661f743188c1f0fc12a660ba87ca95271f2c30f8174951b32cc3574a7f8d321f2a53cc63311ad23a645f80d102ce1f82040c0810f95190638986d88c3f116431e86410c3e0c4418984ef1a3e23a2539c62d01c223324c0c62f0f750c3e0dd82ad175a0c3a474c4ef15b610c45498c930c32240c38d8ba707aa2f62320c61f09de11643208573055a0d5230fc4ef0c7a11644ae8655148a10c454986810ca623a407189810562096430f467f8cae18dc539895d0fb219fc275867d0bd22c443ac87cd151e077458685ed0b861e345658565176e1f42539c46508de11ac22c87d70f3e1f4460d87d8922324445554177858a1d3a0b1c2c50d3205dc0b1886d068d29c6356873a93ab0cb42e082a918222ef44ea4a6b858a077464b46f98cba0bd417f86f9109e1c943f14a698c6623023bfc0dd01b61abc1fa87130efd29765c58a97056203640df86a4949f0d7c4784a4d94361f8a0d1c1a315a127f613189fc948301446854a3f8c62237a51dc79b143f171c50e8199035215fc4b5c2ff0cd21884326864f0a7219b44b580bf07b2228c6104a1d85fe339a50dc0c50f8108d630a82350c1d22b607988ad0fe517e60ba886681eb059407a809887bf171c5e68378875b0ebc1ef83ac8b5317e407585a8803f139c200801e9427173c3084a1182da0262507c09b1215077e22e84ef03bd27e65c68279033a15fc2e584110c2e18440fd8b7516ee15042048407004e17dc1b1870b0e951c1e13c819d0afe172c20884d90c2e07ec57a85410812101c20780270c420d8c383888e82ef05dc3cc44118afe172c0ce827903f6150430b8be3004e0e6420849f5871e05e2133c2f9095d0536122823d0146053413348f991f209024f8c16302ee0262397c4c50d461cba133c2670131277e27f868c80d301a410540b384c6303c29a82950165277613186d9110214be1de88f10a5e02ca4ecc4a10a19275e1b1878b943a1b6221fcb8900b9013e1c2840917a210f421f804f083e13c447a86ae80cf019c3c549d580ce32821fcc06707f106e603381b887bb019c1ee44bf80ce12fa4dbc067136d235603388d48d73019c35c474580ce1d1224bc067092d1e0603387808b5b019c2d649cf80ce305a27ac06709e905a603381689397019c67b49bb80ce2e3a4d7c067160d26a60338cfa8bcb019c2f2498780ce34624adc0671931171603385c491e3019c478491380ce2772485c067130d23de0338bb8919b019c5a148b380ce) (ReplayFast.packedGroup 6 0x2014056881b0d2a20643018811004202a40b382f510060c7c51180fb0c660e3440b82a718c102b6056815082a72f7414d851104fa086a0a7c58d0bde0f42056c0ad1006054c05688030cae12d40548767100102b625a8675070202b40eb838d001e053a0ebc38103ae0e3405480fa83af075c1c688050bfe03b403582cb0e7a22a41d683af191e1052056c0a91002112c2b980ac889719d41c08a6503d210c41ca80a91002201c3b0831306222d842b985ef08962f3a25ac38108620e540548801100e1d842b4815103d216641ba88170bde149447580ad179e0c4c225c38708ba1c4c2dd85c9135e2e5432a8b02815b17bc31e8a8f0c4a02b4159884b0d01054e0548c651001054605488010fca054450380a910020e34544885282a31f9433a838101522004182830b1006112c1758153096a11141c18150896b02a440080d719bd112e1c0838d05d6054c22143818862201405488010c7a1d8434c86971032206c32583810ad2112c1c6837506de1f9440b85c7146212d42f484bf11a21a9c4018305068202a40f182e8897f0e344a544b58cf619f43088145092226ec39d84b4889715a405488010bde112c1e8c1c707a1112e2f78569015220043b087e50b32205c2e38c6906260c4422e43818702201434b881b08960e0c5e78817080b18cc20241518c7a0542225c3810886201434b881b0d3220643258b048703201434c86971036206432580a9100218f42af890d089509c60b387a280430084202413b862604ea0cac5870c7a071c2b88ad719d20e1c3888a5d0d4a2e2c12d8195056a011c3bf402184e20e04054880117b60a3c154802900420e5440288070ec218cc40b89a7097e12e40cc864f0f8a0f644788167017a1e8a010c631103200842528381870219b2010c80b06f202a4400880b0c62206401087a3017a2f6c14782a90ec22fcc31988170332228c25c44db8d4a136a27bc64b131617042e982a9144e02cc29a8d170db112e62e3857f17d219a2219c5ab16f510362f48b6684370a3c4fe8a7d02821afc35786e50d4a303c10d414789722a6a09dc0db027613cc0a344058c0620421e8c35509ce131a0a9c15313b10de6318881900421e8c31988170b0a1d842e383d11992269c5f280bd0c42193c0cc88a306f10f7e0b787c487a318c440c82ff0f8a05bc255437f84b216142d78adf07420e6c02985530f19008631980a9100218f43ed858b0c6220641ca8021071e204c4038761102e171c1e8837f090210bc1ab837916e618841ef85e90c1e101420684f70e7e206a1efc1790682167c0ed816086ff1d8405488010c7a1f6c01088130b1618c440c83d10b8e03fc403861f081228b448a860f049e10cc2e3858b07be0dfc5b984b70b5910ce2e3858b01522004204860f100e28b41278745122a187c1ac84330a4e17dc2d6c3bd0e9510ce1ae85c70b1602a4400863d0fb6102451687610a7610f45e380a9100218f4219851f0cc6163e147862c887b1024307824f073e2f8c0f880590d6a021c0718ae487a314944f3838506f2072c5c8835706ba10bc2d68481087a1c6c07088a286ff14e45b985250bed00863198477072a1d8440b85850c6220641e885c7085e0d5c1bf8cef06f200840cc862112d6269c2c787c487a311dc21783d10fb6205c31888190862201c1ab87510b0a0f7c2e38379081212a45b9852507361b64389838a8fb711c43d1846b0ea305d4402473f874a058238bc25703a11b4e4ce89f68c0703343d180d1052a1f122c7c167095515e6326864f0db11446011802903ed0a6e14d8cec884f109c316445d8c221174307450b938a269a27cc0dd13f907ae365827d03d61afc07380e30569012631e804889b71f4c3ed44b58cf619f418984f887c3164459643a98f0e1afa054c0a914be02a452d829582ce2012054c811052a02a440d88050632200c18286310522098c4038761103231cc16f89f681df07741ba80ee820f0f6c1eb83a081530a5440d880504c6204415587610782206449788170afe171c5418a311006129425a8a6b0fca24d460683e105420d5c2f4842f09a229941d487a3020e1c5c05482ba89a311fc239859f13e912d632582ab0ec231a42f78b03028a2a7c308860f049a117605086ea87c3192c1318a83153d0f06318881085cf24443a7429590220a5440282c505ce200c1e0889d10310e062e3832285cf0b9c4024295852a201440888070ec21f941c088030c6220641f086d3110a1f14209c2ff0583151416043e190220e0440188050c6624d440b83cd0fca163419288070ec226542e383f9181a097c30183930f8a0f6434b869112ee0ea42858a910f450e061c087e487832da419143818c62206463988ff06450a56402838110060a54173c00d189a1e8c06287c4852b20144088381100618c440c829507a20f1419287e505ce2e5c15d81070c660ea63f28761102e24d4094c5c702510e064088631103231cc32889a706450a5614a83238c66205a160c2ff095e16cc5ed86d8852b201440387610c6220642e3816f0f8a0bfc44f84d1017e303a138c631103108ae0dd8aa903b9079605e81e505263002100c2a918222f941498295005627320ffc32f031507f61ba81d6835f0c0c154418981a220420a7c3ab029e110a0a8c57714a1053e0aa850c825302f42c181290a822cbc0648c208253))))) (q (q (q (ReplayFast.packedGroup 6 0x43458a878705aa2c0432e81af00b6026c068877d0f3d016e35b805b0d7e33fc4ff41af89e62c7455c86d90d5a220437a81ae8acb1eec3d386310f6a098c27880e515c62c043d087a90eaa1eac2be80d30182282c4ad842d06be15943e088bd0aef139c28c45158f520c9433985150bfa209a2b2c42d0cae265c1b245558f320d1a2a9c2970c5913d62bf80d304c62c043b18ab10a7614a427a453582de1e7a278c7a90c6205bc629879e81df03bc3a744dd860e072453e424f8c2e093c30744878c72121a0dac599036a2dfa1aac5770bde1024207840707be13741aa86810cf6071431086230ca623dc2aa871907022e6226ec5770bde1024207840709de13cc362852b15aa2e5447944cb950a25cc2dc88c689930e7c604839a897f16d417441b18362005225ac1c70b06068c52085c7165e0fd413b85f10c21117e3238a6c88ab06d400a444b997e1f9a1f7cacb0c1d0856295821487730ee40ee88ee870313c426e40f381e60b1c59b88ac86ff12a46688914850b12dc5ae409d88121c643d8871107161a0c1cf809d004e0a144a7836686bb0fbc4a841cd8a5a070461a404f870a320c322845f01ba072c0e6804e850b171c516401f8c96199c307867b094a007a0c1c7130d5d058e165888d064e0a141a340b58fba02d43f085c70ca21a7c33440b58fba02d43f181630f3e18c40c142e386ea01a2146c6310fad058e34a82cb19e200544168a04816b02d40b187c7030a1f6431e81750f3e0e040c1c0cd0fad02d60b187c70616061432b82970c7a07a41468c6512fe29f44688b11161a04f467884eb0bda02d4171818312462852146c1850fb20c2c32b82970c7a1f343ac846f151e04ec4bf82b111a204f406c81bb0bd217b42b287d106fe0d6c1ae835910e9058e006879f058a33c400a8287113a058c3f1865708aa05dc146844a88ab15fc1828799013619fa225caab0bde2f3c58181bb170a0e0c273820918ee1f6464581ad0e910a36317856902c6052431f8b110cae0b14146878f0fba17bc5778b0d170a0c14462873314661d0420d822f019a008220dc1e9002a11741438cc2851b01bc1ca85690522058c0a4863f0cae2a2c0f48cf10c7e14945a38b110cae17bc5868bcf07be2e1422e83870e2626ba0a4c2c5113a003407ccabf0f81024631782c506320aec0dd889d14d602440b180f9189a267c20d40f9858a0c644d682bb03b2052462684cb10c603e41468a33024220540518823036619bc122441b801a29321b3c34b0f160d9a202c4330e310f461e8851e87bf13ac5d843d1892214721e0c4a708590ec6216841b083223c21ccc25b13090e062398d0886f3272c33489ab0c4a0694154434582ba284202ccbe300b10c8e38389f8804318c401042b9904a00343f741fb84f62642056c61f0f6d02862f782b88043216c056878310e60054010862f1176069c2e581fb014207a442c88290afe0c8c4a28cf10a8214ec421802b0a52025416587b5017a1a9461086dd07a6074430b8a7d04f61f4a191c8c10ac2209a050c0150c5e22ec3fa80a11182160c13c85cb13f220a46118610814322ec00a87830b0609e42e5870708222efc4ff8b2f181a1844050861683f718bc63e88ba8043216c31788bb18fa1a5446086990afe172c449878300421fd413c819d0e0e2efc59786110c2e07ec2a080a18be6101c0138d1280430dd434a88c10d3215fc2e58873034e0084678853b06ae210c2948c4d105200ac30f8945116e157c2c085ff0bd206ec3da860f0c2227f405083f4846b17bc1c387150e2608d44ba86110142101c359831310f508d62df85d1172a2ec436c4227916e187c41440ad802a18c4056862f044d08a613c8ab2844f1fd445d8591033a0e5413c85cb18fa167c4ff8021099217a41cc8612815b216c3c1887304c602b4414800d02c60b1444e87b508d623042c58409044e1b9c11482a90192065c60a870d189a210c5868b1110ae09ec0298c850c2e17445244229858a0a4445a8842844f0bc41d88a6b108502b63c18873015a1a5434c88c1137e162c204846b034e172c5808021128a185c1ac827b02a32b545e340ad8c5e22ec0568cf1108502b60a884cd09be02b4404415182a20b2c3da878310e619cc31785b91176069c2c2898d019208a429d80bd0c4214a429388f50d4a1d1c0b78409046a185c13d8275111e17da0a8c095108618bc67888ba8153076c1034021834e150200ac0150c060f0200ac603102218cc00a880b02a2162c40c8021015220140b387a30ec20c8a0a8c0a9002a202c301881109a60de2054c15114be204200ac015103202a401088050ec20bfc3e281670f46089c2028323902e03242e38915052b0a9c138c0bd189e14ec25b88cc844f180c408857f064502a600a88190042201417f83de802b02a44008015102618c440882270c3e20140ba8a5a844f201431888110152200400a8813103603443e28695051e1154138418989d20d1200ac01508ea204423e8a5a815b089c4134015815a1f1400a818883af247446740ad852a1e8c00a80cd10210056318802102a202a4402816718e6200c05681d719760ba41758117121e111c0b788270a1a09a400a41d780422014639880310320c1418f881b0c9602a419b880082a31f14010863105fe2062056c021100a02b440d86951032054417f87c482a3) (q (ReplayFast.packedGroup 6 0xa5c4dc83090c7a0aac5a981c7056a2724024857b04661ea442880c2846718f42bd814f14060a5c4dc830905562d4c0e382b51392012411987bf110e030a119c233052e26e41828237809217a411ac6950d1508ce31e857b029e0a5c4dc830905562d4c0e382b5154a272402487c11116030e23780c3038e17ac52088e70efe1ec40c1c40907a1053e14b89b9060a18f40e382b5154a01242f48183046a08dc0a78a1b0c7a0a5c15a8aa504661a3c27f8239018a13c211bc3050f52259406e823313be21720a7c2370466053a11ccca90f7d08de0b787e2846b060c0e3829713722a9402485e902ea0c144b2868b0467246c34b8864830718f415581c70ca22cac04f82330305067e14b82ab16a6067a119c0ff052e0aac5a98235033f27dc0cf819307dd060e04f863d055619445958297038e0ad455280490af6060c3e088c1096a27920c1c2ab0ca22cac0e38297056a26e4184830516a627242f481c70bd608cc3d48183046b0be4160423381ae0374520823303060be413385450f6108ce42d885d08e613fc22341838d2e053e34784ff02de1e7c06e87d8828f106452986d10e41027e31e82ab0ca22cac14b8b5307b90226147823303260aa2024c089015e012423d814f098e13fc2fc40498ae201243ce8089015e05d2024c089015e05d42bd81c7030618f42ad890902820104024852d0c4226cc057885d1786038421b867b013e051c0fc409f828e184430a80250b9a027c391414784fa11a40a3880c84670a3c154819f046507ae0d085110d7102be057844f0c7a15ec0e3855b0706242406b8449015e11642b88465179223120c1c57b0e0505a631988be821f00940fc88f5180e1aba083c92d0a3902be2bd81c7030602bc13c8236815f012429686290af61c0c0e38909028200f431e89b3011203fc083818f03e626ec367810f015e039a087c141007a03840b44107802a060c08a80490a5a15ec38181c71212050401e863d0ab626cc04480ff021e03840b4810703e505a6126827d0d5e051e28888f4821f15ec0f4814704e6093413e86b30e2a0e1c1ca8409002e183c2dc824518161532083c0490a5618842bd8703038e24240a0803d0c7a156c2b889b3011203fc08780e1028e093413e81f10d6605a438a8743070e102430781070bb505a617a828508d20f7c4d44147975618541c3840f0e2a1aec0a3410f833e0124295852d0c4e1884314857b0e06071c4848141007a18f42ad85711366022407f8cb30d4a1b54365816901ce0bd414282ff086e0fdc08784a90935060e024852b0a5a188431481c70af6242401e87030ae218f44d9808901fe0aa414d851119661a94437863d05360aa448281698c7a060c12681ea822b15ec0248621038e242401e85710c7a26cc04480ff022a235c11a8a0102d108d62b88861022a235c2bd8703060a071c04481e9075208d404d8047031e0bd417f893510921f7411c8a230e8201dc0ac88fd05150ea64308247111908d62b8811511ae0124295857b0e06071c4848141007a18f42ad89b30d661b0c38a86ff05ea0c5c30f83df070e100c3d841158ae2218408a86750ae219742bd87030c7a071c024852b1212050401e89b3011203fc483818303eb0934234827d0d5e059c3ee82f30b65060e5d581f90c22185404f83d7028e176c38f86b6822b15c42bd80490a5618840e38909007a18f44d9808911b2187c33d88c509ce131c23b847d1176225c5d585d519a502260fa8115038e15ec31e8909136600f40444115838e15ec06e8908811315ec0fa81c7148218f40c18ce91212045404480db04ee2a320c1c57b038e290431e8ce9136601242ad89090a5a010411a838701b609dc0c14235822a00945cd41f583ea08d43df87550f560ea425f82c1046a12fc3df87550f5605a60e3857b024602bc024851117b6188429689a30cd612f40b444bf8f7e1ea417f8534875308d40248621075218cc3da441b8a220fbe14d89a287531efc06884b30f9e1e7c4a187a9002a132c3d342358ae22602119c29b173d08564d4802483eb15c43dd41af8a4a17bc3218bcf11d60f7c1c382350e2a1c4c37789af0c1e1844207827e80b713c43aa87ab04c61ea431887b500b60b1404887a7035e08540fa82330f82195c5868b1107721eec0bb83050f320ce404d83a8846718c43da87a900b61a5442c8a38842b1ea402d814909e218c43da85730f52016c04887a7058a098c3aa87ab0cae2c3458885ef01422bbc58183df0f6e0c1451987330ee608cc10a8acb07de18542e8827b15a908ce3aa841a835f1ea402d80910f4e0b1427886310f6a039413187550f5606bc2b98149161a2c442f780a115de0f7c3db830514661ccc3b982330837106c51c42338ae60854565823307dd06be04887a7058a13c40d7889d0f8106be0fa8657035d07d6162858b01de1eba0d7c1dd031e0b1413183b90f76069c00a82870412081c1ba804b0f5e0d6c4f7405b8ed618bc3d4863115c61ed43d087bb0aca0c644d6805b0f821a5449e88bd0bd212fc250801d021a00542f185151471043613c8ba880b71ea4278863115c615944d6810d0f761ed43d082ab0f562c543c386b70dba016c00a8989045209e456685cb081e18442a08b2f0be60d840e981f480b715943dd84f10c6203943da80d309e22b8c3d087ab0eaa15f411787a9135a) (ReplayFast.packedGroup 6 0x33c43e687590cae34540c2897f161e149c56286ab16aa2e720ffc63708ca16345888b0d0cae1f340d089970f0e01bc3ac86dd0d7e011c58781d280df01bc3e541ef89d22ca20e6c19305260aa2085cab50fb101be03787e10f9a1d644db849f02160a1c0e687c900de05d444688cf043e045453a87e2822b19d4532410b839a1f2403787e1022a042c066879f152205d463387d88217045408587c2822b07343e487c3022a15ec3ac87e303de07fc3e381c70246281c0a08469054e07ca0ffc883135a09240c581ff01ee153c2c441ef839a030406687e30f861f243e687590f3e09243e3828f03de0aa465986fc8493220c16383150aad07be31c8049038e048c50382330112038c18b41cd80de1f84211869f0ca2092452b81748217042c3e3406f8c5e01ba08ac3050632281c3e3406f8fba14942b686390f9a1d640f786950d321f8c23285ef07be01bc3e480b50cae1f0c14f8355039a0dec47a89af12e901be3ee81ef0d32119434a87e30bde1f343ac806f131204540e287c70a2a1e7a037c7dd03de1a543f1856d0d32119455581bb0f9a1d643e180910f8e187c0d7839506b632942b7840900de063c2e583a1050e1c720f7c1ef0f8602d43e481d7093d07be3ee81ef0f8e0684141c04919c62ac20f7c7dd019a1e7c4c481ed858e22341908283068d07162b686390bde2aac1aa83df038a07b44ba827d03de16ec2e4887b12c61ec22e2cc0d126e199a2daca4107e906060c088cd0d4104a60d081288b5f0ce42758cc1116506562c38195038e068a1bcc37917fe26ac133886e8b5b159442745ab829a0d1a2d3c05b0f7d15e64578cb70af107fe17580fd03fd088611080988b2b063c122457d995a17922b8c5a712d9132e3aa87650eda00343ae43b190ce1f0400687fe852f0a5c5508b3a846b2c042a0853d0b92256c29483b0802b08d400a41b5836a0052117c4cb0029008611780208023004400a45658e4a00522adc22f18e5154647c8014829b053400a4545914a005200cc01900290c6e18d80148a6b20c400a443b88760052295c5950029145645580148a2708bc3de44ff92be0052263c22f19a9017e02f8014897f144c00a44bd9142005225ac22f182512ae33b8014894f08bc25543ff87fe005224dccd90029125e4cd8014801f08bc007445f940a0052212c8910029101640780148807198400a43fb938600521f7c96f00290ea6490801480f701ec00a407380e60052038c07100290886110801485070a0c00a428185020052112c22500290d3611785e68613177c00a42f98bba005203bc0770029088e1118014850f0a1c00a423f847e0052120c241002901e603c801480eb01d400a42f78bc20052144c5e3002908f611e8014848b091400a41b3836600520d6c1ad002908c61448014843b08c4364821c85830c64371428b89ae25aa139c2ff0f01099e2ec89ab0af1096e1828a0f063908ee1378348834b0a4417b81a484730bf414782a917e6065c05e8c150b8a0de2101c203053106961548497032e06941fd421f843e005211bc69502c508d616589fd01ae059c0b8869300f5081e103820900d601ba119c25904b629f20a1c145028507ae1478263136a071c0f54215834224aa0cfc23b0029018e076838d00d60dd40fe80630f65053e03680f30fed051e6248828821f207c03687ea821717bc024409f8ca62d8a041c6f910cd009614b8049038e15ec31e82ab13722d4c182814f0472009407f809f021e085411a8237033e099c25384b1038e08e414b89b906120aac5a982b5154a27242f58233028e1ec428e810b00aa020a133c0c10a3e182c20781f3196620320cfc025021e08540b380ff0c7a15ec0e38239033d08d631e857b052e26e418280490bd2113c2328459046a099a0cfc19f0fc1099e07f81c70472099c139819f117d09ce07f81c704720a5c319845f0a4a067c46b4267833e232210ac10f029e020410a8465131d085604f829713720c1402485e9150e0852119c5eb1595085614b863d139226e4184814f021e020428c863d0af6071c11c82ab16a601244c7851d094e10942198aca821f027c0a7829713720c14024810f08ca17a45438ab8821f18f42bd814f1406027c01280ff038e08e414b89b906120aac5a98aa51392249c17981930342022414d8459021e07d653c88be821f263c31e857b038e08e44dc830505562d4c02485e90c5e1a540fa868f09ce043a04fc1c7154a027c46f82971372009407f863d0af608e40a7830905562d4c15a80490bd6316c23285d5028e042c04482d90c5a149458b410b8bd6071c11c829713720c241558b53056a2724119871b042a042a119c5eb0aa210dc316851d0cb62b2a04fc02501fe18f42bd81c70472053c04f8a03033d030e06e81070a3e0f4439c8737096e12cc05b8404804b053c0e38aa501861f04237863d052e0ad406e857b13720c241558b531392012452086c30e76041c0e38a410472182c20480248187030c31e857b038e08e40a7829713720c1402485e904661ea41338273046a1efa139c63d0ca209cc54087b484e7108c0cf42678af6071c14b844f11c6039422f85250c661eea119c29713720c1402485e9150e053c237863d038e15ec11c829705562d4c15a89c90466012211cc34d06a21562119c1c7148214745e3860b004b00943bf40c3829e))) (q (q (ReplayFast.packedGroup 6 0x269446440f98732051422e40958b9a32d2041c0950f82033462d80950f8203e404181c911bd04a601086e681f302543e080cd14d22362041c0950f8204a4445879b018a033402188c101060a9c07c88df0472219c2b2884f0ca21a6a07cc09501f1020e04a87c1019a2304094828f010506ae0c981bf16b227f2041c2a9010628fa085c7470d5e17dc525409590ce025406a88c0812b28fc04a87ff0106222c3cd81ab021623020d5c0950ffe04a404183e313c9025604a85f880df11f4037409590ce02540cec1670085025604a80d1118103560b380d10085008617d80210085025651f809514760674021409582520a3c04182a900522fcc32e81e901fe222c532886705962f6c0dc84bb096e010c35180950d8e213c42081ab096603520dcc0830cda250c2e78545109d04a6433825b037204a441a87ff001a1f0453281fe84b704a441a8abf076107fe42c8248837306e43e081ff0493031402141ff82de219a0e4c083111628ec67388670086261c0d385ac837304a43ff8835001a219a0c2c4d3008504a60948043030a06760b38866830b20d40948867030a03e446f4185808619740c287c1058e06e4460819d0262299429a41b98106222c3cd810a833b020c2698481085e0d5c31988d90b0e2f2a0c2c083019a230447f89e482a7115c1e441298252237c0688c5a8253222c3cd8412820b05bc02140b58b9606745df8b7516ee2cbc3a681d280c32fc40d08926808701843eb80430f8602d409882a2816b02d408287e0816b02d43e381ff008621ac3e187dd0afe1f2c03087d70f9a1d644ca85c719ce33bc53b825f165e0c6433183d90b8a00ac09486010f3d04a605e86a518421b741f08ad304ee074a05ac1ff0fba15fc021886b16021f0c13187cb00c21f343ac83e3050602d43cf80bd019204143f0869f19de097c0a983d90252308412481b90fc502d602187c303fe1f742bf87cd0eb2018407f826310d62c040c28153083606ec08280b4830b010c3e181ff0fba0f8c03087d70c621a7a05ac0430f8607fc3ee886b050601843eb87e119de097c1ab84a5085e11dc241838f0b45010e0ff87dd0f9602d43e480430f3e003416587c7020a1f84360854502ea2234532821f14e90416030828c808703243e581ff016a1f2403087d700860c1418f831903921f8c3e381850fb211cc19b864b0545010e021810483930dec3e581ff016a1f240f482630fba15fc03087d70f9a1d64182831f06320c743f187c70136061409d809f06720a3c12d8a7d10a61f6406b80d912a21f44204829f0b921ec40e488f086f707fc3ee8061077e1f5a082c7cb03fe02d417587c880cf17b404e40438f9607fc05a87c90fba019c53582c5012231f415d828703b204144ac80b90085019e07f890f0f8e07fc3ee80610fae019c1bd83bf98860a8a1bdc7cb03fe02d43e487dd00c21f5c143837b0fc606143ec8473088e11242508917070610945e784cf0c620eac21787e106ae274c1f2859519dd0dee3e586970b6e0922033c1ff0fba15fc03087d70f9a1d6431887e10b8e245405e82951332019a1bbc2330c22092c1268a7c854718c43f0429f928a1bac30b42538c6e0bd414884f684931a5c2b089f083ff018431987d6835700a45418651000e02c40d585710db621ba0ebc0bd01920de208fc51f0a320f4c27489d6823b102423583a080eb0ba4175821f023e047404c8425063601d412241b58c6e2c32054c287036901be1ba806b03fa03b43d94061893e2a6403087e101521f8c32587cb16be098c03787cd0eb212cc232837f14ae24a45428c6701821dec53b85bd0fb21b640eb87c30b1a26a40668cb301a60a8c297879f03e62a440df87c683af01843f080a90fc6192c3e58a5705fa29dc5328287119e127a054c49f0f9605d43e581d70f8601843f0806f0f9a1d642598943136e05c444687c9050e1e441d280a883af1f2c03087e100de1f343ac83dd0f920c7c0ba81d709ce1a441d2888c83af119425985188217030425683bf17b60ddc36c40a9843e122a030c10b00c21f1c03787cb14d61f0c2c6849f0a2a0b1c646890680f72a8442f406180c22b64066879f0b0e068458080c107c6034c31e810b05aa19743e6875901521f6454987e300f62e940a9c1a1051e14a40df8a7d030e094c0a94189831223c2054c06115b2075c0548a7e83af018456c80cd0f3e06842c38a0b021601bc05481d70fa2119c1ad89d1185610b20ebc47b051e18f41c680ed0756110c06b8917199e0aca054c0cd0f3e03040d080d30b0e01bc3ac846508c6256c3e8838d08fa15dc221407b8f961a5418f851280c31f0c085806f0f9a1d643e5849f03ae08dc34c87e308ca187c3ec806101a6030431787dd0afe118c11a87d106ae17fa030c06f0f86042c0c78061034e2b62030c2cb050e05c4446821f0152018403d410b8f961f2431787dd021602d43e1410b8522034c67882630f9a1d640d080cd05521e7c060829f11ea092408587e312fe1f1c0f681ff0d31042e34a87d502161f1a14fc587161e0c5432b87c70faa1f8a124c263019a1f343ac829f04922bf44c943558cb221e2085c06f0ac21d641598305101a1a3404d84e70e52042a190c6210cb6293c29e4315961e06fc16d8d0e853f1e7c03787e30d2a1584446424984c627240d085870522282c06080cd01a6) (ReplayFast.packedGroup 6 0x15fc46b85690b1622642c088c90b1a1ff43df886501de20cc0b484610c76336c12dc38304c107962c588990b1a1ff42bf88d70ae615a412d8581119207943df863b08b22194077883301ba159c1c18a2f02d1079603585a910660794173425b8b1a1ff42b981db04b60b9e446886484b715fc46b87bf0c662cfa12cc11905d507960ed85811192187c1d2861c80a706740068833051e249c61f815e8087235c432879700a6010c1548201019a0a3c12d87be808721940d3828700860a44147884d10660b1464b8c6303b204544f8404390ca069c143818f1132098c4438797027e22fc0f287bf018a09641628833074e2134082861f119211d416f819f044a0fa4021842f02360dc216fc07300ee0c7424b87850232097212cc1a704c60a1c12c8115020909664438797068e05ac182831d05be21320f2c89903d22194443879716fe00341ba883302ea187c0d7405390ca014c09fc0cd01aa1efa029c86500a6079409f82a883cb0a44147816f909a29ac419413f80a60b9c21888870f2e235c0d48263072a07943df80bd03321ac438a838b0d4a05bc43280c5020a320c09f884d14d620cc09d87d310ae29f4159833904b2040433e839d0ca6228a09fc26310ee04fc42b42e780a607943df826311ae07a443288870f2e2324173883314d6213414882a919e20b1416f83050e9d0b9e05e828f188e27ac06e80c903320c444fe800b1a21079613188d710ca221c3cb800d10660a3c48082a9074e057e0af884c80a7098c46b8865110e1e5c0f28833051e240415483a7109a014c3df815f82e2057c07ac4ff0131014e46b828f05520664292887d117e0e5443288870f2e05bc05e8c0f0d561a9402988c913d6037467e87d280a70314147852504c610c407a87d300a604142058c8507a20b9a07ac431051e149443e83950072098c48582b300a6035c07a826306723214173c359114d079613188d70a4a21f40f48865110e0aac00687bf05ce2134148887703ca2aaa173c2c506320b9a1e9c3d3083115c640e861f108914be29787ea8ad71ff40248832864f0ca4193809882ab0c9427b403582aa00d2271c95109c61dda2b2c11b1359158626f867287f3235429c428b90a21db419980990c622194621856118a2227c1fc84af188a06a40cc80bf0515158603980428a6b139c06b85968a5f14bc3d480cd018a216c31880808a5f14bc42d80d1037214d446188510eda14bc42d80c101a616340e686b10e2a14d458c826308ca311c40f80c101a621443b68463046a2c0442a838906be0a4c2abc71b0b262172011c02b0046047229ac8510eda219420980808a5f18c443288ff15d114b62f4845c85df0cbc2744185830a10ba13fc32f0ede14b210bc5c7050a2454541856b1886183c207856b0c221494131837718b209fc0e586ed0dca085c38c42238446006408d82ee8a5b0cbc041424b84961852286c5eb0c1d112622484e382aa1432149c2a901a60a4c47844818eda207c06984808547138c08b8119023600641518752835b06b40d98752854701dc151816d0131144e03c82448477140c11d84f689c3138419a809882bb1fc40ae809889c705b43c4443d8c9210f209bca8b0a5d049e09384e28243049c0904043826e010a0aec15d008505b60b6804282b30564021415b82b6010a039c073008501de03b804282d705ac021416582ca010a03cc0790085137e26f80428237046c0214117822e010a097c12f0085046608c8042867719d419d450f8cea1a72286c6750a19142633a850e8a0f19d430240838d22020a281c689010513de346808289d31a2c04143938726020a269c50701050cc6198808286670ccc04143298652020a193c32701050cd619a8082899f140c04144cd8a12020a1d2c3a501050c7e18f8082864b0c9404144ad8d0e020a24fc68501050cbe197808286f31a54041431585fa0de214ec29d0629047e1a5811e8903068435c421d8c4e17ea10cc21d043111ee5228a5c82271494089418186a20602238ca45152d11462c6877483df11440f7411d8b16047220cc34b13ad08a62c18228821b160c08643c188320f0221fc027087d0536325867c81df0b1407740718f2a053202fc07100bd00be006802e836f06dc59c425184a228520b7c47102dd01b6036872b08620e3a044c2630111095612a8ac6868b0d140214469950e020a233c0cf017e23c201ec03d007e27f43b242d38a5a0b4a01bc1b3006d0f5e1e983d70a8108de131865105222a2a0b3c03b007e07da031c48300c5058e0b181670086341448c41638106059c0b18697046e235c021846714062122233c04302c61a5c11b88d7111a2d1427f422f8c963414117804288af32ec02142c383760b0a214c8c90c3e20ca20dc4cd008509260b787af08521de44348249104a0a3c1318a2709ee106a214c2ff0339109614782f50da509264348779049220f44a182530837225c3198429112509260b787af1522225422c817482df0924237816f10a90f96185897887bb22dc06e8828857b1d5c15e43d981a220a21b2c35b06be0d841b243c9834e2f940668020877b185450983bc815f02bc28c8679140d0efe325828c877b102444c43b186ea157a1bdc31b0366067a19bc0810fd50a8e0d984be851b173c542425b801a20ca0ffc3bd0dd107260a18bc68373254c02141459132)) (q (ReplayFast.packedGroup 6 0x226c14b851909f6126432d896c80ff14942bf828f01a621443b680df00fe105c1aa862d05b20acc07081c3854e0c8203fc57f08ca21443b6807e81bf149414781990396061c16b82b080ff175429288eb043a0d54316865b05b201fc47882b301be2b2c08340ab81a207a43b688510f5213042ec8837015611942bf828f01a601640608c470332303c358800b0e2a1b841c481c303a209441bb830705ba196c4d741c38d561b3c358828f13fa0ac4073814114a61c6c1aa88f1135e226c0d9c35f170102ae3d485d9106e07a43b6885108ca15fc3d484c101a6016442a85d5038602ac0c781b3160201bc060895b10ba0a5c28f81ef0312137456541c38f52056418d40ab88ca07a426085d506ea01ac14780d30eda097410581bb13fa0ac416c80ab10ba105c0f78a72815711f41c680ab075d0166232857f06b6118c06083c1023a06646078709135e1ad402c41578cca197c378402d811a148c06a857f10ca042c0e1848104c60314215815710aa00b4197859505de0fbc27885e902220d24115823105c500b60f48423005a12dc42a85c7122a031407f857f10a2207c167828f06ee032414585250a72106432685eb042d0a2e40f80ff06ea0a2c42e8777071a0d74256817885171db40f489eb08c20c140dd84f109d212f42f4813908b900b62e3857f08de2f84627802d07a5055e04680c5044603542e3857f0902042c204860f0bd2131c25284e90a06055c198828b01320464172807306f61d4a263c40908de147a240c08d10b610b650c80d488572194428876d106e315c14ec6510af227da0e1c865185e1ea42e38a830539042e3f585db0c62278c08540ab81561052085c10b12ce176a085c5db011a035408584c70252070c4c482ab0b0e02d20e1c0d3103e03042e5858710a21db40c8410b8bb6023406a898f0f52042c0e1829d8bb220da0e1c76d0342161c23280d304c60a445058355018221443d481c312b610b4299862d064223ec16d8d0f0382118c1af865b0db21c4c1c487210da20aac42a859310ba28bc5508bd28387161c23280d30eda0684231885504c621445588b2f0a8214ec1af842b0a4e03044f488f10e220e242ab410b8f521974085858708ca034c3b681a1103e03044ad8a0b085a0a3c1f1826310a214cc31685a50bb220dc14e83208217161c23280d30eda068440f80c112b6282c216835f051e0f8c231848104c62144597853b13d2002c47a85270d961bdc0c480e70606070c14b810a8bbb015c53383e087a7245428f8cf907a62f822bcc57901662a0a2edc0d5066e2194428876d057517660b281108ba7034419b43c981aa172c2bf83c88b9b23ac3d845458afe0352046c08d0a8a16de06281048ad304c43d04545811a151404680d50ad21d5450f81048b63068450e456982ea02322a2c175066513861c984e887f31d7450f432d858e0fa20b0c5e901050236046863102c10236046897082c30fe4432408d865a023440f816101aa31040dc43f982c20a8e62180d482c30a8c432863110b62374049c0d1037102360b0808d01261382151c2a30eda287c06a42bb85fe0fe20ecc1d905750a8e06a832d0b8e2a0c151883689e3088c0d982590ea508fe4e3823e898318ec31e810e895f06e446e432d865a1faa1fcc3f9113e06642578c4508cd0fe626085d30cd90cb61968a2b10a21db4209432d865a1faa199c4f10f7d0cb60dc87a9144a21940dc87a90eda03542e3858703420cb412f8ab10cc602f40668cef165e0a8442d85c5019211cc23f8c21071e167c4d883e082c70d6c2c283f88223102c199809881ab04442a2856901aa235c0b188608ad31fec06a88d7022221fc3c78412822315a408880d511ae21fc3c785b110c2003416287bb034a212408bcc9502d6045a2d8c11101aa235c09887fa8ad320bc06a88d7022221fc3c785b10f7608e42b445b190c2044406a88d70262058c3fd4595865e100a088c595022215a406a81148b2b0444430856901aa235c131887f0f1e06743dd859510920a4417a82a9144e2fcc05e80c9074e12dc41783e9058a1fec2d6c1930b472f6c478459590c216260b580f582b603d2088c8610ad2035446b887f0f1e06740b5815b0f76026420588490522194417a89f7050a2fcc05e8bdb019223c4390817f0dae04422c1c16b02b6102c04c4569820a218206ac0d510c1144e2d8855e84bb0a24289411b823605ac12e4457863e115a2aac31f09d10ade06080d3032309e40c840d58c620adc06a88ba87570eac5034545818a1eea286c7b111e2036465644f9813211ee1d284e888f30c7c174411784ba045c04c44618c7a2a72092c12502050fa60ad816b080a155219ac16b01310aee19a82ba86670ccc1f4440b86620b9a1f4c11705d50eae18284e8873b11645c3419581ba232406b88870f2e22640ca8950867f037406b8887055a071c23d8711119225441c589fb1131043602b811c816b02d408641e581a222fa0cdc00d0ffa0b1c0f28279033607cc0dd89c1192e21320fac865113203143df833f109a249c01180bf01a2102423581e5110e1e5c1e888e703ea066460788f1135e143219fc2cb075631f42a2833f07390eae06881f4873b2234173c21f05d107962b9858d0b161ff444c81e5073a1efc17381bb03ba20cc27c88c908f20fcc1d5439d83ca05d443242e78ae6) (ReplayFast.packedGroup 6 0x6ec04381bd11ea07040b881551191021e5808ccd0a522cbc29e85c908320d8c382808709da125468b410183420402096c833064a11bc2ee8833064a1384096858708de108c44c8101195a2c0423d81390a522cbc29e85c906ae10641b1842f0e0a11d438788c90712107209cc587110e1e5c35288f503821afc09c8334838304b4443827716ea185430884010b7226bc2478371166a01e41f6410181ae040416181f683071efc13180c9017a06842c3846f110e1e5c2118ab112560f6c58081c11842060c47841c183820b4c30481f2832b0a442c1884c81bb1efc13180bd0342161c23788870f2e0f8c06481ab11ea037437981950afa0c0a02ec0370c6200b43fe805d1066041e162815b02d6076404c405d81aa00dc318808d042e1efc23781ef005a151405a88870f2e032402e81ed081202f406e81990d4a1b7408389fd0e2e214a083c0db040903763cb8887081211bc58080dd13fa214c23682570f5a2f1c1e882a102861ec206ec40908de036c06e8101023a0f44083835914e1081606e80d9181e080e39c810683db1ff4237889906ea082c4fe81bb050e040c0258343041d017601b863101aa085c3df808d08de03242a280b5110e1e5c211852511d6017402788c903da0664101846d0392215a0f6c39500721024237892b160202f40f589fd03960f4445141eb81ae27b202ec52508de23ac06481eb033202f435286b7040607b4081807d00b9080e06d81ec83d703246238ab1125607ac2e4830306c61c2c37b41ef805a02d401b86310ffa0a1c10b808d01aa07bc101815b02d60cf427c4203850e07bc16288330f7e11bc13188870f2e108c292856d02b605ac04c8247081621345b881ed188e24ac58081eb01be02f40c188a283db03242378199017a305447a88570e6a103c1e8851f135e32c426241eb8192098c6238ab11256037c2e480bd184105c61c9834101060e0c65341558eee0e3424f834081c70e5c0f54037806e079401b8c53006e0354071802d016a0de40f6815500c20c7c23d888c82ab0344414802d06f208ac02440e3805a02d4071814981a21fd2071c2cb06f2117c0b88326806f00dc45f8217011f03343df407b860a0c9c53e8853013601ea01bc0b5005a0de401b81e9042e023c07182d1064a0554270847b04a2016c066880905121582071c37903de056c202408f811a085c07280d5006e00b41bc80e303422ac42dc8673094a023c414857702a9038e06a8587019a0684652805b03d61e92047c02d01aa012401282830bd215545e04037805a02d404680d5042e023c2a28b4d01ca0de4143814903de098c01b87b51052038c338841b09be20242708393060a0c9c53e80730376080c12240e386f21e0c33985b905120c241bb880908ae210c5b8845d0bd20cf42744037829200dc2528b5709be106c06683790eaa007406984e10726016419485030f5e0ec424e403794b203341bc867306120a242dc8755003a0ddc01b87af043a1edc20b80e309ce347c48140e386ee140c27b85e9060a11740718852811f023410b802d016a03545a6856d01ca0a1c11d825509ce28f4143837904aa139c3da81ef0292149433985b905120c2429c880906ae133c0b5808f09120f7445b8415040a0afa11dc56d01ca0a1c11d84a50aee095629283790a0613dc2a7832700e6126a11dc3790ada149433985b905120c242b7853904760d5c066828703de00743d784cf02d6023c2448415040909462698334845717a41d5421d899e2e4c0b1420b81ae03744a888c88313056c19a40b58416062406a810b011a08742c38c4304561efc05a80cd13f108ae2c38c43110e1e5c0d380ff0b9602d415b89f8843b085c0c480d5034e042c016808d0a8a310c2e586e70f2e221c3fe87bf0ab6213408b80c90a7607ec41980bd0a520ddc00583f50dc207444fe41898312082e17d86e701a906463fa800d10510626085854501aa069c131808d0c62085c15781890b9602d44928a4313f226d401580c1019a06420c4c0d5034e042c01685450b96023429d8529124a2c041bc86e719e200845fd802b019a0d7c3d787a100b61d543d383750f4a06242aa820b0f6e12d42c04217833a00b2105c479005907be1a381c382d60c9a08bc2c5022d06b642384710d7d042e63e80d4805b042c3d481ad079200b2085c1ad0c62035401681a7021621443b6808d10b615142e58acd10aa01ac63e8925160214ec1ba835706be0d8429485ff10ba062440f82c903ba083c2068298831303040c441ad805a0354432857f0b96129c0d3850a82c7133c2cb403788ca0d6c1e08b810962058a016c02d006e263a03fc40906ee185c30781d1087a17dc4fe8435086500de066808d01aa21443b6802d021607a43d4807f103e043c20b80d10156215403580e10bb220dc06a81e9098211942bf8525052218b432d835510a21db401b818781a603041548199181e23c44d784b1036500de14880d501a607a426085250c5a0d5416488510eda0b6c06081c302f606640c3894103760d5c61c875300ee00da0acc16502b20262070c2c903ba30e40d6820c8157034c02c407f81a202ac29287a903d21db442884c1051e034c02c85d9106e01fc0608c4703321ac4070841706aa18b444d865b149e1482070c4650afe034c0608c4703321ac438a8c0f0e720e1c2438b9104aa)))) (q (q (q (ReplayFast.packedGroup 6 0x86207cc0f901ce12ba07cc10501cf039c00f817518a5037614380dc81cf007c499408d8022035447886a5013e2bfc13e87d28063002c00880d50a4a17bc475845c803f007c0188cdc80a71c64090403182ea00c400fc01f01aa161c008864b034218dc0f4842304be171c2d889950a7e2c0415084c30922171433d85e909a1007e00f87eb003e0044318808d0ff9007e00f80e700a63372073c175003f007c66e80318b6e0cca00fc0d50afe00442e3864b0cba002c4d38a31094a0bfc07387a90eda315c02e852b068a05b4123828103b6087c00f881f059e00c4239885d17fa0c14189852d091500c6217803106a604643c4401f8cba315c005801f08e6087c0f0832b01fa0bb200fc1dd0cba315c008850f05fe03542bf86370b8e002c00f85e907de16741a0815d0882139c66282bc81cf0044046c64b01aa269c17f810480bb035400886370afe171c325800b0a4a17bc63480f91605014e06a876d10a20aec0dc4037946a00ae2248442804f002c00886530cae2ada010c099043e0bb2005c2a30015003e35f86af0d4a1b7c0e88ce88017002c06a81a7159a003c5738410801f03540d38acd0b96003c4c68cf11562009a007c00f01aa069c566828f0dce30fc010810510c9003e06a81a7159a172c558800f131a33c4013c02110ca05bc3fe400f8a8a03540d385cb002218dc29d8629124a0d64204824f03f62c044f0846b136a0542005c00f0a8a03542e581a7001609e420880cd04520f5c4ff892517c6009c393400b801e002c01580d5034e172c01b805315621b9c67880210ffa29ac426405381aa04a44324037825220ca015c00f00160334199802b05722152015c0cd066600ac085817511ba1fac1ba81dd0846004431b810f041a121403582c908a60fac107838318fe1d7a015c81f02ea0334199400b81aa069c14782a9187e24941ab800b0042226445f847f0309002e06a8545034e172c00886370a7614a4492802b06ee278414789b518fa033406084f500161aac37086cf03a2039a007c00f01aa00444c482790a8a172c22882290be6101c5ee89ff165e2784492803f004e00dc66681d30182251a01bc27901aa2f7401f80370645003e02e80d5001e014c44c87ef104a003453d812880a7003c06a85cb034e2ac4029808d028e04a43fe859b1191023606a85cb0022069c55885450c6e13bc22c89c50ff217cc4ae853b03f6189c21c83810c31014e0298a59019a169a029c0d50a8a069c2e5801108ca14ec294892506c22c044f0808d01fe132c4cb8108801f03540078899006e04a2007c05d01aa00dc09680110c3e0aac06a85cb034e2ac437382f100421ff4464884d00a6003a096c129117d00de06a85cb0a8a0044232808d0556069c06980c1132e00da02ec0110a8a03542e5886510a21db442a81a7156201743f5852f04f20084232808d01a6265c57f8b2f02130304478405d81aa172c0d38ab110ca0dd402e881f03ba263c008854501aa172c4e281090b02217202ec0d50b9600440d38ab10c3e017442e89490bfd048632187d30d4d0406134850681f7157c289858104da141a07bc0d906d903c632b8552817303dc39640b591a214d44bf408d8962175c0d9407d8c6e0a3c0d580c909b5003e1c6847509c6003c07d405d851e035443287a9019a008448040418e321f4a016c94d14d626b40a5827f094202e409040158d861af2008c01501e2017406a8015016a00b404681010a8a0044000c1a1019a171c12f8cef1602030c48a84b70082000455e8418802301f4192858316d211bc3f487690186056c0b5818f01320b341f3801080fb00f42c1807c8203023400a805d01aa15fc2e38a17122a04040d08c0d04be2c0406180c9096e106401f83e08203023400a80d5005a02d402e8b690202056c0b5833d013204b416281398b061fa2096c0c3031e03fc168807d097e087c08fc12f05d9030e2e389150afe0324138407d84c611bc2e389150afe278450b8b69103a312c1bb80c904e20664061807d02862d9415383d5178e10fc25c40c388ba047c2078be30186040a08fc3f5035904063ae82c50079038e0d0858701c5017600a808d01aa30bc02e40f1811a03b661780d480bb023400a802d016a035410b87ab0eaa0174043c5830f4d01fe18f845705d2089400e405d85ea0a7201bca430a76186c5a988cc802b00b404680d5006e18c402e8015018a07a43df8061063e01fc41982c70582135203fc1a10b0e2c04030879708460f8c14180cf017e04ac3d6889900fe232422c88e5023e0554489407f92a203b43bb80f1099e0484175401580ba031401680b5006e18c43fe828700ba035413188870f2e02343df800d10660a3c043818f035206642a2801501ba22642358409017e303c35287470d961b7408080e700fe23944d7410183a208cc1254015806e18c4046802d001a20cc16580b5050e017410381f503760da4241801481bb0dd45bf4087805a017406a80b5124e2fc4205888c80bb035401b863104c602d4016808d042e1efc02e81e9034202f406e8833064a06540648183025a021c1ca83e1157a167c0dd825a810f06842c382631602032441980bd08de221c3cb8423020232b404381f302aa04e42948b2f0a7a18341e8841882ab101c150851e827306845808c2111e2303430683d0810f226444387970846) (ReplayFast.packedGroup 6 0xc3c180010cba005401d402780b2000c00780d5000e161c01d87830556002c2dc804d007e210a003c05900061e0c00f80110c6e035400782ab0002002c3fa857f0122210c58881b5004e149455585ef014234541ef845d135e1b7c2108007039d009e000801100b2000c00787f50122210c31b801f036a2c443c1805d001e000c02c87f503ba00040088091108618dc06a803b003e11bc2bf81b51622002c162878300621bac41f83b5004d017606a85c9004f009c0bb404d81aa16ec2e480110c6e007c23781b51622195c03b871919a2124c05a404797c6019a018c09b17c61e640924027803e004431b83050f320ce407c400f8002197401d8059003e004406a863708de003c2c380030f0620a405e81a1035601f460a8cad0486011c39a82a1055a0ce4262401583420052007c03b003e004406a80590afe000c3c1882902760324013803106ee003c5528c911275003e02c80031052003c013c03b01aa01640088637003e0a3c06487830b7217242dd80271086195c468897f01b221d2013c00b007d003e00880d50076007c000857f007a19740058015031e009c09d8031001d009e3f3828701562072007c0d5035206640088637003e11bc2bf800b02760ddc007845d017a103c352851d0dba19e4557401581aa002c5f2853b01920c0c05e85291645000e31880018076007c00880d508de00043cb804d038a007c06a804d0b0e00ec000805d08de00440d0800304861e5c31b82ab004e005432a84eb07be13b466085170b5e02d431386070a75009e06a858700b222fc00f846f00220f5c28b839d09ce23243bb889900ae0d641d04015803e0354026858700760004005805908de00440d08003048602f43cb8637004e1dec06185270a7616e42d0867d170a00fc4268d15061a0052013c0d50c4a009c47d40c3803e03542c3846f0022090c3cb8059117e18dc3bd85190f62139c2778b75119219f43bb824d15a62262001c00100ba0134008801f00761e5c15580030caa13ac58180c280070354008801f0342161c15080bd08de0164262872f0e62149c32986cd0a7616843fc8b8509e6000c46540c381aa004400f803b0002002c02e8059009a06842c382a1017a1e5c2378637055619542758493198202d4426803f0b722cbc60680c9178e308205ac0d5017a007c0088b1110e203243528076809b004400f80010016039c02e40018076007c06a80b50b0e0002001c003009a03a2059c0d50022007c29286370ada2d1c32584a9016619a408982948167007c25b84a90022192c02c80d50b82055c33286d90166080205ac05d018602d43ae40c3823e00ea05ac011003e002c0a3405d8076007c00880d50c6e11bc02e80c30f2e20cc06480b50b0e068405e807d195a0cfc02340b58076035406188330022007c064861f0f2e18dc3fe80b50a4a15b402180df0242213206fc0d50a4a016400f8011061625fc07880df067203da090c00b050e035416f849b043e062205ac03b01aa030c4198011003e032430f88c90f2e11bc31b80590252213432b830b027a2a944bf88d1016a0ce411980d701b2139c44c893b089a1614294817d070614ec4658173024104a600585888243168436c40b7816e2aea061c0110c9600ec00f80d5007a030a08fc0d50022007c32580c3934e0a9c061405d8076016445f801f0022192c3c1846f0c6e03542bf85c7134e0dfc02dc0c9052900fe0ad816b080a0c7404c821f023e090201dc03b00b604b400581210077016401d819d0c621ed201dc03f033a1d543df803b00b900fe01f812900b7067402d4129807e04a40964147858a04541f4412d8f7e00443aa800b01aa094c2c487a68253002c090c01f00220454196403f807e18c402c811d833a1ed2033c01f081211ac06a839f023a0e2c1ac8640807f00f401d8263033a1efc3d287a10022007c30f87b701aa00fc3d7858500a711ac008864b003e03542e3840906fe0ddc14281c900ce183a01fc37502b605ac4708580807703542c38053007600fc67a4053833a1efc008863701aa1e9402c87b50b0e03540d080110c96171c029844f0b89014e008864b003e03542e384d916020a141bf87df15aa014a08cc19d0f49039e08a87fd058a0fa2070c24500e603d202cc0cd00b102ae12e84ab02362bca03bc6dd0d7e014413e8a2080df06fc00f80d510be23d44d787de80b3034402c82ab0022035400f800b00de132c03b88510fd61ea408780ab146e215406b80e7106e028407040e785922b240ac407780b2039c0ce85a680df03542bf81a101a6030429f8167028e048202cc1190022035400f857f0846002c094803d025a21443f587a9103e187c069885d00b221540d7806b06ea11f41c6806f07d613f405a83ad00ee2b3c1fd8836825b004431b803d025a195c5958147803e119406a857f0022265c32b86370182034c0a38b0114160d9411a412d807a04b40a3819d0f55051e15282a70182004431b80d5003e11942bf8997181e061c4d785270ca6109c5b9412d81a603040904129802218dc06a801f08ca15fc0d080d3007a14fc5808997018208d4090835f0cae2c3c4784121803e119400880d50afe14fc4cb8b0101ce002c11a835f0e420f1c149411981ce1efc073819d10c903e604d85c281cf10b400fc01f01f2039c082885a821704643ad410983fe)) (q (ReplayFast.packedGroup 6 0x2a54055c03d1052109442140a3800a2d04682803e8037001407182870242037a00cc01900de038c14380df00ba08f40078353044a006a00ac015013f001447480999a0a067202fc2270852327417a822f0ae100de0548036808f10c431b800501ce29bc01e8035117e20cc3fe8899109a119455281c9061623444e48657037e027c35440358c6e00f453780050c960a1401a85bd008e0bd42128c9d1051011e01e8005108620743f4883d08ca072426c809c806f001404882870596037c055837c802b005425280370b7228c4021c7bf000a2cfa01bc005024a00540028043006e02b40238b3e806f001431b804314de00541e681010226123401b838301ce011c45f87bf106621343fe88990196320c2804047894a04cc4a188428087001400a8127007d009e071828701c100561e683c300860d340218005002a16e405680c5023600d4214402182d6056c18e8020802b010c2dc8005002a009c246811f006b192c4c58a8518b9009e03b80fa802b010c1e68005002a009c02384ff01f6141c2468179053200d4202809900be078c051819e80bf14ac02f83cb1046128c22080ba808700140218125807a0abc0368b40823f20cc1f2884c80db26dc07687b480870f3403680ad023e031408d815b080a1424251812f048a154412081e300860a6208fc3cd000a0244071828701be091411e803318a6046c4e382610746014a036c005079a0404168811f0226123408a8035080a0d1c2d5833b04d6010c03640358a0a00d4223412180660912089c0770abe019c1368112823f001408d80c79a0a22fc06387be822701dc283855e82030f34002809101c60a1c06f8245047a00cc080855e81f31fa43b480f8811b076c04640ff8062013459a40f99072104a075c29105e616cc07540f7822a341419640f198a214ba056c0ad0f4903b617e8bf303ad030e1428bdb039a008c06140e988d60922073c58d076d01b61378298800301b400040e388aa0002054c0a90001000e00184c881bf10ec00040dd8362000206cc1690001035e1dc800081ab000c1b340cf80061a82061c00313b902d60018136816716a400040ab92fa0002050c3f1000102461c88000811b187400040818e56000203ec567000101de1b7800080df15740004067879e0002031c3fd000101860ea800080bb06dc000405b87fe000202cc5630001014e1d48000809b0be400040478a960002021c547000100ee1b9800080630bdc00040278a92000200fc54d000100562a18000802318bc000400f86d60002005c599000100262f685bd0c1d001e1c58713040500163198000800714c4000c00300b221cc008801f0002341431888868007000402c800b01aa001c001885b000a20a401d8190800b01640018783000e03fc00f80110c6e0354000861f000a15b40718aab0bde06bc0e583df17ae16ec2e48466800b01640018007051e004400f861f116e1e0c31b80d50002002c2a2800f000a068447d84d91602033c05f812b004e224c23e838d0012146c203840f043606fc42f808d06260ce2004c01f0022139c27584f3088a01bc1f9400580060164008801f0c3e22dc00387f50012224c235801f00b2000c00380110c3e22dc3fa80091126102406a85450f0600040e48c25000a26bc389838b073614dc6138c468013016442d800b08fa01ac06e838d06ea0faa001c0030012001c00f801101aa0004005800d002a00c428a806117e202843fb403b8a2a0182018c0110c6e000406a8431152201840a74015800e1354004c00301aa000400481a1007a227c62480010012035401e81a1113e018400380ff01c60f8c01386310022007c30f88c9002a2262013c00102561eb400f4015803e00444a884e30eee035c2508ccf10a5002600386310011003e0088637051e000400582f3074e249a004c001003e00440048d051065002600f801101aa000400580090ada34143fe8043050e0bcc4268115119d002600080d500120fe43fe40098022007c30f80010012341446440098016007c008800101aa018c00485851a0a010c179815e8013000400f80111a0a2262003c001000e314a002c01f0812004430f800b0c1e001414f40078c62007c0088001000e34143df4007818a0002001c00319b900162f680468007007c07680018002214402c800110b618c400280110002219432580030556007c0408007001231b4087400980221ea40598a30800f000400f833701020044432864b00060aac0ee8007021e10c427787f90bd21672003c001003e1db4002801110ca03543d48a310952262c2a2805a80070164000885b0c62001406a80070ada14940008865003e004402c885b000628c43d4881f0c3e217429c8477126d001e00080810002219400f80110c6e016442d80070f521fac3b6881f0a8a187c42e806300a62152003c00100062192002c0010269000e01e811e8003016400088730c6200041a580d5110e001400182150fd9000e0008003022e08dc41c40058002221c00180d507760ecc1a8834b001200143b8834f0022345441c8a6b0fda161c0d089128007004432580011042004431b8351069e163a000c03b00b2007c00880d508de000c3c18007038a004431b803b01aa007c003858700b2000c3c1800f0556009c59787df00022c440da89cf0d5e068c3c94001804e0354003858700b2) (ReplayFast.packedGroup 6 0x21cc41487f508d6281c02480af0cf20c4c18885f5095212dc64487b08077001445f88db117e34144398021015500ae68281f48043038c0c48021025e12fa005c011007605d4005802a802b0b04000400b8076002c00a800b008e0e54021800507b20004315805105fe00040e3857b097625ec335804b056a188422c8559086e1462021c00b000a05240058043007501460688226808f00ac01d8005000218e4005804701e610c41ca81491a0a0bfc025c0010c7215ec50184bb0cd625ec31083d90002071c4dc82b50ab20e640a08387062e1c0438a40478016010e25d8301015100ae015800a80770014629800b8016041201bc0050fe9002e0ce800a80272704421400b802600ec00540198002119431c84b318962d4c5ab8943103a1e9c01787e8802700640058037022e004c0474037803200dc00540138966004a01bc08f08ca108c2598b57007a01b200ec141108d0066005811b007e00c402680cd0039002e00288bf0f6a1e0c43980ed003200dc4218c5d13ee250c5418bf3017a063c01484b70b72002c2d687f48017002c14382c500ba018411e8c5504121d6c13288b0806f001400c88bf0f6a1e0c43980ed00670c642b280528033000431c88bf0f6a1e0c43980ed10520a3c00c884318ba298c3288943004a2dc45f980bd005212dc06783f7039605fc45c89fd016e0b8200cc8290f0621cc45f80e50f6a03b416a802f00321fd2017c0010c7215ec06481ab038e0124503812319d208cc0a083f50d4a23d402886fb03f21ee42fa831680330004005828701c613fc07a822303ce01a2009c2fd09ca19b433587ed0eba1e8405e80c904cd002600089ad01fa062a000c0110001001e61b87ee8003001c0048001002603c400380090002004c19b4001800201ac0594015801a00ca009c00909aa001a007c05b0025002600d8043003e001c004800f020a0014157801900da00540668754803300642598943005d0066002801911261fd42c18c5d17e600da007c00700120c94007810501de001425982af128600bc03684e50eb900be2c18a46801f041400280ef0fea098c3da8783001e210c62e82910ca22fcc0e6809517b6032405a400f8aca003a004c009003f00146294009800a25c40828005018e002200cc1dd0122020401782c5071e218c050804a8013002402380090c6e001400c8007117e00d432582c501ad002600c801f0032001c18c8009000a21cc3c188bf00da014e2018809006200fa004c019000e15940048047808e023a025c059014d011e3258a5705ea291a004c00700321594247800510e61e0c45f88430f6a00240d281dd058a038c143806280772a540474035917e31745f98008803f023c3258a5705fa08ba007c077000a21cc3c188bf00da100c404800f0062016c00f80dd02160baa004c8730f0622fc3fa88430f6a317414882a9144e00a40c980bd096e168a003c0110012001c019802b800a0792003c02b0012001c068800510b600d44f8402b8012001401581e50067001406888730f06104c3fa402b800a00240f28005001224cc0048aa711b60a1c0718091000a20a462982cb00c608440dd81db00ca2a9404588428013001c0dc8005001225c200dc00512e1002608280078022001c002876d10a2216c00488650ba626dc259809101c603444a18837022208c40b280a51305001e0088005000e20a406880cd0231001e0038005027e22fa003c0090036001c23284b301a22d5c01980d10966250c232803d136e030403b802b01a6033403d819d0f4e088c12c877300b601fa015c19d1695001e0048005003621cc3c187f5082600ac4498007023a11ac02b8bf6800f00143c188730826001c08e4037800a1e0c439884318ba19440614007881211ac02b8abd16ca001a015c01b000a1fd4131878310e6104c015819d01c900ae03b80050fea1e0c439841302621634015811d000a22dc439828f01920f742308cad037609841c1845b11da050c20f885e805700143fa878310e610c4037806702f6088c0dd884318ba27f44e48089012a2f6c5f980db0a22143200dc005001200d400d802b1051006e004801b005600d61d2808c8067067406687ad0f5d00ae06881888037001445f8005051e1e0c4398263001200ac45b845900360bf44f98bf300520c5414d896103760e0c03e401b812200140198893071e006c0bc85b90bd218d2019c287000a02a43da83dd056a06ec029804b020500ae002878310e600ac11c85cf0f6a09cc0ce402b851e001401585b90062013440484cf0066224c2c584091506183c42185e9063e020a019c0671342058a015c0e3050e024400280df003608f40fe855f00ce00ec13283930eb608b418f8074801300440048019800a216c43288510eda174c3258c9d136e2a9c0718a8518ae16e406687a902b201c41734009813e00140048b41000a192c146801590e61e0c0364009802a0014056805f014600540048019005610c400280e7006622fc2328997008d00ce31b8a6f000a02ac2328997006900ae002809101c60a1c16580df006e082401983c5047d006623e838d005500260518431002a001400c88e9003618dc002864b045e21cc3c1882911261fd4074859106fe0a140e4840909b2002404e40a3802a001405180ad8b7200c402680ff146212cc40440a3800a028c5a0863714de))) (q (q (ReplayFast.packedGroup 5 0x26c0884021801600840ce800108d610240fa84bb0a3d0086005889900422d140ce40218016038c143819d14060bfc25d883d0cda16e401540198002004c0058889007a15d40108027081200bc0628035003100be00087a50f422ccc00ec1c7004a048c5038055003900660008573007a002c2ba8021004e0064419856b0ffa17c40e38123019206ac2da40198002002c2ba803d00620c7c00c803f005e00ec3f440318002102401e800b0082112c5e8882b0062006401fc005105100c60008573007e16e4018804d0c1e012c57940418002002c2ba802f007604e2013c00b11321ebc412802f0fdd0086000800b0ae615d401e80270042010c2048085006a1efc3d282fd0b9e02545ed8bf303f607243d840358002002c2ba803d007203b44198041109a0c7c01a4041800203b42b98639009e23241478409010a0bc45b882a90046065c42b81eb08d900d6000800b0ae615d40278409010a2f1c1e884e7028613ec041873b0bd21b0c13d83bc804f00040fa84bb0f5a00d2010c001001615d402080210f7e009c2dc8a83010d009e14380e3047a084c02380270f4d011e3df830f0ca22f6c530886f12da008c058818c8043070c0008409050e038c00585730aea00f40108833009e232402385b901fe183c025c4cf02c1011e0008245047a01cc03c854f0106133c26682211669008600081e9001615d401e804700422e8440e828505ea27dc0668bdb17e602f4437802301aa06040a988ca808f0004204828701c607a400585730aea00ec027804b108a011c0008245047a01cc03c854f0106133c26682211581012e00084090ae6009c023c5b90c1e17a42348bc6808307a401e800b11321ebc412803b004220f201dc001051e0bd432889f7019a2a0c04a8bdb17e602f443780c909ae06040e58461119500d606287ae806703143d0402f80020094017402b847a087c446401380220004009863f001600cc2f78573136600ac1df87971132066c02088328057000431f85ef0ae626cc08a8033001600d43cb8899028a102430a802b0ad61ff41968a91166609f4075884c8057002c015819c806b0264019c013006628a404740338026023c259822f14a9004e00880010076002c0238005117e224c3fa8033058e077c45b8a91002603da019c047000a22fc68288730f0600ec03680330069011e000800b0076003444482c50c7e17bc2b9811513660f7c01583e900860ef42048bd704ea09ec5be85cf0ba216fc56a872f186d00ae0158000808722643d788690ef203b2020c0010c7e17bc1ef840917ae185404285d10b7e09ec020887a80770044000803b001600f400288bf1126) (ReplayFast.packedGroup 4 0x1db44288c670bde0dfc087814d0ef60c444ab4009800a000c2e94005800a000c42d40078036000e0018175003e0414001c0110002001c0058039001a0024163819d001e11ac2ba8015000215cc235840916fa004c3fe884d124e034405f8029032622fc3848c330e0a23241c2815317a2000c0f88b3c8027280c07c400f80162264434877908261fba004c001001a002c4448575001200cc06287bf0eaa104a004c001001622242ba800d002e001c0098009001e00642b487be803300042b9840916fa282407687fc801f00040048409001615d4007801d00321efc18780470f4227dc04a8bdb17e6073459981088033033401b80d905ea006200ec001001600e43f487a7157a0e14422805703d6040a00cc10d012a0062007c3ef03110026000800b0aea22643d787790fde010c004883d05ea02545ed8bf3017a073406488f080130004192800b0aca062c20184970012003c05c401997b62fcc01180d4801b0004003801300160034162801903ea00b45018c288033001c0098106800f0044009800b0032008401e802508d600740ce80010aea00f42b982ff0976104c04a8bdb17e6280400380970fce18840a185cc803b0004419856b0ffa17c400e8000804b0004005889910d220943f78131082601240128123140e17c441e8141108e)) (q (ReplayFast.packedGroup 1 0x21444328001136e0012000c001000e024c002400180060014003886503d212cc4a18837000203442ec4001800a0004003800310ca119431c80450966) (ReplayFast.packedGroup 0 0x80110011000600880030eda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477327 : (runProg 6 (evenMask 217) (s2477327,get4 s2477327 0) p2477327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h10 h26 h28 h32 h56 h58 h60 h64 h80 h94 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u16 := (R u80 Z758 80)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2477327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1009,Z2011,(R Z2853 u120 120)⟩,⟨⟨(R u7 Z314 7),Z4092,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1209,Z2262,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u10 Z548 10),Z1520,Z2415,Z3612⟩,⟨(R u1 Z821 1),Z1763,(R u56 Z2659 56),Z3920⟩⟩,⟨⟨⟨Z35,Z4036,Z35,Z35⟩,Z1053,Z2086,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z344 7),Z4117,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u26 Z1293 26),(R u101 Z2317 101),Z3317⟩,⟨(R Z647 u69 69),Z1584,Z2463,Z3670⟩,⟨(R u26 Z879 26),(R Z1844 u164 164),(R u37 Z2703 37),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1126 u94 94),Z2214,(R u57 Z3011 57)⟩,⟨⟨(R u26 (R u10 Z450 10) 26),Z4139,(R u26 (R u10 Z450 10) 26),(R u26 (R u10 Z450 10) 26)⟩,(R Z1392 u123 123),Z2349,Z3385⟩,⟨(R u7 Z722 7),(R u80 Z1649 80),(R (R Z2567 u58 58) u178 178),Z3811⟩,⟨Z921,(R u101 Z1890 101),Z2758,Z3959⟩⟩,⟨⟨⟨Z181,(R Z4073 u32 32),Z181,Z181⟩,(R u71 Z1163 71),(R u60 Z2233 60),Z3167⟩,⟨Z509,(R Z1472 u157 157),Z2376,Z3505⟩,⟨(R u80 Z791 80),Z1732,(R Z2643 u113 113),Z3901⟩,⟨Z961,(R u101 Z1933 101),Z2798,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1018,(R u56 Z2028 56),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z319 71),Z4100,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1220,(R Z2272 u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u80 Z590 80),Z1565,Z2427,Z3635⟩,⟨(R u65 Z843 65),Z1788,Z2663,Z3924⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4041,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1072 u69 69),(R u10 Z2130 10),(R u57 Z2927 57)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4121,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),Z2332,Z3322⟩,⟨(R u10 Z659 10),Z1589,(R u57 Z2497 57),Z3701⟩,⟨(R u26 Z884 26),Z1866,(R u37 Z2712 37),(R Z3945 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1132 7),(R (R Z2220 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨(R u26 (R u10 Z454 10) 26),Z4145,(R u26 (R u10 Z454 10) 26),(R u26 (R u10 Z454 10) 26)⟩,Z1428,Z2361,Z3415⟩,⟨(R u80 (R u71 Z733 71) 80),Z1659,(R u122 Z2584 122),Z3823⟩,⟨Z928,(R u101 Z1896 101),(R u56 Z2765 56),Z3964⟩⟩,⟨⟨⟨Z186,Z4079,Z186,Z186⟩,(R u71 Z1171 71),(R u60 Z2239 60),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z519,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2383,Z3524⟩,⟨(R u80 Z797 80),Z1749,Z2647,Z3907⟩,⟨Z970,(R u101 Z1939 101),Z2806,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,Z2033,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2278 37),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z621 u5 5),Z1571,Z2435,Z3644⟩,⟨Z865,Z1814,(R u60 Z2667 60),Z3928⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,Z2170,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u10 (R u1 Z392 1) 10),Z4129,(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,(R (R Z1363 u28 28) u155 155),Z2340,Z3327⟩,⟨(R u80 Z682 80),Z1594,Z2541,Z3745⟩,⟨Z897,(R u37 Z1873 37),(R u101 Z2729 101),Z3949⟩⟩,⟨⟨⟨Z158,(R Z4065 u32 32),Z158,Z158⟩,(R u7 Z1141 7),Z2224,(R u57 Z3112 57)⟩,⟨⟨(R u26 (R u10 Z459 10) 26),Z4151,(R u26 (R u10 Z459 10) 26),(R u26 (R u10 Z459 10) 26)⟩,(R (R Z1444 u90 90) u124 124),Z2367,Z3430⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1678 1) 37),Z2606,Z3866⟩,⟨Z940,Z1905,(R u56 Z2769 56),Z3968⟩⟩,⟨⟨⟨Z285,Z4084,Z285,Z285⟩,Z1177,(R u60 Z2243 60),(R u122 Z3201 122)⟩,⟨Z526,(R u26 Z1505 26),Z2389,Z3598⟩,⟨(R u80 Z801 80),Z1753,Z2651,Z3911⟩,⟨Z982,(R u37 (R u7 Z1962 7) 37),(R u56 Z2813 56),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1046 u5 5),(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4112,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3306⟩,⟨Z631,Z1580,(R (R (R Z2458 u16 16) u64 64) u176 176),Z3663⟩,⟨(R u26 Z873 26),Z1831,Z2689,Z3936⟩⟩,⟨⟨⟨Z88,Z4051,Z88,Z88⟩,Z1121,(R Z2191 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u65 Z424 65),Z4133,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1388 u89 89),Z2344,Z3353⟩,⟨Z705,Z1604,(R (R Z2562 u58 58) u178 178),Z3753⟩,⟨Z909,(R u37 Z1880 37),Z2753,Z3953⟩⟩,⟨⟨⟨Z162,(R Z4069 u32 32),Z162,Z162⟩,(R u7 Z1148 7),(R u60 Z2229 60),(R u57 Z3123 57)⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,Z1451,Z2372,Z3488⟩,⟨(R u80 Z785 80),Z1724,(R Z2618 u179 179),Z3897⟩,⟨Z948,(R u37 Z1910 37),Z2773,Z3972⟩⟩,⟨⟨⟨Z293,Z4088,Z293,Z293⟩,(R u56 Z1195 56),Z2254,Z3231⟩,⟨Z538,Z1510,Z2404,Z3604⟩,⟨(R u80 Z808 80),Z1757,(R u60 Z2655 60),Z3915⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),Z2843,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4001,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1011,Z2022,(R Z2855 u120 120)⟩,⟨⟨(R u7 Z315 7),Z4093,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1210,Z2264,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z571 u16 16) u28 28) u140 140),(R Z1524 u32 32),Z2420,Z3613⟩,⟨(R u1 Z823 1),Z1765,(R u56 Z2660 56),Z3921⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4037,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1054,Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4118,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u26 (R u10 Z1294 10) 26),(R (R Z2325 u105 105) u125 125),Z3318⟩,⟨(R Z649 u69 69),Z1585,Z2482,Z3690⟩,⟨Z880,Z1848,(R u37 Z2706 37),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1127 u94 94),(R (R Z2217 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨⟨(R u10 Z451 10),Z4140,(R u10 Z451 10),(R u10 Z451 10)⟩,(R (R Z1393 u89 89) u123 123),Z2351,Z3386⟩,⟨(R u7 Z723 7),(R u80 Z1651 80),(R u122 Z2578 122),Z3817⟩,⟨Z922,(R u101 Z1891 101),Z2760,Z3960⟩⟩,⟨⟨⟨Z182,(R Z4074 u32 32),Z182,Z182⟩,(R u71 Z1165 71),Z2234,Z3168⟩,⟨Z512,(R Z1473 u157 157),Z2378,Z3506⟩,⟨(R u80 Z794 80),Z1734,(R (R Z2644 u113 113) u123 123),Z3902⟩,⟨Z964,(R u101 Z1936 101),Z2799,Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4005,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,Z2029,(R u56 Z2869 56)⟩,⟨⟨(R u71 Z320 71),Z4101,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,(R Z2274 u124 124),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z596 u74 74),Z1566,Z2430,Z3639⟩,⟨(R u65 Z849 65),Z1791,(R u60 (R u56 Z2664 56) 60),Z3925⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4042,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1074 u69 69),(R u10 Z2135 10),(R u57 Z2928 57)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4122,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,Z1341,Z2333,Z3323⟩,⟨(R u10 Z671 10),Z1590,(R u57 Z2499 57),Z3703⟩,⟨Z887,Z1867,(R u37 Z2714 37),Z3946⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u7 Z1135 7),(R Z2221 u123 123),(R u57 Z3106 57)⟩,⟨⟨(R u10 Z455 10),Z4146,(R u10 Z455 10),(R u10 Z455 10)⟩,Z1437,Z2362,Z3424⟩,⟨(R u80 (R u71 Z736 71) 80),(R u37 (R u1 Z1666 1) 37),(R u122 Z2585 122),Z3824⟩,⟨Z932,(R u101 Z1898 101),(R u56 Z2766 56),(R Z3965 u32 32)⟩⟩,⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u71 Z1172 71),(R u60 Z2240 60),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z522,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2385,Z3545⟩,⟨(R u80 Z798 80),Z1750,(R u56 Z2648 56),Z3908⟩,⟨Z971,(R u101 Z1941 101),(R u56 Z2807 56),(R Z3984 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,Z2055,(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2281 37),Z3293⟩,⟨(R Z625 u5 5),Z1572,Z2436,Z3645⟩,⟨(R u26 Z866 26),Z1817,Z2676,Z3929⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1089,Z2181,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u10 (R u1 Z396 1) 10),Z4130,(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,(R (R Z1364 u28 28) u155 155),Z2341,Z3328⟩,⟨Z687,Z1595,Z2547,Z3746⟩,⟨Z902,(R u37 Z1874 37),(R u101 Z2736 101),Z3950⟩⟩,⟨⟨⟨Z159,(R Z4066 u32 32),Z159,Z159⟩,(R u7 Z1143 7),(R u60 Z2226 60),(R u57 Z3116 57)⟩,⟨⟨(R u26 (R u10 Z460 10) 26),Z4152,(R u26 (R u10 Z460 10) 26),(R u26 (R u10 Z460 10) 26)⟩,(R (R Z1446 u90 90) u124 124),Z2368,Z3443⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1692 65) 101),Z2613,Z3868⟩,⟨Z943,(R u37 Z1906 37),Z2770,Z3969⟩⟩,⟨⟨⟨Z287,Z4085,Z287,Z287⟩,Z1182,Z2250,(R (R Z3208 u94 94) u125 125)⟩,⟨Z529,(R u26 Z1506 26),Z2392,Z3601⟩,⟨(R u80 Z802 80),Z1754,(R u60 (R u56 Z2652 56) 60),Z3912⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u56 Z2815 56),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4016,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1047 u5 5),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨Z334,Z4114,Z334,Z334⟩,(R u57 Z1251 57),(R Z2299 u173 173),(R (R Z3311 u120 120) u124 124)⟩,⟨Z635,Z1581,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3665⟩,⟨(R u26 Z875 26),(R Z1839 u164 164),(R (R Z2694 u120 120) u124 124),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1123 u94 94),(R Z2193 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4134,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,(R (R Z1389 u89 89) u123 123),Z2345,Z3359⟩,⟨(R u7 Z716 7),Z1605,(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨Z917,(R u37 Z1882 37),(R u56 Z2754 56),Z3954⟩⟩,⟨⟨⟨Z163,(R Z4070 u32 32),Z163,Z163⟩,(R u7 Z1149 7),Z2230,(R u57 Z3124 57)⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,Z1456,Z2373,Z3491⟩,⟨(R u80 Z787 80),Z1726,(R Z2619 u179 179),Z3898⟩,⟨Z950,(R u37 Z1911 37),Z2778,Z3973⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4089,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u56 Z1198 56),Z2256,(R (R Z3232 u64 64) u191 191)⟩,⟨Z540,(R u26 Z1517 26),Z2408,Z3608⟩,⟨Z811,Z1758,(R u60 Z2656 60),Z3916⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),Z2845,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1016,(R u56 Z2023 56),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1213,Z2267,Z3245⟩,⟨(R u80 Z577 80),Z1553,Z2421,Z3632⟩,⟨(R u1 Z827 1),Z1773,(R u60 Z2661 60),Z3922⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,(R u10 Z2124 10),(R u57 Z2925 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4119,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R u26 (R u10 Z1296 10) 26),Z2329,Z3319⟩,⟨(R Z651 u69 69),Z1586,(R u57 Z2490 57),Z3691⟩,⟨(R u26 Z881 26),Z1852,(R u37 Z2708 37),Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1128 u94 94),(R Z2218 u105 105),(R u57 Z3013 57)⟩,⟨⟨(R u26 (R u10 Z452 10) 26),Z4141,(R u26 (R u10 Z452 10) 26),(R u26 (R u10 Z452 10) 26)⟩,Z1425,Z2354,Z3390⟩,⟨(R u7 Z725 7),(R u80 Z1652 80),Z2579,Z3820⟩,⟨Z924,(R u101 Z1892 101),Z2762,Z3961⟩⟩,⟨⟨⟨Z184,(R Z4077 u32 32),Z184,Z184⟩,(R u71 Z1167 71),(R u60 Z2235 60),Z3178⟩,⟨Z514,Z1487,Z2381,Z3519⟩,⟨(R u80 Z795 80),Z1735,(R Z2645 u123 123),Z3905⟩,⟨Z966,(R u101 Z1937 101),(R Z2800 u120 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u56 Z2030 56),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z321 71),Z4102,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,(R Z2275 u124 124),(R (R Z3260 u123 123) u125 125)⟩,⟨Z599,Z1568,Z2432,Z3641⟩,⟨(R (R Z859 u89 89) u113 113),Z1799,(R u60 (R u56 Z2665 56) 60),Z3926⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1075 u69 69),(R (R Z2138 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z387,Z4123,Z387,Z387⟩,Z1358,Z2335,Z3324⟩,⟨(R (R Z676 u16 16) u142 142),Z1591,(R u57 Z2503 57),Z3706⟩,⟨Z891,Z1868,(R u37 Z2716 37),Z3947⟩⟩,⟨⟨⟨Z155,Z4063,Z155,Z155⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨(R u26 (R u10 Z456 10) 26),Z4147,(R u26 (R u10 Z456 10) 26),(R u26 (R u10 Z456 10) 26)⟩,(R (R Z1442 u90 90) u124 124),Z2365,Z3425⟩,⟨(R u80 (R u71 Z739 71) 80),(R u37 (R u1 Z1672 1) 37),(R Z2590 u113 113),Z3825⟩,⟨Z935,(R u101 Z1901 101),(R u56 Z2767 56),Z3966⟩⟩,⟨⟨⟨Z189,Z4082,Z189,Z189⟩,(R u71 Z1174 71),Z2241,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z523,(R (R Z1497 u94 94) u125 125),Z2386,Z3546⟩,⟨(R u80 Z799 80),Z1751,(R u60 Z2649 60),(R Z3909 u32 32)⟩,⟨Z973,Z1957,(R u56 Z2808 56),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,(R Z2061 u120 120),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),Z4106,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2284 37),Z3294⟩,⟨Z626,(R Z1574 u32 32),Z2437,Z3651⟩,⟨Z868,Z1818,Z2677,Z3930⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4049,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1091,Z2185,(R (R u122 (R Z2998 u90 90) 122) u124 124)⟩,⟨⟨(R u1 Z398 1),Z4131,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1365 u28 28) u155 155),Z2342,Z3351⟩,⟨(R u80 Z693 80),Z1597,Z2548,Z3749⟩,⟨Z903,(R u37 Z1875 37),(R u101 Z2742 101),Z3951⟩⟩,⟨⟨⟨Z160,(R Z4067 u32 32),Z160,Z160⟩,(R u7 Z1145 7),Z2227,(R u57 Z3117 57)⟩,⟨⟨(R u10 Z462 10),Z4153,(R u10 Z462 10),(R u10 Z462 10)⟩,Z1447,Z2370,Z3445⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),(R Z2615 u179 179),Z3895⟩,⟨Z945,(R u37 Z1907 37),Z2771,Z3970⟩⟩,⟨⟨⟨Z289,Z4086,Z289,Z289⟩,(R u56 Z1186 56),Z2251,Z3211⟩,⟨Z531,(R u26 Z1507 26),Z2394,Z3602⟩,⟨(R u80 Z803 80),Z1755,(R u56 Z2653 56),Z3913⟩,⟨(R Z993 u148 148),(R u37 (R u7 Z1973 7) 37),Z2817,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),Z4115,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1253 57),(R u101 Z2304 101),(R (R Z3312 u120 120) u124 124)⟩,⟨Z637,Z1582,(R (R (R Z2460 u16 16) u64 64) u176 176),Z3666⟩,⟨Z877,(R Z1842 u164 164),(R (R Z2698 u120 120) u124 124),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4053,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1124 u94 94),(R Z2194 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u26 (R u10 Z443 10) 26),Z4135,(R u26 (R u10 Z443 10) 26),(R u26 (R u10 Z443 10) 26)⟩,(R (R Z1390 u89 89) u123 123),Z2346,Z3382⟩,⟨(R u7 Z719 7),(R u80 Z1638 80),(R (R Z2565 u58 58) u178 178),Z3756⟩,⟨Z918,(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56),Z3955⟩⟩,⟨⟨⟨Z164,(R Z4071 u32 32),Z164,Z164⟩,(R u71 Z1158 71),(R u60 Z2231 60),Z3158⟩,⟨⟨Z503,Z4161,Z503,Z503⟩,(R Z1469 u157 157),Z2374,Z3500⟩,⟨(R u80 Z788 80),Z1728,(R (R Z2641 u113 113) u123 123),Z3899⟩,⟨Z952,(R u37 Z1913 37),Z2786,Z3974⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4090,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u56 Z1201 56),Z2258,(R (R Z3233 u64 64) u191 191)⟩,⟨Z541,(R u26 Z1518 26),Z2409,Z3609⟩,⟨(R u1 Z814 1),Z1760,Z2657,Z3918⟩,⟨Z999,(R u101 (R u71 Z1999 71) 101),Z2847,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1017,(R u56 Z2025 56),(R u56 Z2862 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4099,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1219,(R Z2270 u124 124),Z3257⟩,⟨(R u80 Z579 80),Z1564,Z2424,Z3633⟩,⟨(R Z833 u145 145),Z1787,(R u60 Z2662 60),Z3923⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1064,(R u10 Z2126 10),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z366 71),Z4120,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u26 (R u10 Z1305 10) 26),Z2330,Z3321⟩,⟨Z652,Z1588,(R u57 Z2493 57),Z3696⟩,⟨(R u26 Z882 26),Z1865,(R u37 Z2710 37),Z3944⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1129,(R (R Z2219 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨(R u10 Z453 10),Z4142,(R u10 Z453 10),(R u10 Z453 10)⟩,Z1426,Z2359,Z3412⟩,⟨(R (R Z728 u16 16) u143 143),(R Z1654 u94 94),(R u122 Z2582 122),Z3821⟩,⟨Z926,(R u101 Z1895 101),(R u56 Z2764 56),Z3963⟩⟩,⟨⟨⟨Z185,(R Z4078 u32 32),Z185,Z185⟩,(R u71 Z1169 71),(R u60 Z2237 60),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z515,(R (R Z1494 u89 89) u94 94),Z2382,Z3522⟩,⟨(R u80 Z796 80),Z1737,(R (R Z2646 u113 113) u123 123),Z3906⟩,⟨Z969,(R u101 Z1938 101),(R Z2803 u120 120),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R u56 Z2031 56),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 (R u26 Z1239 26) 57),Z2276,(R Z3262 u123 123)⟩,⟨(R Z620 u5 5),Z1569,Z2433,Z3642⟩,⟨Z864,Z1813,(R u56 Z2666 56),Z3927⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R (R Z2165 u74 74) u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u10 (R u1 Z389 1) 10),Z4128,(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,(R (R Z1362 u28 28) u155 155),Z2339,Z3325⟩,⟨(R u80 Z680 80),Z1592,Z2511,Z3742⟩,⟨Z894,Z1869,(R Z2722 u181 181),Z3948⟩⟩,⟨⟨⟨Z156,Z4064,Z156,Z156⟩,(R u7 Z1139 7),Z2223,(R u57 Z3111 57)⟩,⟨⟨(R u26 (R u10 Z457 10) 26),Z4148,(R u26 (R u10 Z457 10) 26),(R u26 (R u10 Z457 10) 26)⟩,(R (R Z1443 u90 90) u124 124),Z2366,Z3427⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1677 1) 37),Z2594,Z3854⟩,⟨Z938,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),Z3967⟩⟩,⟨⟨⟨Z247,Z4083,Z247,Z247⟩,(R u71 Z1175 71),(R u60 Z2242 60),(R u122 Z3195 122)⟩,⟨Z525,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2388,Z3551⟩,⟨(R u80 Z800 80),Z1752,Z2650,(R Z3910 u32 32)⟩,⟨Z976,Z1958,(R u56 Z2811 56),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u5 5),(R u57 Z2067 57),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3300⟩,⟨Z628,(R Z1577 u32 32),(R (R Z2456 u64 64) u176 176),Z3661⟩,⟨(R u26 Z869 26),Z1822,Z2683,Z3935⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4050 u32 32),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1094,Z2188,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u1 Z402 1),Z4132,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1366 u28 28) u155 155),Z2343,Z3352⟩,⟨(R (R Z703 u74 74) u94 94),Z1598,Z2560,Z3752⟩,⟨Z906,(R u37 Z1879 37),(R (R Z2748 u113 113) u125 125),Z3952⟩⟩,⟨⟨⟨Z161,(R Z4068 u32 32),Z161,Z161⟩,(R u7 Z1146 7),Z2228,(R u57 Z3118 57)⟩,⟨⟨Z493,Z4156,Z493,Z493⟩,Z1449,Z2371,Z3449⟩,⟨(R u71 Z751 71),Z1712,(R Z2616 u179 179),Z3896⟩,⟨Z947,(R u37 Z1908 37),Z2772,Z3971⟩⟩,⟨⟨⟨Z290,Z4087,Z290,Z290⟩,(R u56 Z1189 56),Z2253,Z3227⟩,⟨Z535,Z1509,Z2401,Z3603⟩,⟨(R u80 Z804 80),Z1756,(R u56 Z2654 56),Z3914⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2832,Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4035 u32 32),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1254 57),(R u101 Z2311 101),(R (R Z3316 u120 120) u124 124)⟩,⟨Z644,Z1583,(R (R (R Z2461 u16 16) u64 64) u176 176),Z3668⟩,⟨(R u26 Z878 26),(R Z1843 u164 164),(R (R Z2699 u120 120) u124 124),Z3939⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1125,(R Z2195 u171 171),(R u57 Z3010 57)⟩,⟨⟨(R u26 (R u10 Z446 10) 26),Z4138,(R u26 (R u10 Z446 10) 26),(R u26 (R u10 Z446 10) 26)⟩,(R (R Z1391 u89 89) u123 123),Z2348,Z3384⟩,⟨(R u7 Z720 7),(R u80 Z1642 80),(R (R Z2566 u58 58) u178 178),Z3773⟩,⟨Z919,(R u101 Z1889 101),(R u56 Z2757 56),Z3958⟩⟩,⟨⟨⟨Z179,(R Z4072 u32 32),Z179,Z179⟩,(R u71 Z1161 71),Z2232,Z3166⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,(R Z1470 u157 157),Z2375,Z3501⟩,⟨(R u80 Z790 80),Z1729,(R (R Z2642 u113 113) u123 123),Z3900⟩,⟨Z958,(R u101 Z1932 101),Z2788,Z3975⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4091,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1203 u32 32),Z2260,(R (R Z3234 u64 64) u191 191)⟩,⟨Z546,(R u26 Z1519 26),Z2414,Z3610⟩,⟨(R u1 Z817 1),Z1761,(R u60 (R u56 Z2658 56) 60),Z3919⟩,⟨Z1000,(R u101 (R u71 Z2000 71) 101),Z2850,Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477327 ok2477327)
