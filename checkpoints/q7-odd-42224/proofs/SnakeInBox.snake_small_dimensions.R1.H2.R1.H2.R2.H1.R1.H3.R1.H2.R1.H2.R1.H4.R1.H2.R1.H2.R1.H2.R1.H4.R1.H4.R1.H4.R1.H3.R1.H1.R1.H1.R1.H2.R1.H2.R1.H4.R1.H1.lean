import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2292763 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 94568469331996) (lf 286739) (lf 286739)) (lf 2886000675) (lf 811075) (lf 16175145161)) (node (node (lf 112711552966797) (lf 117660227125306) (lf 112711552966797) (lf 112711552966797)) (lf 3984766962290204688420) (lf 15906611405) (lf 62129789599792)) (node (node (lf 954848893111279748) (lf 131955757547606) (lf 954848893111279748) (lf 954848893111279748)) (lf 3557187603) (lf 123709622509769) (lf 141304359002353)) (node (lf 18143888187405) (lf 68723570745373) (lf 69825364418591) (lf 3195211))) (node (node (node (lf 4630683653) (lf 100067101294636) (lf 4630683653) (lf 4630683653)) (lf 94569074278532) (lf 56630687899719) (lf 7315742765)) (node (node (lf 5436088337) (lf 138551351017536) (lf 5436088337) (lf 5436088337)) (lf 8707709976289488486540) (lf 53331750363153) (lf 9445818464107210014896)) (node (lf 6715326495144419672198) (lf 105015642742935) (lf 14967087323) (lf 3195139)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 53332690051105) (lf 3309935))) (node (node (node (lf 581639) (lf 548916) (lf 581639) (lf 581639)) (lf 15637733541) (lf 128107668971721) (lf 132507057627309)) (node (node (lf 5570207763) (lf 17047249022) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 5839167571) (lf 8389615675)) (node (lf 119307817394325) (lf 2287666513556575436826) (lf 68725987057693) (lf 3293455)) (node (lf 10671579287) (lf 140200686117047) (lf 9445746397716005191888) (lf 12886007872))) (node (node (node (lf 10268844169) (lf 109963377180726) (lf 10268844169) (lf 10268844169)) (lf 102816082665643) (lf 1925339) (lf 132507192090799)) (node (node (lf 46732801155093) (lf 15435874383) (lf 46732801155093) (lf 46732801155093)) (lf 12953460911) (lf 990910679573102740) (lf 139104127525053)) (node (lf 102815008792731) (lf 68723839311931) (lf 139103322218653) (lf 3309873)) (node (lf 106113677910173) (lf 106115691421857) (lf 7248314404) (lf 10200973336)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 46734412161093) (lf 7449960547)) (node (node (lf 385041) (lf 138550948364346) (lf 385041) (lf 385041)) (lf 130304007577771) (lf 647239) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 131956428636256) (lf 47832446984211) (lf 47832446984211)) (lf 3557187621) (lf 123709622493337) (lf 141304358904001)) (node (lf 88521223397517) (lf 139101174472891) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 10000343173) (lf 109962706092076) (lf 10000343173) (lf 10000343173)) (lf 10846928735012479320070) (lf 127008023060679) (lf 68727060930637)) (node (node (lf 10805715085) (lf 14227767363) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 132505178579145) (lf 9445818463007429755056)) (node (lf 2214797335) (lf 12282282134) (lf 1810525) (lf 3285391)) (node (lf 2214846487) (lf 69823216705583) (lf 53332622934048) (lf 3219847))) (node (node (node (lf 1630343) (lf 1695796) (lf 1630343) (lf 1630343)) (lf 96768164659336) (lf 8560262138234951729288) (lf 62129856929895)) (node (node (lf 10403094675) (lf 117661166649416) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 5839151123) (lf 8255266875)) (node (lf 972865490711134356) (lf 4501275802401721630746) (lf 68725718491165) (lf 3195163)) (node (lf 14966579351) (lf 105015911309471) (lf 9445746397715736690848) (lf 14362001415))) (node (node (node (lf 7379382255801213173892) (lf 117659958689846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 6241787981) (lf 140203773485287)) (node (node (lf 46732801122309) (lf 16912449615) (lf 46732801122309) (lf 46732801122309)) (lf 11879686289) (lf 47834259308566) (lf 69827176546398)) (node (lf 120409073885339) (lf 33539064438813) (lf 139103053652125) (lf 3244351)) (node (lf 88521223381137) (lf 106115557105825) (lf 56631426072614) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 3557072931) (lf 5704884293) (lf 15906726059)) (node (node (lf 1695889) (lf 109964048269376) (lf 1695889) (lf 1695889)) (lf 130303739125901) (lf 1695943) (lf 132507191877809)) (node (node (lf 100615582834835) (lf 138553901154406) (lf 100615582834835) (lf 100615582834835)) (lf 3557072917) (lf 1008925627905638552) (lf 141304224555201)) (node (lf 121506840682637) (lf 106115557073053) (lf 140202833862815) (lf 3277139))) (node (node (node (lf 13221601413) (lf 123156845821996) (lf 13221601413) (lf 13221601413)) (lf 12282355879) (lf 1646665) (lf 8389500973)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 132506252353737) (lf 811091)) (node (lf 144128933447761928) (lf 532535) (lf 68725718605909) (lf 3211529)) (node (lf 4228112411) (lf 96111964126363120197550110) (lf 123710025212113) (lf 11543830572))) (node (node (node (lf 40133852274697) (lf 15435874356) (lf 40133852274697) (lf 40133852274697)) (lf 127555161325704) (lf 1695949) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 51132995510293) (lf 68727664902204)) (node (lf 1269787) (lf 104466222637210) (lf 123709890977949) (lf 3309861)) (node (lf 53328528793629) (lf 140200551833775) (lf 811043) (lf 15435874311))) (node (node (node (lf 42334217805837) (lf 138550679928886) (lf 42334217805837) (lf 42334217805837)) (lf 1053944579064430763) (lf 3984911095072614285324) (lf 9372026984762365821102)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833297) (lf 122060287959238) (lf 572024230268092478)) (node (lf 837756402579759250) (lf 35738221977629) (lf 9298154428528259072156) (lf 3195205)) (node (lf 123705863938193) (lf 1153027620231151792) (lf 130857454854310) (lf 13892780056)))) (node (node (node (node (lf 1089541) (lf 131951865233436) (lf 1089541) (lf 1089541)) (lf 3557072901) (lf 954875284611965122) (lf 7584194667)) (node (node (lf 927837191354318982) (lf 117660629778496) (lf 927837191354318982) (lf 927837191354318982)) (lf 130304812884109) (lf 53331750395977) (lf 132507057660081)) (node (node (lf 118209782161559) (lf 139654889193596) (lf 118209782161559) (lf 118209782161559)) (lf 4228309031) (lf 6376104027) (lf 1157564758318907584)) (node (lf 121508719730829) (lf 1135011022429847708) (lf 9371954918371161129118) (lf 3342687))) (node (node (node (lf 7231862348606289805445) (lf 139649520484396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 43985364631560) (lf 132507057873069)) (node (node (lf 7674638256168252833928) (lf 16107724912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 8855446076609906966728) (lf 2064596)) (node (lf 88520954929289) (lf 532505) (lf 68725987057749) (lf 3162383)) (node (lf 10805829787) (lf 106115691405471) (lf 123709890961617) (lf 12214919222))) (node (node (node (lf 9731907717) (lf 102266795671606) (lf 9731907717) (lf 9731907717)) (lf 58827831877675) (lf 1794255) (lf 110621361578709332567638062)) (node (node (lf 46732801122323) (lf 14362001487) (lf 46732801122323) (lf 46732801122323)) (lf 11216124835161333678096) (lf 414377900465750036) (lf 17249050861)) (node (lf 10404224882845128286226) (lf 1548349) (lf 139103322218709) (lf 3309863)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 7315431461) (lf 17046683655))) (node (node (node (lf 95118293082253) (lf 13087752250) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 14027432077) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 138552693194836) (lf 117108525670533) (lf 117108525670533)) (lf 132504104607889) (lf 122060220711062) (lf 140754603065534)) (node (lf 1286173) (lf 68723839311901) (lf 69825498701911) (lf 3227975)) (node (lf 123708011454617) (lf 1153027620096835744) (lf 130857387475110) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469408796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11208532131) (lf 1614019) (lf 131957033582792)) (node (node (lf 918820095555379332) (lf 123157785346106) (lf 918820095555379332) (lf 918820095555379332)) (lf 3984766960640735870988) (lf 14832738445) (lf 62129655382064)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 123709622509721) (lf 141304359002337)) (node (lf 2213753419977885646860) (lf 95509714830349899919622172) (lf 105785658228184424664121374) (lf 3244363))) (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 98530627489893313900199942) (lf 8389533805)) (node (node (lf 5436219409) (lf 139650862661696) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488437388) (lf 62127843385361) (lf 8892402629997261095088)) (node (lf 7895918115861830975622) (lf 104465886920854) (lf 14832853147) (lf 3227907)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 53332689952801) (lf 3342703))) (node (node (node (lf 1122439) (lf 1597492) (lf 1122439) (lf 1122439)) (lf 11879637129) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 6107603027) (lf 8523833451)) (node (lf 119307817394313) (lf 4501284810151336230954) (lf 68725718556749) (lf 3326223)) (node (lf 12819095707) (lf 140200686117039) (lf 8302034753247350751392) (lf 13422878792))) (node (node (node (lf 110511187435657) (lf 12214460470) (lf 110511187435657) (lf 110511187435657)) (lf 129204361732267) (lf 1053962173398220994) (lf 140203907735783)) (node (node (lf 29139004465157) (lf 15436734566) (lf 29139004465157) (lf 29139004465157)) (lf 16174686383) (lf 1761367) (lf 1153060608667254972)) (node (lf 120407194837147) (lf 33539064504365) (lf 139103053717709) (lf 3326257)) (node (lf 106113677910169) (lf 141300197744829) (lf 1892455) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 5167980613) (lf 7449960491)) (node (node (lf 9961593105864873607174) (lf 139650460008506) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95119232770189) (lf 778319) (lf 132507192107185)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 119311307448473) (lf 141304358772929)) (node (lf 86322065875085) (lf 103916399599773) (lf 123710025195679) (lf 3211601))) (node (node (node (lf 11074084997) (lf 13892943916) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 7896134315035445444742) (lf 68727060930605)) (node (node (lf 14026940557) (lf 14228676692) (lf 14026940557) (lf 14026940557)) (lf 4228259887) (lf 114912724066449) (lf 1007715)) (node (lf 2214797333) (lf 104465886920854) (lf 53332555817045) (lf 3293443)) (node (lf 4228128799) (lf 69823216705567) (lf 53332622835744) (lf 10200743943))) (node (node (node (lf 1122313) (lf 14227767348) (lf 1122313) (lf 1122313)) (lf 127555161342116) (lf 8560262142083443769480) (lf 69826572574827)) (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 102157552558725185994768402) (lf 8255135803)) (node (lf 972861642219094152) (lf 4501284809600976371738) (lf 105181121531399715726917660) (lf 3244315)) (node (lf 14966841503) (lf 140200551866551) (lf 9445746396616225063072) (lf 14362402902))) (node (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 129205167055019) (lf 6241755205) (lf 140203773452463)) (node (node (lf 83418980732527781374738436) (lf 16913129596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16174686381) (lf 51682885550102) (lf 69827176546366)) (node (lf 102815008776339) (lf 68723570860077) (lf 9298167940976811344076) (lf 3277119)) (node (lf 106113677893785) (lf 141300197728433) (lf 60480052314150) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 29140078338053) (lf 5704818693) (lf 16040943787)) (node (node (lf 1433759) (lf 12885549120) (lf 1433759) (lf 1433759)) (lf 103915460010125) (lf 1827023) (lf 141303419347177)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 977398781112287384) (lf 141303419248833)) (node (lf 103914386137229) (lf 139101174472877) (lf 140202699612375) (lf 3277149))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (lf 15503581351) (lf 44535120453701) (lf 7315497005)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 123709085524113) (lf 811059)) (node (lf 88520954929301) (lf 450585) (lf 51133398294557) (lf 3227913)) (node (lf 6375596059) (lf 96114251527134608588390430) (lf 141302345490653) (lf 425991))) (node (node (node (lf 9739988966106397196292) (lf 16107044916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1400875) (lf 1679555) (lf 69826438324327)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672337) (lf 50583239802948) (lf 68727664771132)) (node (lf 32437673631771) (lf 855787295844155546) (lf 139103053766869) (lf 3162407)) (node (lf 53328528793625) (lf 140200551833759) (lf 7181492323) (lf 15436144742))) (node (node (node (lf 9887797121271134789636) (lf 139650191573046) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1053944578930204834) (lf 14027432133) (lf 9372022478413690945710)) (node (node (lf 86321931657349) (lf 123159530176596) (lf 86321931657349) (lf 86321931657349)) (lf 12953460881) (lf 999917878962077846) (lf 141304358756543)) (node (lf 981871590655615122) (lf 68723839311925) (lf 1826911) (lf 3227973)) (node (lf 123708011454621) (lf 1153027620231151776) (lf 1071984270166769830) (lf 116558433779736)))) (node (node (node (node (lf 2483101701) (lf 138548935098396) (lf 2483101701) (lf 2483101701)) (lf 10773132750418740527108) (lf 918844288368394372) (lf 68727060930667)) (node (node (lf 1187857) (lf 123158187999296) (lf 1187857) (lf 1187857)) (lf 6936768500368374268044) (lf 62128917192781) (lf 141303419314385)) (node (lf 100615985488019) (lf 4228309015) (lf 8255168603) (lf 1157563658807279808)) (node (lf 6936696433977169445004) (lf 1135012671898615964) (lf 9371950412022486253726) (lf 3211631))) (node (node (node (lf 73735) (lf 12214255668) (lf 73735) (lf 73735)) (lf 8486322024707295297670) (lf 43985364615176) (lf 139104127639725)) (node (node (lf 1204243) (lf 16912449603) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 8265082710607389065360) (lf 8523849851)) (node (lf 119307817394327) (lf 1405158271735988248) (lf 53332555767837) (lf 3211535)) (node (lf 10805829783) (lf 140200686117051) (lf 141302345474265) (lf 12482723847))) (node (node (node (lf 10268778629) (lf 105565330604086) (lf 10268778629) (lf 10268778629)) (lf 32438747488291) (lf 1925327) (lf 110621361574202983892762670)) (node (node (lf 15944596496389) (lf 14362992726) (lf 15944596496389) (lf 15944596496389)) (lf 11879702701) (lf 50583239688212) (lf 17249050813)) (node (lf 10404368998033204142098) (lf 35738222026805) (lf 123709890928797) (lf 3326247)) (node (lf 53328528744465) (lf 1581121) (lf 7248560196) (lf 17046757502))) (node (node (node (lf 112710479126669) (lf 109963645616186) (lf 112710479126669) (lf 112710479126669)) (lf 33538393350181) (lf 14832738501) (lf 62129722499121)) (node (node (lf 954848893111279762) (lf 139652204838996) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691421747) (lf 123709622509781) (lf 140754602934462)) (node (lf 18143888236565) (lf 33538661785629) (lf 53332690001951) (lf 3293511)) (node (lf 123708011454609) (lf 565315) (lf 132506789404873) (lf 131951596797976))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 1630403) (lf 1925227)) (node (node (lf 918828891648401540) (lf 126456320278586) (lf 918828891648401540) (lf 918828891648401540)) (lf 3984766962290204639244) (lf 15906480269) (lf 132507192107241)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 3959840803) (lf 119311441666201) (lf 141304359002305)) (node (lf 3394471141484863324172) (lf 106115557187757) (lf 105785658223678075989245982) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 105564659515436) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628003266595) (lf 98531217785703672605851654) (lf 7584194637)) (node (node (lf 2951695242168969035784) (lf 13423370312) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1433647) (lf 62128917192721) (lf 9445818464107209818288)) (node (lf 7896026205551422750854) (lf 12752183462) (lf 14967070875) (lf 3252619)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 53332555735073) (lf 3252619))) (node (node (node (lf 1237127) (lf 13422362676) (lf 1237127) (lf 1237127)) (lf 15637733513) (lf 7969930299079227113608) (lf 1135037413930401964)) (node (node (lf 5570256915) (lf 13893173320) (lf 5570256915) (lf 5570256915)) (lf 12819226791) (lf 5704933395) (lf 8523833435)) (node (lf 720660063086346376) (lf 4501284810151336230938) (lf 51132995575837) (lf 3227925)) (node (lf 14966579355) (lf 140200686117023) (lf 9445746397716005191840) (lf 1695879))) (node (node (node (lf 13490069641) (lf 13893025846) (lf 13490069641) (lf 13490069641)) (lf 102815948431523) (lf 1679437) (lf 132507192058031)) (node (node (lf 46731190509573) (lf 16107044943) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607919) (lf 51682885648454) (lf 2089087)) (node (lf 102814874558611) (lf 33539064504349) (lf 121510330736797) (lf 3227961)) (node (lf 123705863954585) (lf 141300197744817) (lf 60480052543558) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 5704851525) (lf 4501501009324950700074)) (node (node (lf 1302673) (lf 12885450816) (lf 1302673) (lf 1302673)) (lf 130303739125925) (lf 909391) (lf 141303419363561)) (node (node (lf 84022336846697872777953286) (lf 139653010145376) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074917) (lf 123709622395033) (lf 141304224686305)) (node (lf 121506572230805) (lf 139100906021037) (lf 140202833862871) (lf 3244369))) (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (lf 12282290339) (lf 8486430125394151096454) (lf 62129722466349)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 132506252353741) (lf 1007699)) (node (lf 1677893641) (lf 4362526773) (lf 68725987057755) (lf 3326211)) (node (lf 6375612447) (lf 69823216672815) (lf 53332488618016) (lf 10201653272))) (node (node (node (lf 13745036271621) (lf 14362001460) (lf 13745036271621) (lf 13745036271621)) (lf 127554490237064) (lf 8560262142083443753096) (lf 69826572574823)) (node (node (lf 84672462880915) (lf 126457259802696) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 1744981) (lf 2072701)) (node (lf 972865490711134344) (lf 105015911211163) (lf 123709890978005) (lf 3178785)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 843875) (lf 15033171975))) (node (node (node (lf 24740957921293) (lf 126456051843126) (lf 24740957921293) (lf 24740957921293)) (lf 837765199746654370) (lf 7315497029) (lf 9372026984762366017742)) (node (node (lf 86321931657363) (lf 17046683727) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766673) (lf 122610110881991) (lf 69827176415294)) (node (lf 120407194820755) (lf 68723570860061) (lf 8265136760400524181660) (lf 3350935)) (node (lf 123705863938201) (lf 141300197728417) (lf 131407143297191) (lf 109961363914776)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 3557138469) (lf 97926090784102505085681668) (lf 130857723322538)) (node (node (lf 1695903) (lf 13893107776) (lf 1695903) (lf 1695903)) (lf 130304812884133) (lf 1958095) (lf 132507057856721)) (node (node (lf 100615985504407) (lf 138554572243056) (lf 100615985504407) (lf 100615985504407)) (lf 270245118056103956) (lf 1008925627771322520) (lf 1157564759124345056)) (node (lf 121506572181645) (lf 139101174472861) (lf 140202699579551) (lf 3211615))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (lf 15503646887) (lf 43985364631620) (lf 68726792233005)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 132505178546321) (lf 67076786634802)) (node (lf 84122774184073) (lf 532533) (lf 68725718605853) (lf 3326217)) (node (lf 4228112407) (lf 106115691405495) (lf 123710025212065) (lf 1105972))) (node (node (node (lf 9740205138888510980100) (lf 16912449588) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 32438747504683) (lf 1794253) (lf 69826438291503)) (node (node (lf 29139004465171) (lf 14227767375) (lf 29139004465171) (lf 29139004465171)) (lf 11215908654132681342992) (lf 50583239802900) (lf 563017030879117372)) (node (lf 32437539397651) (lf 103366643761306) (lf 121510733455517) (lf 3211559)) (node (lf 53328528777241) (lf 7084410014100092207262) (lf 6913024035) (lf 16107233392))) (node (node (node (lf 86321394720901) (lf 105565599039546) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 14832771277) (lf 1974385)) (node (node (lf 117108525703317) (lf 126458065109076) (lf 117108525703317) (lf 117108525703317)) (lf 16174817457) (lf 122060287959190) (lf 140203773386943)) (node (lf 981886983952629915) (lf 35738221912093) (lf 53332690034775) (lf 3162439)) (node (lf 106113677861009) (lf 9445602264933595480224) (lf 127558852591782) (lf 117657945423896)))) (node (node (node (node (lf 4630585349) (lf 139648446742556) (lf 4630585349) (lf 4630585349)) (lf 11611185315) (lf 954875284410613892) (lf 62129722712109)) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488486564) (lf 53331750395921) (lf 132506789224625)) (node (lf 118209782145171) (lf 34638307581975) (lf 6376087579) (lf 3162371)) (node (lf 8117288054694580748428) (lf 1564735) (lf 1843297) (lf 3244399))) (node (node (node (lf 188423) (lf 12482723892) (lf 188423) (lf 188423)) (lf 11879637157) (lf 114912455614601) (lf 139104396091597)) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 8855378520966094717072) (lf 8389615723)) (node (lf 119307280507017) (lf 1531963) (lf 68725987057741) (lf 3244303)) (node (lf 12819112095) (lf 106115691372719) (lf 141302345441489) (lf 12483354682))) (node (node (node (lf 110511187370117) (lf 12214362166) (lf 110511187370117) (lf 110511187370117)) (lf 10994736874783114616866) (lf 1794243) (lf 132507192090855)) (node (node (lf 29139004497941) (lf 15033172047) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783085) (lf 14832836821) (lf 16980484285)) (node (lf 10404369013426501148690) (lf 35738222026797) (lf 139103322218701) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 292768064666468384) (lf 7248560164) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 13893058618) (lf 112711552868493) (lf 112711552868493)) (lf 59926672416805) (lf 15906480325) (lf 62129789829200)) (node (node (lf 954846693886673028) (lf 123159664394326) (lf 954846693886673028) (lf 954846693886673028)) (lf 3959857203) (lf 119311441764553) (lf 1153061708313116862)) (node (lf 51129505521691) (lf 68723570810925) (lf 69825498701855) (lf 3342663)) (node (lf 1335331) (lf 581699) (lf 16175145191) (lf 138548666662936))))) (node (node (node (node (node (lf 1204357) (lf 102265050841116) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1613893) (lf 7449976939)) (node (node (lf 918828892453707908) (lf 131953878499386) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318390292621) (lf 663631) (lf 141303419363565)) (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 3959840787) (lf 123709622493385) (lf 141304358904033)) (node (lf 3394471143134332092428) (lf 106115557187741) (lf 123710025195735) (lf 3293515))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 9463472261) (lf 9463472261)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 7584194605)) (node (node (lf 9731940489) (lf 1695939) (lf 9731940489) (lf 9731940489)) (lf 3288719403) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (lf 1253401) (lf 12752183446) (lf 122060556427418) (lf 3260675)) (node (lf 1302559) (lf 69823216705591) (lf 53332622934096) (lf 3187075))) (node (node (node (lf 1368199) (lf 647220) (lf 1368199) (lf 1368199)) (lf 15637815461) (lf 8560226109437932765320) (lf 1957999)) (node (node (lf 10134659219) (lf 116561655005256) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 6107619411) (lf 8523833403)) (node (lf 7969714099905612644488) (lf 4501284810151336165402) (lf 68725718556701) (lf 3277079)) (node (lf 12819095703) (lf 105015911309487) (lf 9445746397716005126304) (lf 14228185172))) (node (node (node (lf 13490135177) (lf 116560447045686) (lf 13490135177) (lf 13490135177)) (lf 129204227498147) (lf 5436448837) (lf 140203907735727)) (node (node (lf 46732801187861) (lf 16107823216) (lf 46732801187861) (lf 46732801187861)) (lf 12953460909) (lf 51682885648406) (lf 69826438225983)) (node (lf 120407060603027) (lf 68723570860085) (lf 139103053717661) (lf 3326269)) (node (lf 123708011454623) (lf 141300197744801) (lf 60480052543526) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 3020202019) (lf 4899512325) (lf 16040960235)) (node (node (lf 1433745) (lf 13087801408) (lf 1433745) (lf 1433745)) (lf 130304812884139) (lf 1712335) (lf 132507192074449)) (node (node (lf 87421443301523) (lf 131956831289446) (lf 87421443301523) (lf 87421443301523)) (lf 4094074901) (lf 1008925627905638600) (lf 141304224686273)) (node (lf 121506572230797) (lf 139100906021021) (lf 123710025162911) (lf 3227987))) (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (lf 15503515811) (lf 8486466157489704943750) (lf 8389501005)) (node (node (lf 11879456905) (lf 14362894422) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 132505178579089) (lf 1007667)) (node (lf 2214797321) (lf 450613) (lf 53332555816989) (lf 3350935)) (node (lf 2080595991) (lf 69823216672799) (lf 123710025212121) (lf 10470088732))) (node (node (node (lf 40133852209157) (lf 15033172020) (lf 40133852209157) (lf 40133852209157)) (lf 127555161342088) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 62125695688749) (lf 46734814781461) (lf 68727664902236)) (node (lf 972865490711117960) (lf 104466222637226) (lf 139103322218715) (lf 3178789)) (node (lf 1318945) (lf 140200551866527) (lf 876643) (lf 15033491552))) (node (node (node (lf 24740957888517) (lf 131953610063926) (lf 24740957888517) (lf 24740957888517)) (lf 1053937981860438178) (lf 7315628109) (lf 8855513644349823500462)) (node (node (lf 117108257235091) (lf 17047347326) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607917) (lf 122609976533143) (lf 69826371108926)) (node (lf 120409073868947) (lf 35738221977645) (lf 9298167940976811278492) (lf 3178821)) (node (lf 106113677893777) (lf 869299194305052832) (lf 130857454854342) (lf 10201194520)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201989) (lf 117111478853765) (lf 1941613)) (node (node (lf 1695919) (lf 116561118134336) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 1712209) (lf 132507057856689)) (node (node (lf 118208171548823) (lf 139654083887216) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 1794139) (lf 1157564759124213952)) (node (lf 121508719730837) (lf 139100905906333) (lf 8265145767599913156766) (lf 3318163))) (node (node (node (lf 13221798021) (lf 138550008840236) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 40136872591368) (lf 139104396091627)) (node (node (lf 14027202705) (lf 15436636262) (lf 14027202705) (lf 14027202705)) (lf 4058562945784431853606) (lf 132506252353681) (lf 2072789)) (node (lf 119307280507029) (lf 434201) (lf 53332555767885) (lf 3178765)) (node (lf 6375596055) (lf 106115691405487) (lf 123710025113761) (lf 12214255623))) (node (node (node (lf 84122371432581) (lf 17046683700) (lf 84122371432581) (lf 84122371432581)) (lf 32438613270563) (lf 1925325) (lf 110620845065368920025317422)) (node (node (lf 46731190509587) (lf 14228774996) (lf 46731190509587) (lf 46731190509587)) (lf 11216124835161333678124) (lf 46734747664404) (lf 68726725247036)) (node (lf 50031738724379) (lf 104466155389082) (lf 139103053766813) (lf 3227943)) (node (lf 53328528777233) (lf 9371810785588751483038) (lf 6644342821) (lf 16912539772))) (node (node (node (lf 95117487743109) (lf 12482797626) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 15906513101) (lf 62129856946257)) (node (node (lf 117108257235077) (lf 131955623329876) (lf 117108257235077) (lf 117108257235077)) (lf 16174686353) (lf 118761685827734) (lf 140754603065566)) (node (lf 981886983952621714) (lf 68723839311917) (lf 69825498701915) (lf 3211591)) (node (lf 123705863905425) (lf 1153027620231053472) (lf 1071984270166769830) (lf 123155503644696)))) (node (node (node (node (lf 2483200005) (lf 11543150636) (lf 2483200005) (lf 2483200005)) (lf 11611185285) (lf 1630279) (lf 8389501035)) (node (node (lf 3288604689) (lf 131954281152576) (lf 3288604689) (lf 3288604689)) (lf 8707655931444491223180) (lf 62128917192777) (lf 9445818464107210014928)) (node (lf 118209782210711) (lf 279253416822489110) (lf 4501428942933745877018) (lf 3187075)) (node (lf 8117414157133615939732) (lf 69823350956091) (lf 53332690051153) (lf 3285391))) (node (node (node (lf 319495) (lf 12885426228) (lf 319495) (lf 319495)) (lf 11208532105) (lf 128107668906183) (lf 139104396091565)) (node (node (lf 1812111379) (lf 17046683715) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 8855446076609906966672) (lf 8389615707)) (node (lf 88520954912905) (lf 34638710399019) (lf 53332555702301) (lf 3260687)) (node (lf 14966595743) (lf 106115691372703) (lf 123709622460577) (lf 12885426183))) (node (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (lf 96218878664867) (lf 1925315) (lf 140203907735787)) (node (node (lf 46731190542357) (lf 15034081376) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849709) (lf 121510599237781) (lf 16980353213)) (node (lf 87421711769747) (lf 35738222026781) (lf 123709890863261) (lf 3178801)) (node (lf 88521357631641) (lf 106115691421873) (lf 6577225764) (lf 94568200896536))) (node (node (node (lf 95118293049477) (lf 116560715481146) (lf 95118293049477) (lf 95118293049477)) (lf 59927477755949) (lf 13758931085) (lf 62129789829168)) (node (node (lf 954848892909928580) (lf 126458199326806) (lf 954848892909928580) (lf 954848892909928580)) (lf 3557187619) (lf 119311441764505) (lf 140203706269886)) (node (lf 51129237069845) (lf 68723570810909) (lf 69825364451415) (lf 3162443)) (node (lf 2617548835) (lf 680003) (lf 15638257865) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2292763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x92257dc64d0dd52be603089c684cf099c14e498d8166263257bc6b30bb92bd608e832685bf0bc416f809895e709841a7493d84ca0d3a3cdc06312791d2e174809882b7056c391c0030e461d2a3c0c44f0cae1e043d4879a95e3016c0a64aef80c22a240a78483005a021a576c57309e12bae121832295d3047c1934ae78a421bea572c48109060a82571c6670d492b8608c84f295bf0114023832295bb1b044ff4adb88ea12043524ad98d822b5e1b389fe95ab01840a24ad386fe0d9c4034ad182e60d42567c2e707f12b362c0857f12c91d3626784d28e73169c21984e483bb022c0ee87390f4e1d32565c08f011a0f62564c64d11092b1e134834e958b1aec369476b8ed6022a39fc79f0e7d2b0e2bc8a649583107c2234abf9106222c2bc8880927b12d449e4abd8c821a9255dc6cd099a1ae255cc32f156f0cdc3f1441d8806107254bca97083a113255ac39d07e92ace0e783f48ae305e42b84ab1838e0332267c6b1099e177a557c11309e92ab626084d48bef125424885f69557019454c8324955300cc07f4aa7873a2a9632386ea95471aec4ff4aa18a4213c254fc1190a0a019c0a6447b8206139a221c47b08ea110a4abc64712ad2a76033814e95370fcc1fc81c7130d2a661df83bd01312a5e201840508852a5617989869527046427a4a9186420922547c3d107a60262546c11902992a2e19788649513018405c4a87892a123c3534a85865e1f8a541c6d30d5a134a540c41f14ff13042744a7d893e1a0a53dc32f10d529e61928231013229de08a832694eb08d41954a73846a0ca2538c61304dd29be10e822f04ca0822536c2330cca17c2535c2f714d301941274a67898e15d42724a658d761bb2531c07903d2069238ec7a70e3a000a3b9c7a50ee52986033824e94bf0cbc42d4a5d866e1f9a399c7a50e65296e33185ee94b30b9c1f84a578d8229562a086d28f131e242274a5383760c9a527ca4f04620ca2528c2310649293e04c81bd064d29361f0832494970cdc3ff4a498d5e1b52523c0670891291629c84d4948710a42f74a418d5a1352513c40d144d28fe24f843a947b15cc27c4a3b884217a24b1c22d12c528e617682dd0131249e16a8927011528de0ea85ac8e771cec0454a35884228ce2e685e4946307140bb4a0d8c862832517c235064928b61ce83269457047419447838f06113a514c4c109a5289e2e685da944b046427b4a23881a1782504c0cb141128860738a1c92fb25f42ef4a1f881a260250ec53b1437103426d4a19873a0c9250bc103064d285608c83269427085418a4a1185ea1aa2507c13904911e1611683248e53113c3948784941b02041514a0b857e081c13a4a09838205da4a7c1e5129d281e08c8328940b177435586d094070ed41a84a0183ea0bcc1fb476b8e7e1e7c3b549ff8c461b424fec0b3013127ee32f89f98c6e1a7a4fbc65d0bdd27d62c384f093e7045404c42e385c602624f8c05d082e11224f7c6010d51051e0168031028e13bc22249ed85f20b9404c477f81660af404c471f8e3e1dfc22749eb8c9a15e437749e98b9a17724f3c4a50d05279621785ff0855278e35d86d093c30bf41b383148c13181c30485da93bf0714292859893bb1304273409d886e027421a49db8d8e0d0a4ecc6af0dd9275e16382bd049d271e17389c6939f09844e749d5858a093a4e9c64d0cf927463c0844e939f0f1c1a749cd86ba22224e5c85906c620824e4c3cd079e02624e3c21d049127161e4832693270edc4c949c38af21bb24d7c35106aa06f44d749c187960c9a4dfc231078e0c8a4dec3bf07dd26ee1b7835b104526e61e183c5013126de127820304a126d61da832693670b8c12749b186de0dcc41b49af858202624d6c2eb0c7e1aa24d5c2eb04a126a61e98326934f10a427b49a58d76268e31886d093431b04369499f87f206f41f8499d845a0ca24cdc3c10df1266600b899788061014224499587f20fbc1e0871493270ee404c498b8462262a4c8c22d0645263e2e685de931b0aec0de809893170ef4191498985c208c4127498785c202624c2c251049e080c110498388961124239841c9303130426b497f885217d23a4c7a90e9125f635884d692f725ec17382eb113d25ee41282f5106925e628580ef029522ae455801692ef12c422549758f8e235c04c49738a16112243cc8790f7a005a4b8c703113525be17a86a092db0bd4353496b838a05ca4b4c3a70dd9259e327864912cb022c227873b0f521e024b1c3250652071c091496182220c9a4afc53b12bb07642d4495b8382032c09049598af216a24abc5730dd125560e1852692a70cd442249518a8e1b4a4a7c1f7013124b61e0892c929b13042a384d492970bd40f183f6929305841a84947844625162e685e6928701e415147438efa1cbe045872f0e8525061978844927f15042d4493d80f202e2496c3c505ea0264030892c9277101c26b493985ee0184127493785460a841028274926b12dc2e349338df624cc422472580061c8e392872292670cd4197889107822182498c08d011e0f52497c003089e1c8c3d28782925b093c1288203047524ae36086d08e5b000c397872c92530bac35049278e721e9c3af492587160d3415049238cce1be2490c5fd046a093a22fc45f002d247e113864f0bcd247624d853f0b59246e29785750b51) (q (ReplayFast.packedGroup 6 0x2ece17983f8974f2e9c37b4bb190b21b044384baf86e60d8441e4bad829a052c0f480fe97570afc103826e85c70bdc1714ba988461de43c149f38c3224ba11cca99064a0c9c11c89f2957b131c264892e820f041c4ee477180aa1dc439842f185e212bc55e4ba78c8e17925d2c5790dd12cbe2728b2f0dd12e8e26d8b35081225925d0c5db0d62134a5cfc831072220525cec8030722207a5cdc5390d9d259e341867f094a126c4b34b9995320fca4a1c2ed12852e5e26284d6835306a40db85a8972b0c1c26286b492a31b041b689509727173c2ed4b918d6217a25c7c65f0ded2e363c185d10e492e2e11b85f097130d841b3883e970f0e9c3754b858986134a5c1c7d9117e25925c0c2cd0cfd2dfe32586ea96fb150c31486ce96f70ffc1fd84d29277033c49d4b798c92179249ac39d15321bb42b9893496770fe459d83f296ef1ab436486cb0f261e225a0cb37168218943ba4b7587820c925b9c3c1064d2dc647580150016004c3d84b6f8ae61bb23e5c8d70f952db654d863d113d2dae31f864316d3239c00a800b0026005a5b3c2230bcd2d9640f86430c762c225b1c3af075a1cea5a5c1d70b592c6e3418b1b094a1cea2a5cb4b09aa1e4c2a54b61968e0c0c42e4b5f8e0a1c44486497192e2228a5aec7030e0224225adc487091a1a025acc7890e5a05ae182816a96af126c29b85a68f27135423584d68a971ca43c9854a96ab1c4438789088a3f130c0ab85331696147a5a9c3ff07f6135a5a8cb4f11461c0444f4b4f8e0a1c3c48b4b4d90ae1c1441f4b4b8986146426a41ad898614ac2bb851e835706ac0d686ec9693123424586e8968f0ffc20086b4968b192c3744b338d8e15f45994b1b8d0619fc24d8b1a96871b1c1d486510dd52d0659b85e108221dd20c3c18709b601ac2038038967f18943c1439f873e1bb259ec39316612cee1df89ec967319343744b378c32173c2ee4b35898614ac26a4b3387561bb23e5c00b0f952cc61fc83f3077e28e254dc895153522de00588b6965f107c32385ee965b1b1c1cf89c2961321245844b2b90ca005400580130f5d2ca606f853b09a92c9e36389c2964b1b1c57d4b23857a19ba590c40d0bbd2c7e29585370f112c762508499161d2c6e325877496331cac3bc8424962f17342f448b9801622e258ac1c30396149a589c393162318fc3714b0f8aee15f44b24b0d8b461a0a3c3c82b106a18f400587869617131426a4b09802a004c00587a695370054009800b0f5129ae325892e93a3189c511492d8c16022c3d086569183126c4b248bd80061d7412e4787802600543c348b9802a004c43c48b7802a004c3c847cb802a1f2a0adc51d02b51d0e2448743084d22ce1688682814b128405248af8382032c09248ab871601e414d48a784ca08741168208821f03bc088810f028a26fc0308098914b0ed41c2888f85ce0fba1abc3cb06ad0c0603184b501710bfe17f83010e49217e3e7835090870f2c1a7482780b202e2405c38505ba0bb43ea47eb8b9e1ad23edc5770af21e24394873d0e5a05ae2e886b4821f043c0b580cc8fab264c04c816106a51f3e0b7845c8f97004c3d247c7912a09a4005889504ca09a400987a88f8b0f0c49641478a0a051a00bc7d5002d1f0e3e788428f631f5c41347ad8f5a1faa3d7c7b910151ea63e087a88f4f1ed43d347a58f8e22aa3cfc7cb0f491e5e3e9879e8f231ebc3cb478f8fb61e423c3c7b10f1d1db63e187868cb7124432d440580921012217c491085d10ae248842a885b124421644638f8a1db2213c489084d1096244842488471224211442787fa109a212c3fd0849108e1fe8422802b0054231400b8016118a009c01308c5005e45c8016908722cc00b4827917a005a3f5c7eb002d202e42f80168f53223c00b47a79086005a3d2c8af002d1e7e45b80168f2f202c00b47919182005a3c7c827002d1e1e45280168edb229c00b445d88ba005a202c405002d114e22980168807100c00b47678eda1d9a3b1c76d0ec51d6e3b6875a8e6b1db439a444f8f2e113a045c7970115000e3cb80028ef71e5c3bd47278f3e1c9a265c7a509951d963d287648eaf1e943ab47458f4a1d123bcc7a50ef11dd63d489d08e431ea439047718f521dc23a9c7a70ea51d063d3877489971e3c265473d8f22132a227c787089d022e3a0808a8e571cf404540038e56000a393c7270005265e0228a9a828f009c0a34781891a1e024c1c997130527ee3008a6a93e3142c4f849e58e0227ea32dc40513c908a601f8228821b00f4086422b807e08aa265c3ff0995196624686588caf123432b4585891a196a2c1c48b0b091056245858280ab0fec20a403b80760152029c03b00a5109e0208426884b010421244238082108a253c487094d29b62fe8a6c960f0f2c37f477f892a1dfa034c04300d112f624784bc8977123c25d44bf891e12fa25cc48f0971048e0228122824b01140924121808a0482337c4950cdd08ee023823a8b33124c2cc44198806106220dc403083519b624a866c8ce31254338459b8926166a2cbc4930b2d10be202842e885710142154673892a19ca216c405085929c61618a7093bf124c4ef495b808a256a582c3c10e120fda581c64d12892c0652086d295ff0f0438583f6948f10a4523473f8e7e022a3b5c6470dfd0ec63b583b08e431c840014afd80b2) (ReplayFast.packedGroup 6 0x4ae24f8c75067220fc62f884d025a193434082cd13a621243da87b31082211c0e781d303aa04bc09581db100610ec59a81c1081220f45a18b2512ca0e7430e8b9d07dd317e2bc89dd02522f1a096c49f1082211c2718c85084e1ddc2068c5f087614dc295812d0eea186426b4c85881a10d2641c39d164d317e62f85ac9903262411882e1190200ac125442b809210aa640c08f00d2262263fca9915d2026263ec231078e0c9263dc3950ad21b8a63cc393103d31de31389e894b30e4c52c4aa7954e0c9263ac337066620ea639c3f107e60b845fb4c338d7630ca638c64d1785258e008896298df2dbc27c4c6d8d761baa635c11d09f12c862e68b20894312842d54c698b9a28ea5f1c93517c5319e205840f125d31962bc89c30d5a1392631c329038e0c92630c1cb09f1317e0958a1a98bb040c53f4c5b87961be262cc64918af09643064c3b88ae30ea62ac62718a708544f44c5190260e444174c4f81960ca2626c5410dad312e02280470651312611883d10649311e125802b049d311617480591887087c1284b91972213a2619c6230d9d30760658c1c955730cc55541c1876a0e1c1938325046230dc17980990382280a4a3c9470649310629d85a8987f1aec57d4c3d874e2c9a61dc4610ad930e623e841c986f0e1c5fb83ee95572aac1274c35858209ba619c043008e093a618c3b507e1248e1e18922985f188c4f4431b8af2277418d89c28cf319e42f34c279532309c04c4c2d892a124c37b4c2b8c1e19ca614c303074e0c7a613c11b064d3096033825098470ffc1fd84d8984301941284c1f918219e43064c1d8382048a60dc23706512bde57b8314815f092c057824c81bb039c06e87f286f30de45f24bf186fe0dc44504be58d76295245bc80f116d2f0e21085790bca1aac37449fd837227f257fc2c1058a0822564c3690689099e31c82669507290436749358d7a187c36844d789ae1ef635885da80d701ac57f452f8a5e15dc2d4406b866a21d4035837b10460b9c1ac8be5111221f43de8a83126a019c5f88c1d110e2b242ff88850b9a306a564c24f178608d45644c1d85ce1c3c31f86010d5212d454c83f098370b9c32685e7044609244e3821f10f22fe6088832897e32224445870517e124d649a888317ca222443d86b7144221fa5c6c49f0b4d2b0609b8328957f173c5c6406b97ca222449a888300d614ec5fc487785e60b8454c80990657045419547bb822225e2391c11909fe13da061c0670c0501ae1978859066e1f940618a15066a21d449a888301862f94444806b039e16a42b98abf02bb1c1437d406b866a21d449a8883065e216419b87e5018621f43de806b02ba0b3417a82e705c2221c41180990c4e1a0c24f8215022a21ec2ee80670d6605140c2c0cf06290576440833510ea24d444183370fca2f9444483ef07ee0e4c382870f10462afc44382150b4e189c24f85dd13d2178424b887b0d622214203806709ca17fc560406b91020cd443a893511060cdc3f280c317ca22241798a0107de1c14387839311162afc44388230b4e189c10a84970bba2a24355806b174a19e414240c3866a21d449a8883065e216419b87e510fa1ef43dd8877073a2a641e082f303ea01844458c1b11022afc4e185a913b2169c35686c503a2125c2738a89020601ac0a280cf062a0614108821901861c8c0ae4c1b823205140a680cf0a0a13fc43d8a1b10fd2f9649a8883066a21d41bf854117ca0bd460d4be5926a220c2a0837f17ca306e4438c198c461b5a5f2c33510ea24d4441854106fe1b4c35d888b0e120cbc42c8b050782073c37d8573127d2bfe19b87e495070cbc42c4935866a21d4197833710b21f9460c888906fe07e45418be515fe222c35d887d0f7a27fc443871307ee2f5449a4a838a1a142443d887f081a151c5414c19866a21d419b87e5065e21640bc8c1b0e2207e443e87bd17ca0fdc60c8a9898370cdc3f285030a1a1424440887b17fe21fa60cc061029e053419080c7049200cc35b80fe97cb21f43de82f305c22a6404c811515d6303229ac53517c9305e29486e2982b14bc2bb85a69827197c4cd471d8e3a30463b78054981f189c4114c0d822a0532605c6630be130260a781bb0295301e11a824f029e052c0dd82e285530ab415485e6980b103426b4c03846a281a52dc5fd14b53006108872497ff039c50f4bf783de2fda5fec65d14852fee32e85f097f31adc43f4bf783c202625fac4fd09e12fce0f583f897e31ef41ac8bef9336294e1e083f307e2294c3bf4bed8cc61bdc0e586f897d72e442724be980ca111a5f3c63110452f9635f86d28c5318a436b4be38da61b44237852d0f052f861ce81cf07dd2f7e0818328974f15cc5d34b67864a191c5b343a387460e961d289648c37186c35e86d097bb19443258964805300a4019824c97b7088c2f54bd98c9a28ca5ebc64d14692f5629486d297a71aac3674bd1888a2f3e20385da979b198c2fc4bcb95f61aac2f24bc9829e031c0924bc7893e16aa5dfc6c3177d2f1626084e49787093c1118235128a221259fc619167d2f063268afb0dde1b0c5874bbf8d8a25925dec6b10bc92eee36286e89183129446042bd8d521a7c15e86729773189c33f4bb78af2169a5ccc6ad1749040606f8a1c81f703ec0038100930f2ed45cc8a9903c2261c1f84bb583de))) (q (ReplayFast.packedGroup 6 0x12542fb889505ea1a9c2fe82888f0f046427c456f88b61144366864485230cd444a42898512238a147c20b13d10246473845908b602445898787175615bc144c61718a62122048c45b08a2024432242758926125437f409191ce0244475861708b2116c228826505120a441478c5f150e2314384871311de237c35d8b9b11ae21244f186cf06fe14a445b827504e2321e19b87f098bf239c62f809098f330c444a4c5f8d260a3c14484631862231644a85f7866a2122231cc5f10c909d60d081a502ca03e4231427188b2116c22881f903d6237c2a088b6812323ac04b845b04ea09c40048205040e0a241478c79112a02442b7c8e3028717f42fb40918c2e116404884510492092c3008693118a106c03483f917e607e409f81430ade138451388d698f321f41b086c118e7185c368467b8cfe19ec33e4c678e0a30b262fc32f10912ed61c38bb5132631ca613cc6318fa026249ecabb112d24962068860915f1414457474b87161d2c49e429b85420a6c30b820b0bb922ae2ad85c28e97003c45582bb124a070c3a5492584ca0e2c1aa48ab84ca003c1c5821d11560d5457f81c301311f5631185e08d1b0edc1a9407b80f607ac62f46418c622e6a1a6c6a708ee1a8203dc07b05de0fbc1a6807b05de1f543dc8865132601e40d0892502d2190431c8b2a869b1f541a6819f02a201ec42c88b910e220ec1b382fd17620bbc1f7839d06890d363ea807b117221c441d8abb10ce03d455c407b80f621943dc8c8680f71b9463387d518f20694053807b033e309c17c83f907de2b2c0b48165069a2cac3d789b70d261a3430a4c7998ce0be463c887107f21c4c43580cf104220ec1be8ab901ea219c31882150a722926524831498f3319c17c8c78992f103426b4c678f722194633885913263252633c8650f72319c439882105ea0fe4387887106d6269264ac2f507dd324612b8724991f18dc3714c8790e6319e3848c8e97ab01fc15147d58faa20ea55bc6ed056a1ba23d0c08b0f4109ae1db826a8dab18c436a47d5956e321c64887b910ca2aec4338c67192a2f541b3837d10b22084177863904d20a8403c87d497ab324438488730d762f5264acc911576219c633870910e61aec29486d3011e1ee4432836710b2264c135c26b069d2ade0f58ab699272aec4334c9190e220ec3878ab903d6321a647c92317ee321a646c709190d322e3878c8699130dac4d04c8785ea0fe263cc70f07f1319e2b285551655317e63a87e2986b18441a74c2783de01d40d24c238c6e2caa60fc62f0a7a1b5a5d1c6bb126a278c369862f0a5a25925a3c6410c722dc22a5c2151071122e5a3848a821f2d4c2a5400d801a043a3a1c3fd0e8505be006816e8fb714e4562448b89161f6a5acc3fb16b119ee243867a96b7308c5d1496796b6259a2a5c48b0a95301e2fe8c0697fb0fec6334b1d89162c725eec48d17b9230624388c0959b122c566451f8d96147a587c48b161d1d0e245874297070034613471d87f61c7255ec3ff15792dae4768b828fab0e1c3ea4a4f9896293a4b1c00f12c5295e1b68a56825b0ba409649238e12248a0d6c6c50359250e1c889428f0f2c4c3c34b5f8bf62ff2589c63b16d525c65af897091731c3c589465b90fa22e2024c0490cb510be024842e885b01242164b7989861314396877d0f12108c5bc4c118a42166a5dec6cb0d692ea6134835495fb0234030812502992bb620782190bbd217e4228c71109919ee33d8c1e82df05bc008800708c2217c61a8354959f1084555cbbd09d1008e19b8022887f0bcc610412f876a0c92096c21f15f904a627c843f09e9008e63a884710820ce441f8129108a04bc011812d109631e431386250c32207c1738aab0af21d0c4268bd910a225fe11a85ff12fd2aae42487b50dd21bbc35686c7073a2ca441e83ef1006273c5fb47438af215dc5d44023908a04bc42487b31082211c011884b0cfe0b343a18851046a17fc55547438cfa129424d867f062e17344a285e513d20aa411181ff178208a41ce875906461dec0458103084615f44ee4023899a211442088470cfa126c3a186e90d561b0c36285dd0bb61c7c0118c108e87168c2cf8742825f191c3268851046a17fc2f8412d8b3a04b440186b7025d1d0e2d485730af2213427e84f1083e10a45ec885088df189c167867e825f167433a86e510aa1c5435d89ff06b20e041b6881f107a0b9c618412d90921ed433a86e50d6e215438a86bb130e0d644ff412b81f203c43d34129867220fc63a859d0dca04ac425812d039e074c0ea812f03b604a4401846f0e861adc33a88550e2a18ac40f8b9d159d1d0e24f89d288df21243da87b31082211c0e0883d0d8e127c5a1843b0872102c3a18579174a139c2638bdc825b1ecc4208847025a317c63c846f083e2bb263cc6230c4e31e442a4c5f893e21243da859d0cea1b9435b88550e2a16b42a0898710052bb624f8439086a16b42d5867d00a211ac2bb857d17b911be4288235093e19f432385f8825b127c32685ad0b56274c340846f0aee15f4166812d15da2154315854117392bb63d98841108e0e241c9883d103e2d0c169861d12c904b62ce812d10061504204c6b710a904b642487b50cea1b940e0883d164a0e741f886b70e2904ae24f84310f6a167409384cd0a2a317c426812d0bc610b40958aed0b55) (q (ReplayFast.packedGroup 6 0xe8e2bc8cd6873f0e8c04c89dd18fa0e7c44043a38136337c66289dd11b233a4480864d16722d5c37786c30d8a0e8a674c0670c020b8c18089b704a200bc3cf4cbd997a277a5b6cadf16da0c8a65ec50500ce0ca41168cbd19ae15e44af8ce6997b32f40a280ed19cb03cc4dd49df899a300c4ef80cf0a1e0464193839d085a254c637cc05147b1ab463749df899a143c08c8329045a300c21689df19ca26ec02d8145039e28f429d8ce7866a200a51eca3d0b513396266850f0232339407680f3065208b44dd4ce5899a143c2168c6099c70cd4428439f8d8e0e7a630c11918960c9c1948cbd058a05140308c610131338635b850e99bf0ff41ff88ad0af2139266ec7470219336e210880c99b300f402084ea99af0cd44264cd5878e0c8c669c2bf069d30de0218c3699a318f45844ccf97c220f2664c3711001125624a81c30335203e29d880e88f722642bc823508f5300e664889b1146300c44c8579046a0ca41928103073a333c28589dd112d333e44c889b0a1e1adc56188a099933324666c335109d332e09687a6999308d419a8857180621342bc847a97bf2f7c4254cc781e61e9a23dca190d5a11ec1944bdf8af22f7c4ee4a19846a28644e144a183ae12823bdc77b0eb12f162bc8bc49633122458c4cc5807a010453f87c89987166427c49bb866a1e9a4d8c9b110aa0ddc40f435d937620f41ae881e8e9b10343a68a1a998308d42fe85f4997f2adc3c086e8997b04ec65b4cbb81da03cc3d84cb981da03cc3cf4cb783d222aa4efc11d019a277c6354cb5805600dc2234cb3823213fc391842d00ce25e40a580f7196326743cb4caf9402317a656c437013a014a2cac5950df532ae10a8830947f1fb42068a3e968f0f0456f8b4698ff002c00a8c7e99531c444a74ca7846a21da2cac595013132960fa88ef064d328e17c86a8994308d443b824e993f01840a64c9d83ea078c04c4c9b823226d264cc063029d24a62fe8928990f164c37b4c7f80261eb208bc149029e045c030809898f307a404c479b85c6248234fc1e90f3502de34f80b70d41319e11b85f498bf312c47388c480af015c0a74c2d80c630b261bc063013130b60f4814e984f016c578814b11d6302e0198248980f03b43d44bef8bf201242f84b8997de2e241b9887497df2fbc4504be197c22fde1b8835b100d2fbe1ad888897c321d41b28808930f0e544c34b478e0a2fba0e0c09902c22d1a023c1c1008e04ba5eac6b711412ed635b887097071adc4884b6d846202625a5c5fd18152d1e1c78350967b0d9440d4b3b8016004c00a879e96631c24331899a9627004c00a800b0f2d2a6620b84e0952b00543b64a8f913e18dc5b64a8b8c7a12a434f4a539336312c5294a87844629e61ce8322812302445da4a4f8122309a51cc09115291d2e048874a93fb024461b49ed812227f243bc09110ed070604881c0939302445c149b9812231fa4c3c091130d26be0488c06932f02445fb499381222cc211cc09104710b8e04882e2931b024459d494f81222cf2005c0910015004e0488012801b02440064947812228e2405c09110150056048801491df024454c48eb81222632473c091151d238e04889c891bf02444dc48d78122265a462c09114f10b7e04882de915702445274895812227b243ec091129d212604889ae8f8b02444c9461981221f1204cc091013112560cd81a50a4605da248c9b111420df4412446997e2206c1b9880888c718644b2445b816202dc127429b806a1112148c5a908d216aa048c84901220a4213ac64b0c19025e363834481230a6c475809118ce23ba04ac4a51695024613a839d0122124404b8095092a1b94231887d07b22c9422d88e288c7118c13a480f8982124e07384d488c70ed4231448f8e5a1df2228c1eb111d09d613a846286a7256c27c4275812209d44778a2f11c619344a3429b8122123c14d88ef06a6114444a448f8d8227fc1b3884885372124643829b1576235a14dc353112a024433a86e50d9a0a6c38a81f910921aec24784930a1222ac407882b86fe27fa3a8c62317350a6e35d809106a622544ff884906b20df41bf882b101e0b9c5f9829b1571000e001875104350d4e46f83531189237e1b9884886a70d4c4ff809088b708d42fc445988421392228c45b08b2114432d8493092a0eec37f48db8c561b4245bc1eb07dd21962bc89dc8fe31ab459c45f7820613aa0c4c38f0dc502462fb809111ce123c24a889505ea1a9438487130e1e23bc46f88eb1092124422c845b08a20cbc19b88650fe22a1c4d28ac51056150429c88b711ae0e44391818911b52a1e248849306b206243c388da8adf087c5ea4289843e00b4151427189fe13c20c4c6bb13860e740a1827107dd050e2bc89c317c216a2048c8e7051211645898b470122118c30b81890d26050c47182eb051e092a1a9c45908b6124c22884950d821aec32d8b0711dd062617581890da2212414dc35908b2116c228836706e631e432d409191ce0a2422c8b13168e0bac30b80911092062419a8337112a1fc436786d104e20d641fc41898d7630b447740919092239c144845916262d1c17580910c2e116c228856f11de278c1ac836706e60dfc32d8895116e2a2c11a83b511c60fbc1a985cd03120a6a2b7c70905210a26144856f0db223aa462c33110c90a2641588e7091e) (ReplayFast.packedGroup 6 0xcd46878c4115ca0de4422850d00ce043c08c814d03ee22aa087c06715ca143419a88510f6a1674266842f12ee214c3268afb187e1b1c68886ef18fa0a6c68e80110012033c07f8179021d0de619a88511a1e10c42168a9706f2289466b4a979a1e2b94281837919ad00a628685ff00ce25fc194824f022a0b8c68f89d70ce2347404c8457005212cc54b4d1f846a2fba663c0ed198d3476286887d0292053c08a8c36954b2a945f74d1b8c2e27a268cc5450822134a1bcc4c1084213a4081837892ef18044bb4d178982116268ac5310da531061d08c41073a343c192839d142a335c56f8ae5044608b411a8231085e0a6c19a88511a26211214dc87d0a1a019c606814f029a026406384b3053626ea689c9df08421b9c2f54d11866a20f2568cbab08c22b42687c3350fc12b9637283db1a0e010c5724d0d86721ff208ec11d09e9342e1bb8ac495cb0ce43f04adb95ca120c56d82c3126d342663182e30491341e0218d05866a2972681c2b10bcd060e3218a9a80db01b40c14cff8c7609a414e4cfd8822136a087c6ad0d86043a67cc6c50aee1bb25e5c64d179533de2e686b499e332dc42d4ced866a0cc441d4ce5997a32dc1988cbd9882216a65bc32f107d310619a883a985b214c459c627093e22ca021cc2d107e0cc40214b9781b22e5a616c32f0087010c41d8043066a216a5c6c0ef196d1e062bc8b8c893b230432b87810f4612743974bdf906e0d84411447b8c9a11ea5d7c6ef0dda1b145ee4b0b81b22c2a588c39716212eb631b87ca943305945d4801292f3260c01b844892eb00c420d448f891e10923f8c09f19d91f0608c872319de26744bc40438086215c0218cea8927053c0678a1e88f7179c3558b3886f30e7c194404380862a1a022c7f109cd010e022804306f21f0423d88a1107e124c404846917c9124e44e86bb0f82011467c842f113215e424989df0206044408a889110ca225c6788cfe86f3010c0228baf189625d41bc8bad185a040c50c8cd6975f010c1bc804317be01146258baf185a045465e8061188132f6616811501ea053c0f48c41813231f465e4c2d81ea052463c88aa975f335c2bc833510a2212c42a89df0fb621145d789b100ce31f43a58cf71882339408a8c2d013131064ce8cf719ca052a5efc04519f20de24bcc97901ee10121bcc33510060de442a4043808a010c3e08bdf08f725d423d4bdf907e011444e8bdf085e226462088090af2277c44887c1101e225c67e8103022204542738cf10d5a33fe59c889e99fb019c4ce814b12f232de07b87a8988315e44ef8c411121124e2bc89df1122019c0a681e903be2db41ce84929883019c620810313ba1adc44b49df8842277a620ccf7133a052c07987a897bf011408c8a2519f210b44048067029a073c35b84f5112e15cc620404380861adc5ef4a198af2139c3568a1897bf01146258975175b08d466b833517bd25d611a8119144a28ac53a899d184e1012021c6b7008a010c67e8ce30b9a04645128329083e088c2f44043808a33e466b8579085e1adc596804300ce2eb4081811513ba139c43f86ad18fa25d447a8b3919ea23da5d6ccb70299010e596857919c6312c35b8d0313be040c210832710f60f241e3838f01320e94021806101da2eb267cccef01da33e2678c0670c020b8c4f88cfe808733c4021814a9a0727742758421118d3406300885299eb180467a4cff936e266267eccd70af2257e19a884b12be200a67dc4210af2277a67cc11919de28944ce80f3080933de08880ed029531c6638876c93bf17dc4ef4cf5896a112a667c1b509cd0d7e1af8cce99e72f944094cf18296052466a80ad013133be08c814b029202b44554ced814616aa022c04510ae0114675c335114533a610e824905b60ba404c4ce1922e315441c4ccd81da1e5a603c15f0199217e42f885298070d7c1ad880297d7001402d83a505b6087c5e1c231049101160228a87999a226a34fc0f30d3d1f5e390875504511a7e07687c287470d645f2439f844631a2022cc03008a0e7c2b9857911320464282842d09f10e7e0228c03113a0e7c081811911320e8c44b850b0fae22421d1c9dd11310e7e022883f180622741d18809073e226434f88970a16224421089df89ca1ab435886ed150e17a234fc80f11310e7e27f839f112d0e8e02287c11806227434f889709fe142c1d18899112221d42108b27073a0c8c1118bea8d3f011441f8c03113a13341cf88990a1e019c249839d13220c8c11887c1074a1ea407689de8927019c3e08b2713d621d444f89bf0c020e944e282e301321a7c4c2439f945a0e7a1d2c05b01e6277a1cfcc030a0a10b43768a3d0d8e21d41cf88090a76124a1cfcc4b137e28541e48099133a31e41cf8c06874703d463c89bf064e0f2404c4045808a300c67083a5020604641d1833510a2211442687d7884213aa1d2cbc3008a300c674850f074632f41d280f518f226fc193839d0792026453287d6874b338c19a83a4997b0cd465e4bc3808a2f0c670c50b1989319635b88f4978701146748ce0874b1ecc4208847108a200c426842103b22f0c329865518ca299c2508291074933a627f8cc5866a212a65ec83d165a213263cc06103d20512630c39d1429277e0a288d983be31e21cfc0f318c101164ef8cbd008a044408a8c030a0a040c671813b073e)))) (q (q (ReplayFast.packedGroup 6 0x21b411680c299671c144cd40c390a2033c18a820b042a20cc17389c70186092a632c85118ca353a657c3b50f09319607b80ef0f2e167445b886d045a347c097804292930e443e2868d129130ae1f98c2b07f107063e281c098570be43e24bf398ca24422cac8df0b2924b61ca8bf2916f0cbc42841b390a206cc3b0c32f10d906ce0d983b18ff20b6619b8850836b12d404786010d4e30ac69241b399c622740da83c112260ed444286c7116e205c428836505fa1f4c477809b073a19d447087d106860abc0d9892d0dd506d6671889d0502244c0da87d319c6227417a80670c0209444db8989193a0fbc1d8830105b10ec6149802f04410b663e98c9d139202643cb811500660512140c709195d06d646688b7102e338c44e831705ea214433a88e1116a1f4451088f5196623fc2bc84a1050222140da86bb12221c3c1c48c30836b15e425089c3174a2adc1d881d1036a16ac48d8291108632fc219860885032144671889d0cea23843e882fd06ca295c3638b33055e24445d2872f01161c3c52c87a30ec220cc32b82d9042a181c12c8280916f338c44e82f503d63544582888512261b1c6668601085a22dc1ce83bd13861bb447f8573023231ac4ce8d3c999b338c44e82f50fa6354c4c489b7049e3554477832115aa0e946664d5599c6227417a81eb160a22dc4894d5399c6227417a81eb160a244c3e9806111de22de45b8359072a0e4448889a5106535461c383b5116d353e19b87f89a9b0bf41a4469d8e120bbc1c8869c956708544194a838c462a0a4b4c6c712d11a761fa89970cce1a8435286fd0ae61a7246dc36b11b51276373864b0b5216ac296849c8d3b125c34e8ab30b55352e2a386d49a930db43694d4785c20fc26a2c09b094d350e0e885a89a830fe41f983bf14710eae2a38b0082a70eac0a94d3f99c6227269ec3a50f2d2b7e1168adf18bd34ee0888c7918bd27660b489d8891f0e2c24781a09a73188c2ed4d378bf619743504bd397a61772518c0670bfe09323e0c06709fe1f024fac4f113ea164c02142758d8e096413a447f8a4a28c2018c03108fe107269ac2fd0d8e1ad2089c11309ed34262a08d0892c30f044b04c3f87f20fc40fa87c497fb07d41fc4b3d8d6a2bb426484c7157a2ff461f4ad39a6a2b4c59e4d3590aa0db44014d3384062fba0c1c18310492e1e3638b869a63198c62d456f8c2e15ba0c1c63b030513b6276842a9a1318ac1c086d68f1b1af430f86ce8ee71dcc3c64af3896a1a9a52ec74b0fbd210e2bc84ea8d1b0edc57941b387560d140d986ec84fb09f434046498c923422247c38b132e09843464469864a27ec473439b907e00cc1cd87a901de29721cdc6b708d220fc10e839b01ea2972234c6b7114220fc01980cf04160cdc19787e710b603bc07a87a9043a0814412848f08d2228a247c84313c221d2234c8a108d22692157c3a906860abc3754109898227742728109091d34be27384e502162c62696c6e90dde0aac5df400f845a003a695c631140927364e688a1104a0dac43a4be78da61b5c3608be6824706ec0914cc983ee3274021446b88d6176a3d0c48d0f4219621fec3fd07fe13a2137c26f06ad2f3611a8bcc98a718c46294c018432300249bc93700f202621bac3751992207a1bac37506de200a688c5370a561344688494992920262694c413125d349e22680490889349625a89ee825313e4094842c99fb14dc67e4d2385f60bf442c4d21837a0f5220ac1b70829347e1e583248587184c161866e9a3b0d5c0e285250b2d25ae292896a8c6b28bc33745438a8618d25d5c613175518d631a86d68c53150c3144d158d7e34525a4cb490d7623a2688cabf0bbd095e182825713b501be0b481a300de067a5efc20b131d27365ef837713992e163a58796943314c45c24029805233124ecc8330e9628643cb41538d8e054c2be89d915910d563088354979f17345e74d098ba6179267fc223160533d64ba84e09357019c30089aa99db180417189b699d307946064a9981ee2a6266ec11914e610b262cc03708051c9e3938cdc984718f46114c4181ee005a02bc0f700ad03e63de884a81e303c407c87ac8083010401f85e8987f18bc2ed4b79920604643fe43fb87f610042ef41ff986e1112001c1ff0005043e2088625021d036e2608b78804b036c0124c078c3a301a523c5ff148d0d7e1ed835e984f11d423b86e2804b103c012449d891a1272610cc4b1a112afe2008abe800b00146134a4f9896293a603c6c918b10e9600283a4801f003c6744a478a0a291a5dcc38d19fd2c660208b1880cb019467a435f82f20d7a50cc38b14312b560fa8ad492eb11fc4ba4adf80c20922552c20113b5231656f88c4952f150c31786ce952b004c0058a9490930fec20085da80df01e4424404f8d4e1aa431b8672804b01bc10b804f00491ef619c802889b3180417183790462092a08dc11b180d0de630082e318420262087c7bd09b100a66768c4115ca1b942668d0f066a1ed4087823506f200a4422487d94ea23ac0a64379846a0cd43da837910fa04645158a751836309c3d3487d86f208d419a87b515ca335c50f80cf154a1b1c6888c7d149e21f44bbc061029d0de62188235066a1ed4572850308563304429840d154a1aac36385db1a22189c1948a4f103e044409688a70f4d0a6e1688bb8821f) (q (ReplayFast.packedGroup 6 0x18402d879711de1e12189c30d11ea025c03789070762338c44e81f90fa6023445b886d11de04545788149132203bc3cb430b99c622743e98a38812f0c2c671889d076201bc48383130e2216ec4888c65012d0c4e1d88ce3113a0d64037890703f221443e983f907e628e417383b910660d8c442430b80de241c1d8850911ea0c2c186cabb12210c2e037890707622144197886d0a1223d4671889d03f21f4c38882d9110a0bf44c3881701ce0c54037890707622144197886d0fa6338c44e81f919522aca16cc389187e0fcc17987c484a71b0446d41b3859219ca037c8511a9e21443b08253122206cc487806f0a5221443118bd3061a1b5a129c7d310a20cd444e8253119a0aac033806f0366167416c891307822d1c382815d0df22b9c1ca85970126078c08a8c0d0cde051426f8c3a85b31f4c4288335113a094c46682ab11fe06cc487806f0a5222d43e8857905b2040c4ee88f50ace158c2a988171626181427385a70b521ab426381d1156e230216cc7d310a20cd444e82ab11fe019c0378529131632740a2814d019e137c55688f48557019c08c8ca51519094e4288335113a06cc487806f0a5210c424f842d0b4e15cc0ae89130af21e1c47f415d87820572087c393114a273c64e40e1876a0d3a04bc8510fa60d641bf836706fa0c2c40b40898a722682037c85103660aac40b859d00de1b3469f8337065e1fe443681eb011220cc1be82151a5502261c882e7132901be5f981b3121e025c0378537021d01be42881b30556205c487859f12220b6404b80e10422086459a88e1116a1f4403784d7172e27ca037c2ab102e2444428859d0dca341c1ca820b042a20cc1738a0d0422086404487d3081a17642eb88cd04a618ec589806f110a34d419b84c10ff20c4c47f42538556205c428859d0dca341c1ca81b3121e238445a87d30fa2250c14e894904a622143638b4316662e54535867a862707ac0338505029d038642881b3121e2cd42ce86e51a0e238445a897d168210343bb842508da2f1447f409790a206cc487859f12220aac40b82d90b3a1b946838395011223843e987d101c2036407487f903d6067c0d28151035a025c2678d1109a6104455f85dd1a6a189c185c8851066298c4a4409782a221441898215061620cc03f808108a227641ce80971109167e29c86230b2a2f4c18986d685b3244c42882ab102e34fc1ca82d88b2b14e454142ab8366243c428808915ca23d429d833501ce22745858aad14422cd408788ff119a0aac4898d4f0b3e244438288510a0a2a4c28281b3121e214447088b50fa61f440e781d103ae118c1528c990b29118e39585a112c90aae42880e70a7606cc4878a21119a2ab447f810f166a290447088b50fa20cdc3fc850516b607440eb85a517ba168c34086eb0cfa0aac2314b5b90a22a4e2d48573065e2a4c4364ae58b3e2e0a54fc49f182a1e042bc853f0b5612840e88bdd1a5a1a022cfc1b3121e2144061c6230a820dfc36b409f993a04ec4c540918f0a1e5a044c0911226214406188f50112027c40b80fb066a203c44e88ff0b3e354c442459f90a2295c488839305b32d1c3b0409f8122244c06188f50112033c2cf88ff0982291448882d90ff234fc17387051259024606188f516b615e447f809f012216b429d88170b3f214419b832f0ff221b408c80ed01e632c2236c851065e25f4436840d119a0cdc3fc81eb153d024606188510b3a1b9468381b3121e23d40488b5b0af223fc0678b3511c222d43e884a50b3e2c2c23688851686230439585a198022cda236c851065e21b464d8d4e813f214419b80c311ea21440d9890f019e2d6c2d084db1616168c048859d15ca2cd404488e1116a1f443fc8bbf102e2e1407980ed110a1e5c5a181fd03ba027c58d86810c0e11b46944bbf818623d4067885116b6168426d8a41039e02442ce86e51a0e2cd404481d70b3a2b9413b81b3121e238445a87d1157624441c9888f073a1bac3288bdd124e11b458d4b5b8122030c428859d0dca341c47a80cf0366243c59a808911c222d43e88b5716b6073c2d281db0ff22efc0eb8816977f0e445c288850d8e1bb41ce888e8b4b2f743748d2d148216943404b5b8366243c06188f510a22d5c048859d0dca341c0678b3511c222d43e885a90b5614ec2528817175e2f7437486c7177e22141d6804710d90246061885111ea0224599857d110a024440b8b851a9d2d166008782812314ec6a14089818623d40d9890f019e214447088b51066024459a8cbf110a34fc69e89110e0a244c3138b5b066e1fe4044857d16ae33343ba86c3168933364288777084a2f146aa40898fa222d447088510366243c19b87f9166a022466685791aa933365ab8d56811302246664d5797ba34b433f4b5b8366243c24f8d3d12220e244288b3511c222d43e886830cfa0b3416782d316b615f45e381cf07de0ed43b04b5b8c962d6c29b8bdc997f033c65f88329a7b06cc48788510a720df431586d6812320cc69f8851018623d469e88851a9e21443e98091102e203c6aac8ff1aa70cbc64d886c9a7b033c65f4ccd85a62c6a546c505151932fe4288a1386c60bf450942ed87f20fcc17687c498cb21441b3837d06fe22144198817170b03b40798b8481872144632888505fa06cc16c87f901ea03bc07b88170f2e0d9419a832f113a) (ReplayFast.packedGroup 6 0xfb468f4a0b90d60cbc42747f78fee0cdc42748b78d823522346c3850d19125600380f300fe12523b9c60118490a7e505829e894f08bc45b446788ce01543b984a6965f1aac2ee4b2391de0c92418c831109d25de0fa897695cb32341f881f511bd2b4617a89d892472b4407048319062248c572890c962717e43324ae5869625c61be89a4924725c4197886b1062248c5728115069625845758909046a0df419a889b025e2b744414aeb916a1e6c033842a95cb248c197879710d5258608c8796924725c4197886b1246258419a82ab113525864d4832f10d625c4491834b10622584575862b15c92bae197886b07820d2c567888313361bec68f8bab1a392b96140890892c30d2c1be8709121218ac1e0878506961b5c56788831a3e011c62f896107da20543e1854711e6142c02b492392e20cbc435834b10620df4465833515ca226c484862b15d623f43688acf0d56220c4918a3a95d70d2c64d8acf11052b9e1e08a0111892b9619a82811135248e1118d1e901708d44fd88ef1065123e4918098850f202c4a3828702c2123a567c367125529be5378ab383c62252553c42902252a4e25e86f692170b441ee465d8bf617ba27ec4fd0cb90d2e427890b0d6e0d2a541c5ff0c2929e62fd870f05ea18dc2ff86a094eb26e40a647c18f8210b43914a438cea2d7405b434b869626a619a889a816f12f42fd86f90dee1a8405b81cb11c60aec47383d486970cdc1a549a782421ed60e381bb07e9124e3e2835085730e241da834f14060c2c61882b9134d0d2e3da890b0fee290c484834b12920cbc4358851077e045419189a919fe24321a5ca7b14da220c17e892d102a0d2c47980e7148624241ed8a7507ee0e741e0890d164a124a53ac9b9131608c409c824904160c52521c8f3065e21ac17a8a6f14da220c17e892d102a039c5214a7380662612537c98d07e20ef44dc4a6d87122762535c83300c223ba45ec8ef07ed0d2e1ac836513b2220a140c3c10501056e17e80e901ce036445e815b06951ed63da8971866e1fda3daca7b066a226c485897116aa124c47987b511fa13042e68c551a6a20c4087888294c70f94195894894b719342108bdb121d1ed664d888318c22c92249c89b11e60cbc4358239046a07d403083290f6a04642fc88fd0a1e124c4654a4987de0d440b08948919b08d44664a47822a0262521c359072632ac18a4a3986ca0c52332c23900c61ed211bc237154e1992518cb9701d22afa517c42114fd0fb61f68cd31371283617689d903c6251a4fec2f315110c2e1858d40930f0c2c4c342d986160b62155c30b0555043e185810e813f0c2c04f42ed86160bb24fbc30b1855070618581c08d3b0c2c34e448f8616123a4f9c30b1991236618588d888d30c2c23449ed861631624ecc30b187d24de185893690fb0c2c43e49cf861633b21bcc30b06f1136618584d890a30c2c42849b98616327208bc30b022d1e6e185879a8f6b0c2c3da49af861627f24d3c30b13d921de185887693330c2c4dc4673861619ca4cbc30b132d264e185899284730c2c11c42e386160b8a4c6c30b1319253e185894e8f9f0c2c3e749478616251a201c30b08051176185845c932b0c2c4cc445f8616117a405c30b1015114e185845291df0c2c47748eb861623aa473c30b11cd238e18588e291bf0c2c46f42df86160b7a3bfc30b0efd225618588948f8b0c2c3e245fd861617f204cc30b013125fe197885292930c2c51c4943884232b2494c85b100a01ec437457d8afa06ac2d449218d6e025a489ca250232140c66149118c0212d45f4490f88421934567810314f22f2a483c66707861bf22f1c54701ce0dfc52441b38bc606ca0dac5e3036923fe2f18b228587178c161406f9a6e01ba47acd3100dd238652d806e91b734cc03748cd946201ba45bcb4b00dd04a62f18128916b2f34037489d93ee01ba43ec87d00dd013e2f1804e910b3304037486d983601ba428cca700dd20ce517806e902f24a4037479b8f3601ba3fcca7500dd1f4e598806e8fa3319c03747b9948e01ba3dacca100dd1e5e539806e8f0f2fbc037477b92fe01ba3b0ca6f00dd0af62f182bc8cf7290c0374673935e01ba337cb5f00dd19b65fd806e8cd72fb40374669965e01ba11cc23900dd19965c5806e8cc729b4037465d934e01ba119c23300dd17b62f6806e845f08bc0374237846e01ba214c42900dd1866332806e8c0b19ac03746038cd201ba2ffc65d00dd08d611a806e8bfb178c30c45fb8bfa01ba2fcc5ff00dd17d62fd806e8be7178c337423b8bc608ea2f8c5f900dd17be2f9806e8baf17c403745a58bea01ba2d0c5ef00dd137e2f1866c897b198c037442f8bc610ba23cc5e30ce511b62f18602885b178c21643b9924201ba186c2f50d490c2e186830a876311e425e4313884a1dec115430d865e1ed2185cc4b0f71025e19c80288123032423f406f87720c2c037890719c622740488711012e0ec40fc88510fa60cbc4368d41130e0c3451c83df022a2bac674430d87ee23bc030814d018e0c8460580fe86171adc048c30d11ea24441d8885106260c2c197886d0772033c07780f70f2e02441168ce3113a0ec442887d3076a23bc44280610492082c4f0409187620c3447a80f701de02421dcc06f120e338c44e83b103f22144197886d012e1f4c0a4814f0222))) (q (q (ReplayFast.packedGroup 6 0x10444834b4b896207b428685ca9693198c04c4b4580ce234a3d0c631125516fe38885be8cef252417981610925182621085cd081a345c53f8c690bca289c04e8435036e0acc30486770f412d0630084b108992cfe54681190e3622aa59ec71b013126ce11989b28e5b08d4631879a8a8b10342ed8c970bc22e4c35885d1003e035c269872d0a66151439f4b318bf608d43364b1f85661e8258dc4d309b6130c26280e5099e083c4834b018bb6039406b88fc95f304440768c7902360262572c0f301da1e3a569c2e30d492b4608a8144957f1aec3698a550a5212dc5b785c6957b1f141a74aa783ce163c0214a9f85ee06d2495c36b12552a662e28475008525762b9895d0b192a5e1c089a494f7121453d4467842e103c2ef41a7834e2522057c5cd0136189c4f485db0d06082c10b8467086610c458b846d044602ba543c8ef03f60c2a0abc15502ae241a53dc3f107e6079c4a44a6f878a25224f7c2eb13dd28c6151829d015226f60de89bc94330db449545018a02170216fc2df0d49283e0f381fb0131283631e8bac94171804350426b8712323c2b6826b038127f6258844a93f312dc02145bf896e16fc45e49f3896e1a924dec2c1013120c630088309353163437d42ed870a0bb41f881fb0f89195e3ce8656931b04640fc814d00c623bc50a49658a4a16623fbc71103f6079c3fb47718d82222a01dc771007524be32385a086970d2c5a24927869628c2489c34b153d118e1a58462921b0d2c59f490986963442483c34b125d23f61a58abe83bb0d2c0ee40db8696036a479c34b124d23b61a58ba291d30d2c5f148e586962c7a46ec34b178123561a58abc91970d2c5bb48c386962c6a458c34b16c51e661a589648f130d2c5ac478386962d02227c34b089d1c7e1a5871e8e530d2c394477586961dd239fc34b0f111cbe1a5872e8e770d2c39f472b86961cea045c34b01151c9e1a587828b470d2c3954583942a0efc489451d895a172a242c1fb11dd06be40280e710cd00f601e81af0e4d0d564908a9a831729bc4c6416f8966111207ec18b005a121407e816f06aa004a28dc2f507e10d261a581d703a2168c458872f0e561e642c1851b166a14741a480e501ae3242458c64f059e1a0244dc5391601224e29c8be69107079c04c486b933223bc5284863896e237a427c42917e9211e2e280b50b8120c625886a886970d2c4234815845e1a7a239c44b089211cc00547f78132225430c86a68faf14340fc85ca855f1b1c157403f807e1f5a1f6c60107d91fbe2828aa68f9b07d44fe47c38e12241a38dc08f13e51c6619e8ad28e2b142c54c44898e1e12222cec59d0e291c5e2ce87168a1f167428745158b3a1452288c59d0a2115b62ce856c8ad716742b547138b3a1c622e4c59d0e3512ee2ce84ba897f167425f44b98b3a12e22ccc59d0b31165e2ce85968087172402145c38b86010a2e3c5c7008517162e280428b83170402145cb8b96010a0fbc1f7008507ee0fd804283cb079402141e783ce010a2c3c587008515462a880428a9f153c021454d8a9a010a0fcc1f9008513ee27d80428a07140c02145018a02010a286c50d008516e62dc80428b7f16fc02144b7896e010a2dbc5b7008516f62de8042896712cc02144b18962010a2dac5b5008516c62d880428b1f163c02145918b22010a2c5c58b008516262c480428b1b163402145b38b66010a256c4ad0085157e2af80428abb157402147078e0e010a2adc55b008507b60f6804283e307c402145618ac2010a2d7c5af00851c4638980428b7716ec02145098a12010a2acc55900851c3638680428e071c0c021470b8e16010a0f9c1f30085199638880428a0f141c021448d8bfe27e2244c7010e1a341a243c3890e1e2b421a5c48d09120d2c24388c30bf2199419788628d3f10a42d2448d866a224a244c3370fdd121e2468489090e2d2421a86b7081a2352246c69f11aa123424387c311ca19f431186b711d11f0e4768337065e0cd4431889305021fba34fc489090e32121a5c5cd069512561f1832687db0bd4530434b891212342f2433b870a28320bfc70915c9010e3fb884f14f6213c4d4817f102a20c41a58043067609dc5cf81eb1aa20fbc24a88ef0f8608b457c4043822203b463c8d3b01322db41de804286970cec0bf8815106209dc04981df022a0e941a587c30d3e34ec0218b9f13790d2e08a821d13222b7c1df8042867720c442782e905ce226c021832d18be21aa184c2e905b602620bfc17f150d08064dc8231141e262a0bfc7f70696282c41882e702fe2424100890d07820c244ff86c111060e141f6430986960dfc427420192120d2c36686e515461c541ac836d1862220a0bfcb311196282c3fb883105ce0f6c1a58317024e237445887cd0502243435d833b11e6213c1bf86d313c614d449a85290a921e0c3b285cd0f820c2457688fd080e176417f8a3b062a2cf4067817f040213846a6809f114a220a3b2ca6b07710c263fb8a0b069622c446e8127062e0f6c59888cb067623cc427837f126a1aec3e685cd131e1f041848211167a23f219dc6bb0a8e103454b878d0da628643c1837f0eca0cea598c83105ce282c3fb834b00ce2cc448486010ee626dc10f87c315761eec4794b3194161fdc41882e70696188c427837f159e2a8c441890d070a0ed41f6c8a513b2) (ReplayFast.packedGroup 6 0xeae37283ab00ea2004118894d137208b41118239142e0534606811102320c844a48099085e23243cf83ef00ca297607b892f806a111449784b2942f019c030886b11910eae03a8801046226e41d589af87ca05321d5c239086201d44008231129a033c4dc822d0446049c088811502320c844a4879f19720fbc07b881306b223c41d586db118525364dc8977148e0522400ca6304920f9603088ef118904f609e88d10e1e199446780458af2011209ec13d19f61c44400413d99f6199203ac09f047201d409e85030e161c4428685090cca16f41f283ef073a23bc1da8061151209241168321028a033c0168801122626bc4a688c711ee296c47d49af95ca03b435d8afb002d25364a6861b103a2f2c40c49139202241459288808c37253466d413d813e08e409e861b12920bcc531811518be21ac1168243028a1dae287869b81ee0faa30dc61b047204f403a809f07de23bc030846d04a1186e09e80750472027c17a8c9502fe1c3c47780610492094411683210d360514544802d0d720fae2168723122504f609e82f50ee504f609e83e585e60f94462413d8a160aac03380750472027c1ed812707de09241ce88ef07820ed41908223045a2b542ce813d07d6186c4f58b2702f229921f5cb4d11f62b943ca413d92022c0c48240758472027c1ac83eb07c6285409e80670a16143461284410ee60924111822d125e317c5b987051512040c0888075131a1dac48089030b3e213203ac0750f4a005c3d8859f0f4d1dae4c689dd0ae61dac4a2498d91ee204447c89618c463132497c3db0b3a0e543148b4d120a23ec3cac80f103918a630d8b031201186e2bc847b11ee125640c880f10a5105650a83590472200420a89e3158a151c24a89010c56314224ac2390842285c53f44159a2a241448b88bf1a2e1084314861b0eea29fc3ca8414827b0f8c50a83eb06b208e404f8127092a044408a813d049209441118231045a1d942368099160a1c3c34d8a8911c601d403b88c3125e31a446989a5105124be679890490a32d743328850922703bc471c79f0eda33ec3c748db8a42165a461c10316f2234442fc42114761ac42744851942a2dcc191859d0446142447d88f9118e23dc47886bb1a262bea400c9151232234452d89028ee323e407b87b08ecb2d74286846c8e27033c44d8cbb12062154407881a847308d4428823914d6092211cca6b047207d410582351066281c1ce83c11002087446d864710be1adc5ac876506160d6438988c315461dc44ff48c3904624623b2c8510eca2d642ce87130a12053c067882310ae222c4f0891890bf2d6458987131186208e3758b2f0d8e303a400c235140e20cc1e0832902220e7411c81f5011e082c428876516b22c4c4008033005e087c413814f092e201c323867108ae118425c8a090a1216e40ce885f0cfa230c31386eb0d8e208a461c8d311f6274441c485f919e214c48088f717fe2062403c2350f0d200622f86710f0d1e061ac845d08a608843c78aa307262dc2389c8510eca1c4a39cc2490402018445e4713846a2d64443896110660e741e089170d8e1bac33bc6470f0d146e0338b13131a1e14217816f11dd12760fb81e501310e8e37b86fb11ce238c1648d20874307dc259804286cf03bc620431d8b8e171425885128637115425685c70396166a18cc7e106ce1ff2143c50d15390626197810a81e31f943ee8a5d01e1042e0c4810b075a0ebc1d383a1073a138c37288410f66215441e883f0d760c6c42283190b3a217c42987810a521504296853d10060e1c5d2849d17ba073c5ad83f511860a1c315881e86330c6c42284e30856062442a810b074220fc1d3883d073a0c6419987e105ea1aec63485fb174a191c2f78233137226bc1f783a310050c6e0c488550d76042c1d0883f074e20f41ce85790dca0c6c42583330fc2019c18e885305ea1804612851b07de2d7c1c28a728a37073c0f5893f10050c7633a89ff0b3a0d644ec83f303830b844dc418982160e8465b810b073a0e841d3831d066606240e083ad0a360cbc41e451b8af2121c33b851b0142130426987391a5d19de2438389125e206429d851b8d6e23da148c19f005a06820e0c7e70fca1fec1c4851a83130ccc18e810b075a0ebc1d383a1073a15e427186e50cea0a4404d8b5b0142129429486810b561a0c32381cf03ae185c0c486770fca1f741c4834f03820afc3c3418990ea1c4c0c488088cef201c1c483ef111e19dc3138800900f201c1ca8451181d146e387851a814302842d442918af233642718cdf12262c646978a671732192c5ee88c10522169c29f81dc922715e466c84e319be244c0ee8bc6863b0ccc18e4a658fca21d4443880705ea1c3c496431d865e042c1d083a70af220f418e86ef8fc21bbc41f431d96060c74022410b94ca0cbc085831b10a9042e0858333065e0cc43f0883f187a27ac41e86ef890e214a085c32f0dde2114198833314ca1f845618855107e1ecc420857913ba30f4085883d0712121c4298b570f022ebc29d809b10061f14497c1eb14910c6e35d831a8ddf29942bc85f9178a1bbc20f892e94cb0cbc2bc884b0d6e299442a4b5f80ce142c0a740a18142169a5aec71103f20fda5adc5790fe129ee3328a7b06152a1e17a8a870e220fc2543c711150d2d6611a812e814f02ac053844696ab)) (q (ReplayFast.packedGroup 6 0x8a43ab87690f3a19643648259068635340d883b2894308e4482848b850211b20a9c4c70a9608e4216872308f601d410587130f9222b43cf884d03fa0874417846d12e2173448184870e1e261c440881305fa1b1c1b18795055e054c18a898f13d22bb406a840b0c42122c39284a10b451e5628487948e271b942a58239085a1c8c03a8241048e1c4c0fc85090d36303407a879508ba166c3ec890f002d1f660fc8b5d0e2227e4477479583f201d41238239043a11b45ae871111de12dc3c9caef0b951c4e67d8238898f08e4216872308f601d4019846d06920a0434d84c7109a33ec42b44c7847210b4081807508da0a0433a821f0e460904389890510721dac0c58a4d098d1dae5a78c531231131e11c828100ea1734210821f107222fc0178019048e049c0c583f706b20e7447783b50136209c445849705fa131c3b587930d9209641a1479388421c9c399805308711dae20586330bb5131e26384e88e732e4458f8aaa8e2708e403a821f085a1c8c0938cfb105e25c435b8b788d3707e4284814e88f7231c23d88448a970444077834888f708e4236828111a610b439188c900ea0904105812f10f60bf45fc847b0eda08743c28829073a23bc1b1854b030a25da2a5cb270a1111ee03a823908da0a04469821f105225c435b88d086cf262c53a4349931626e40a2429385fa28e2100c46d136d064e47782f300ea262c4dc8201028a00cc54387110b7e2a2414981930c91080603a823f00c223bc19140758a961ce41118239069201d410082ab142a233c1ce879084030d2411c854b08f61dac39c8223040101d61a482390a9611ec3b58739044601d4100c901145a1e4203ac2390692152c100876b0e260514067814d0e7208b4111807506160d643e08503142a0e7434d889b0c360d9a34dc79111ed0d9e218842d0f221e4c40c43498472152c23d82010ed61c4c0a280cf029a1ce4116807506160d641b389050fb222fc42b891715ca207415587c11936140c46988fb1116127c44d853b05fa24644a785a70b5a0d2441c454b88f608043b58713028a033c0a6807506160d641b3823905ea0fdc1da869b120a215c44587c10a060bf447d889b12320c544a7854a8d3708e41b3807504020c2c39c822d0ed61c4c0a6814505ea1dcc1fb83b5085a0e7406783590f2a1a6c2f5850f118e226c30d879310191e561b3807504020c2c39c822d0ed61c4c0a6814508f60bd41fb88ef073a0d6428185bf19722a24409802d06362afc0438393120517ae21680cf0d3617ac28747938a7628f426a45eb8b9a28f4602887f1a6a212a23dc2010ed61ce41118367047211ec24a85eb18d2234a2f5c5eb04021dac23d84950f2a1e4c46747958f2a1c4c03a8201061608e41b387390ed605140a6847b092a0c9c1ef88ef073a138c11183590b7e2a24016831b18d2021c4068393157e23423cac5eb00ea080418587390ed61c4c0a2814d08f60c9c1ef88ef045a08c41d2819301da1f342df80168f271ce41118c6904711926043831b89060c6a2f5c713040208e41b387390ed6053423d8509064e0e7411185eb0f2223ea2f5c2010ed611ec24a871304720d9c39c8145064e23bc04d83b5073a033c11682230f22234c572888b103a1084260885f08b219242f5851f0f2606dc3278b6a8f23193457d87718d56179a389c739040201d4030824311791256033850d029911ee11c876b0e7208b403a820106160d641b3847b0e26019c0a681450a161dc41fb82f5122e23dc3ed861b09291dc61ce88ef076a0f7c0da8917164e221a389c4e30ed60804389877111de0184287814c8ee31dac19347138e261ce23b5c739046201d43b5473980ea0804185873912920f7c195471380ea08041b38239046208b434d871300b605143b5c1150642280404c471389c611ec389820106ce01d411c8cfb11c6233c08882f515aa22f2389c20106ce01d411c891705ea1ce41fb822d11de0c840308ad50ed6053230dc39519751656638878e88f708041b380750472165439c83f7044608b4477832100c22b5423d814c8b2b01d4100830b06ce08e44a483df022a26441918223048630340a2847b8756142c34d43ab87562b9447d879510ad0eae2bc847a84030704100436795ce01d611c8075100208c44dc861b085e253411683ab06ce1654482461b8232327c4354595819e317c5b983c10e161c1451282f302220fbc481879f06b2226c07b88f086cf0eac03a88010462253406789b9045a186c4618111022a0c844a483ef06b20d9c3b688d301ee1c2c38288c7113623421b3c075100208c44a689b90756186c4618135022a252419083ef06b20264088823909c608b41118773125e1c2c3828595099a015c07a83670ee225843c84595819e1c4c00b87b10b2a1e92389c0f30e262632497c4e3085e29743c748c396e62d140a6461b847201d440082311372088c42f8103135d0eae11c880104460eac50b810310be20041188a17022a026403a894d02220eac11682230472230c07b861a9187138c217840308be1174229876d12222c0c5b4461b80ea2004118894d142e04d408a894913720c841f78099022208e41d584e3085e1b9411682230c36231c3d28773125d186e0888103019e049c5c889dd10ca2ab42b986650a52170c259876d118603cc30d4a1780ea200411889b9135d) (ReplayFast.packedGroup 6 0x1804053894d12ee0ef462482cb09be115c20e84bf0889029e023832b1292093c09e860100ea0874022801701120d9c0888103099a08e41058aa90f0a35441ce83c1014e122c4328900827b011c1958949049e01d411c846d0502011400b808906ce040c105809f813e2c84464409f9642219446940178112011c1958949049e08e40fc801708da0a043ec8b5d0e22166c29088ef096e172a00bc0470656252403a8089002e087412782390c02027c42681b11201027e02281f9029e033c4c084070a35005e03a808903f2053c0198367022208e42178047065625241278045041627b422f8b210eda18042228017096623bc1fb83ef0e161e02044c047013e2fe4044409f813e011c1958949049e011426680750472002410e813d07da0a0428787650b7e1c444778a890636021c49686b8827b01d410e804706562524127823908da14343c2839d07820ed448980a7164e27ac44340a799c2215a044c09f008e0cac4a4824f008a133411c8075041602240538033043e0d24081819311de1d941fb83ef0a1e0d6430081b5047a04f443281b0847b04bc4498c55106d04f63828389072a2074073813c836b20d44808d2b10ca2d3c48a4193840611042878177896e11b2053c79f0112027c023832b1292093c022823900ea029c081813714fe10843b68601050e005c110859f10ca1ec43c78705129d029e3cf823906460e741e083b50f1e21e45938b250326005a044c7a7008e011411c8075041600cc10f884d0692207c0818115145e2524422824f0c0231dc4294047808e01d4118808904720464217822d022227b40818241044611244a680330f3e217c3b6404780ea08f411889b901120c841fb8239023210bc08a8099045a04444f68045099a06d402380a70e16199412340a7899a01d411e822d13da08c404c8239085e06d44dc83ef07ee029c36d8246814f01d411e823113720fdc1f7822d04721c14053859702e605dc1cc821f15761ec20bbc8a506ae2eac58340a788c211742f986ff043e25ac1378398808f01142668075047a022408c8321045a04444f68231022a026411c842f036a04dc4dc83ef07ee09040238395048e1c2c2878447014e12ac0bb84610be61bfc23f88db033905de0bb856b0339091e1fb83ef00ea167428685bd082a1db4101c02f104d06d61238b5c811308c44dc822d04460114266807504720d240a680cf00660c9c1ce88ef078206d41858089040603b457289ed080a117c22e84530f22160c5b482ab048f24442874203876a0f041ce80750446082c55d8247027a08e43878791094102261168cc7076a0f041ce823910ae20f43638afb10a60aac3878719011221520dac327076a0f04477839d046226e40a68075069208f4116823907c6080c42b883d0d8e2bec42982ab036a17ac4224203864e0f8c1da823113720d24067822d008a01d41058abb0c36080c4a7824790360a4c4444203869201d4019823d0482261209ec81d0526222a087c81d0fb6206a022c045131226e4101810f027a1e94088884b0692053406780ed10220eac1238322875701d410583b5052621fa155c5030325091e03a823d04462dcc11c8a1507ee0fbc4788359048e1254428424791f60eac47b870f17ca23e209ec045021e26244dc8075047200dc019802f0692253408a811912920264217824f104e0c8450085bd0a1e2444123410f840626244dc807504721f0408782ab006600bc10f83490d36040c08a89490132093c4138223064228041f78359027a0a0425c845508ae165c2f986fe827b04f44268905105e269462a89030e1e240209ec85f108a20a446989710279080e03a820310ee26da195c3bf06550aae1558509021e152c11c87c100ea117c3cf83b305ea08f447f801714c6266c2ca43b3821e0aac284824f0446152c11c87c10f3e1db442f810306922dcc1f542ab821e152c11c87c1131226e41b38c0d020625244db824f0eda1e7c0a9c22310bd043e11c87c1085e152c4c489b90a1627c46068995129226da022c23900ea09040a982ab0c0210bc123810f0a161eec1d9844506ce040c23a8b7508f6131c3cf8017008a1e3a263c97701ea033c03a820b047208743c2839d076a27a42508627091620e2250c0750416214c44382931031122e326882288f723bc25f878508a511d611c82ab085e142c22284b316450ece203823917be01d20d8cc55105d043e11c807502a60aac3008247048223c447b810f03610d0e2cd85c2821f01d4105823913d230bc31388f9105a043c10e839310fe1e945a3811111f6320c19141b1847201d40a982ab0c02091c0fc849502221e9410e81b0848f10bc01b8033043e06c428587150d3625dc2228475097d06c647b884b18aa20b20a9c0750482091c11c847b02a606c41a18033005e11b41a48281023223ec4788cfb03f22d740a788ef0b7e2a221a1c0751096090412382390f4a0874503882d08da23c414088fb19f625c40fc8b5d0e2223e44778987096e19243e641b184720444515898b06462dcc47889b9073a0ed447d814d10fe33ec363819315f623da0a9c47b0472152c26381530362122c3c7425987821bec1fb859703f106c611c842d0e46128403a83db062e07f410e846d0cea0a0441c88570ed6062c1ac82590362222a12cc075048204ba0d8c2fd0b9a108463485e50566))))) (q (q (q (ReplayFast.packedGroup 6 0x454081803d10ae015c04c80b3003208d42d2841f108502ce002803d10ae15e4006810309ce1ab45d286ed073a02ca02bc005007a215c2bc800d022a0444081805709ce2cb4356883d174a0f1c059c83319f61934680884480af0014271805700ce016c21588450f4e33ec3e840578462001427189d7049a093c10582e30612214c40f8c770f0d00f662f803d000a003408a84e3003208d4575803910a6207c14d86470bad006603080050032003408884e3085e015c4228c69044600e4127881f05ee30b202bc0610a1627c422587a7045a116a01ec0050032003408a811109c6012401e80670a1618042fc885318be02cc5af805701ea1e9c401822d0f0a003c0ec8d1f073a207c1ae890a8167142c03380b3016a11142038417131e1e9c1058ade807b0014372800d022a040c3d984e3108a00f44298aeb05c631a42108223155613ac2bd8c5f0136018439c82490c0e0a3a01ec845001a19d4459846d103e08d462f8039822a0444030812d001e1e9a00cc84b001a04440938029003202ec1908039007a332a05dc019024e003442580050052215c08181110f0a1e9c05d885313ba15cc37f86470536207c096810d8446251411a40bb8032023c093800d109600140148857022a1ecc2718aeb085e1824422809f922200dc1bc4039903e215c0068005022a040c3d984e3073a0f2c1ae803910a611a45758609008d00f600c8061024e003442580050052215c08181150f0a003c68f839d103e0d7401c885308d2129c51780468073189c168890b161a277200cc00d022a026409380291892215a006c327065208c4116800d003200f40bc835f06ea270401c8007013d00f64018193074a04ac04c811b0f4d00660068329045a08c400284e30032200c46c8cc702920514033850e80330d7c4e081b4801b0ca411a85cd065208b400688e703260064425853b03b208d411180051096130447384e3085e0e7451d804707ba134c2d68407122219e44294019865208b400688e7032601844e0883d046a088c1ce8841000a049c18b80bb0f4e006407b814b0a16211442f810d02aa00f42ea8a3a821b28ec35986ab068902ee194822d001a239c0c981d900c2026c4e0883d000a08d4111839d0f66049c18b80bb01de03343dd8151108a217c094857b021a1d1c39d83dd054e0d043578346825324fc204400d865208c400b80f9001a027e194822d04621e9c04f805b01ee0f2459e8144814f2fe43d3400d81de03340e1809907ae1c6c006409f800a215c596883c8073300c401883d1382229c1e487a701321c6c00681b4800b029c01c850519ba0014053809f025100160538119000a26744dd80a7023205041d2813e8283029c1188a06827f029c094c03909fe0014662800519ce05d429d8005066a029c3de811909f2257442b4039814e289401c80a7140e08d43e08141023222ac0f48175000a267420281b1155d00e60538a07046a050408c8cef027e00e4475803304a204a40a080a7140e08d43e08119115607a40ba8005036315cc4af41418072029c08c814d00ce01845038231046a050404c41758072029c08c8503140e08c411a807d1156026424a8141839610b4570407d80c207dc0a64039942a029a002c0a702321e5c50a839d002e029c01c8119133a01f43d480f3101203dc44b80050a0614ec0a08175112200b402d80cf085a13e42b98a410dda169c4518497093e239c44f82f70171001600b80a70232267403e87a902ea28540028235085a28920bac05b151a00e401a87b90a0a04642e68a1500b600140de82230462026405a8445083e17a203ec0a71456088c11a807d0a0a044c20f8b1680fb005c053883f007203bc44b80ed101228ac11a8891085a28945108502807304644ce801700721ea45158af519de08c411a8505085a05d201cc11900b6051401c808f115500e600b8119074a202400b811900b6052c27f8897107e039c28281450362281c50a88ab11d61c6c05489c110ea0bf418a820b042a00e4412807d083105d6677850302322be40668c6b038614944b289c102e906c60d88119002e20fc1028875142a270463e832907920e74451823501321f04030871b112e2cfc0a2842d1122033c6374205836204644ce8017067a0d8c5f08825013e2fac3d441b1823226740d8833d06b6300c1ae809f17d61e9a0d8c119133a06c441e835d17ee027c5f58878836304644ce8a15138231f419483c9013208d43e081b503260dcc0d841b586e203e607c88568363046450a83c918fa026403089c10e3605140d8881b124220720d8c119133a32ec4908ae48327200c6638c7880fb115c23e807d053d04f6323829a821f335c44c40a7909a005c19a8898813f281c1188af88113254c448407585b62f0a023c845002e0cd4448404580b6310a00bc3e5008e281c023832b1292011403a808906ce040c0888017014e027c067803308ba1e7c2608865148a1e3c3d8870504b1027e0448045002e0d9c0818047047201d4105810f07da0a0404f410f811225dc0a781eb039e253403a83670222029c4f68045002e08e4217804706562524127846d088a125c25f845508ae114c0b9821f021e096438285ad0a7614e440d410f877a137c1658273092616b41ac83890a76043a053c017011208e42178047065625241278045099a01d40048205027a) (q (ReplayFast.packedGroup 6 0xe1637d815d15260dce63a87e10c0217f21b8c00d107d0cf62588372801b0ce400687e086631adc425400d8662003441d410b821605fe41f800d06e220ea085c33d10aa213400b883b0216215c0bf867514ae094c1c28803020e07ac22883c511be0f0c03c8a890972115c23b893682ff213400b883b0216215c42a86c110a605fc1ac83dd04ee29545ce43dd86b2215436089a3020d0f5e17783930c7e28c41f843c989621f5a1e3c0150016004c20243bf936e08ea1d9c62b0cfd0ebe460867c8757174c60343858756342452b8107070a20f21d5c803173a0e1c1d2c25310790dd62bd8cce86e712740214371866220fa1b3c303074e276a1b1cab701421caa1afc421174e345a1aec4c119ed0d6e177810686af18dc6684349870a041a095c12b10050d1e1e6834e85770aec37c431b863626e41e18d46868b216c44c818911450d06538826d057e175a195c393020d036e2e6840d0822036a190c337065e1f7400b880486370fcc53783f885d30f6c083814105ce15ba15cc779121906de00b8b47036d038619b885281670ae438783b5064a088c5a38b5914f602cc07082e90d6e18a2059c3b514060c9411882b901c232bc4cc8ae905e62bd41f78173124602a43e7821f01650ba600b81b79496215a045c8550dde20f2020c5cd08ce17342ef8421013a31a42e6820f066210842f282b3008204b4174875907fe0ff40db808a861315dc5dd427f84fe09ec4f442e9884217941598041025a00fc3ac84c9011613a40dbc1b708b10b6e29584d285b3102442542d18d6e1fca15ac4d3098a130c48342b1856a340a114c2b104510aae3198621081a2dec58d40b78cd612f42fd80b712921a820abc3690d8e2b2412b8156853f130c29984d285370cbc3f6828f802e2182140c2d313cd09ce55c8c750fc109be35b825f112d062e387884b065e0cdc433818b0fe5028e32684230efa1de413789d30cfe028c24d872f075e2372137c61d0c5a1d0c5dd872681c303841da8a4884bf08f412cc7f3048f0cdc425423d802e08e64338233865e212a102c62703fb08542f04107820e2084197881e821315d408441c183820b620ecc23314c106d62a08a36836319d44bd8a0a833b191c5c041938f1a1b3c317873e82ef1af435f8726828319fc0a0867c826f1b1c1ce8afb0091023e38883f3026e0fc2018c4c10a1a023c03180311276053a0bac36d13fd04de0f3889481c303844cb82bf025d041e40f8107026d05be2fd86a6809308d42fc804882a31c444184141814623ca09fc7090f86283c2e3413d8e12304a09bc825066a207a099c5cd0c9a2f642ed84330cf904b62f285e9056608a2094c5730af21564283870d09621702091c5f91029041e19b8106823713042bc8668820f005c3ef404f8e1e013a05dc711141e0fda05ac8ef07c62a7a059c6d90545029e332807711060fda03bc1fb0cca0fda034c32307ee048c0fd81bb000e0044110824909b201a202bc58b0b8d01261df88ef129229a201ec60105c60de404c803d130900663008018807b12d465a40398b12153c2e34031813230dc0fb816f029a107c62e40298af6041a006c00d007a00a401c803100f900e601e8029001a07dc0308049000a212c260850d108a00c40a280cf180900c6030808d001e0c240fb811100721e9c11a8c4500ee02ec05c4029801a00f40fb8061011a015c09380490052215c002884b0982138c053885315d60b8c25b842f017200c44888845084202bc0598145020613a2059c005026e00b4634899d0f4e088c5fc40af83ee018405c814f0f2606542e540a7903e0014271800d0092212c01e80a70c4e138c2ed829b0b9a191c403403d824e0124014803c80af049c024802910ae212c00687070e06214c42a805718be188c00284e300c20ba405387d50bb6082c2e682350491029e0308407081a211428684b31a4d015e02481270052215c006870710a6212c38188550c46210440f89b1126a0b443688d150a861a0c35587750bb61e2c62f840d1a890126006800509c6012407b80ef01ea1e9c05380b3022a04cc0078057016a02bc3c280bb0b9a10bc40f850902360bdc429846d0c4e2f4208dc0b915de1e4c04385c308aa1bcc2cd40bb896605da057c0b500ae029c02480f701de1e9c0598115001e207c11684cd001a093c16682f7015e214a05ac0a7009203dc07787a701660454007881f045a0014271879b0f0e04f44294057814e012407b80ef0f4e02cc08a800f103e03d41ba8c5f00ad02ce053800d0a1201f4455814c814f012407b80ef0f4e07f44208005062e012c0338061026a211462f886d10ae173421089df0afe2c5c2f284370caa194c20582290eb61cfa024c00d0a12012403080a7013204540f28148814f012402d800d046202d405980a70462087412f8208816b016c033850903da156c0a484e112ea106c0ce8c7d08aa2822059c81f189202ca024c00d0a12052c604814f022207b40fb80490f4e003c62f881f01670dd402bc857134a1022024c00d0a1230240a781f7013207b40a58111001201244f6821f09c2207c1ba8c7d0a52156441e88550d821b52024c00d0a1230240a781f7013208c40f6800509c601d41268249103e0dd402482e30efe015c2ac885518be269442b40578e2a11b42f8403d98be215a00cc0670a1a27f2006c005001a) (ReplayFast.packedGroup 6 0x1272250c32f1251126e2e585c70b0e144a248c42d0cc5122e3e281fb13ed11fe01387fc82ef23a460f817688fb18c42f1447b800a21a21dfc3bf049d027e0468d251222027c61c44778f561edc00b87be8183030439e435f802a0d7a06bc4c501ae135206dc41301b50f5e59b85e112fa177c31289090ba20ad21afc01300160ce43d6427d8b9a0d7a083c27d020d012e025810686830f5c0834045808a041a13bc277068100f613b803c815f09dc057407580ea041a23ac9ab020d01a613b806888db2b6c08342df85be041a176c2ed020d11a64f7810686770cec08340fd84ee03f222dc761020d116640b810688a31a34083400f801e041a222c277139910de5d4810688672c44083441d9772041a20dc277092110663a5810684cf099c083441794b2041a20ac993020d0ff63e3810687d7223c08343e1928e041a1d7c8b9020d0e664538106872f2b1c0834393938e041a1c8c27713950e364d68106871709dc4c2407980f2041a131c263020d0a2e145810685bb0b74083408784ee021a134c269020d0a6614c8106852f0a5c08343858c76041a1b2c2770c890a36146810680ff01fc083426584ca041a1b1c397020d0b9e1738106810b09dc042426d84ee09b2150c2a1020d0206040810686c3190c083422184ee088214ec29d020d0a8e1518106863709dc1cc43098c72041a177c63f020d0a5614a810685d70e34083421f843e041a10ec21d020d0ba6175810685a70e4408342d18716041a15cc6bb0d9d0ab628185c485130b242f940e1851203843fd4289855a227c00b897f10dd09f61c8845084c30ab444f41e38126078c08b41c184c2041a0d6c1c114d905ee382831a82d71fbc21480670bf2048c4f8899482b3001442d40bf898615dc36286e90ca206b42be8363166a0b6c05085a90b461d24010817b017e1c940b5815884271b0c5bf40c7829a031c0a7420d8a9a2a6a051c5cd0c9a2f6448f83090846028c3be87790ec6243433e867f094a0b520c3c2b9084d057601383ea815b103458d82ab1725012e32183930e1e0bbc56d88b8804f01643d587e91a1e1f9c35b87f3015a1fec05987e5004e057402587ff16862ccc419839d11de33e404d87830e55012e35b87f31a1e1f9c01380b30fca1c144c3804a82bb009c68787e701661f9435b87f302ba06dc1ca804b80961f820aec0ad0ff6016435b87f3004e343c3f380b30fca1eac3f486c716862ccc326832d164a2ce418487f5073a2bd43c287ad02ba0eac46083af0d0218b41698b0e82bb02cc3f287ab020e0e4c3f082e900971f740738292804f343c3f380b30fca016405687fb0d6e1fcc3d587e904161f84025815d16862ccc326832d164a0c243fa839d15ea1e143d6820d020e05041c982e70c2e0ba41f7828905461f740e780270a76039c1b28186841b0eac460827d075d057602c87f3009602cc3f287e10f561fa43ff81b702ba0e4c1ca8573020e1f745ab8311042608341d5853b166a2c2c483404b8fc2016411a820b042a041c173824b049217e40258a3e815b343c3f3870f0d6e1fcc02c80b305ea261c3f287dd0a760d841858b4707e21ffc1ce88ef0d8e0b4405686ed0fda14541dc85730af21d3421687f504162a4427943619a1e1f9c38789870fba02cc3f286b70fe60e4c3f0810701ce0854149432d8af21b1c59c42d18e1e2a7c40540b3871202ca09ec8ef07e1016602c866505f101663f08059157104762c385c480b31f8468280590ff61adc53d898706b20e4c3ee810701ba189c10a8af6816b161c08e85270b8a079c0b84059816e343c3f382f50e1a04f43f08ab905a20fdc02c8049816a0122168cd0f0fce04f4386832d11720d8202cc7ed1a1e1f9c19688b90e1a1f8455c838505ea171c2e583f711de0b4427683b9046a17ec3e880590442092a168cd0f0fce0cb43f088b9020e085459082d086c30bd40fd83e106c2283a1c2c2f50e1a12dc47780a706c308c44358068827b343c3f3813d0fc10cb63f08d0f0fce1b7c09eca87157102de386813d016e0d844f285b1171d02de38680b70c7a18dc63f8589070a1bdc344813f1a0902de38687e1065a12c405b432d8e1a04f435482e30b221bec47585c6858318dc32f8615171e1be4160859101320b8c4f940b78fda02dc55c413d8c021fb4386813d016e1f8a09ec70d0c021fb409e87e7065a1f8209ec13d07d72ae43f043618a9e0ff205bc0b706c21ff205bc41507d602dc20b86170c62041c20c87e514ae1f7434e82f8883302dc2e68418882f173420b87e508332d9c62d4417959e1f821f5c0b707d610561e082f887d71be44d4864707d50d8617c813d816e057409e8cb30c8e0d8463f859307d728d43fa43618c7a31ec35b87dd0fc203741b088b90dc6041c1c48a130fc90d8636f8a52816f23d43f283eb0ffa1b043e987e706c231cc05b43eb88620fac21588b487fb157463f43eb897a321c05b86370c7a31fa178c2f1020d0f962fa867a86e718dc31e835485f334143f042ad866a214a138c683055a19f2085c6fb02161f8419c8c75078220fa085ca9306e610b41c286fb0dee003441f88df07760be40fa883d0bfa1a3c35c82710216142402143738df6003441f8a9307820dca1c2c37115261adc42586fb0dee191c46f82f902ba0e144228c750fc201842e685e7044609241eec20b1641))) (q (ReplayFast.packedGroup 6 0x1c9205bc6b7016e00e41b7809719e102de01c836f0d6e025c35b80f9107e225c44c81af05de02dc08c832117fe22420d7c6b70465046635b827881f301042c380f900b2046428184f481f300e435b81271a0a03e441f415189f231ac08f817080ef17b4127404180720dbc02083730d6e01da089c5fb0d5101de020856b008200e41b78097107e1c340a88355095a044c33a85fb00ee0e320a8c03900821c34089856b0bfe19d40a88458822700e402086750d6e06bc0ff86370e1a129c08942798e1a129c119c0390cea06ba0ffc113096200e41b780410e1a0d5431e8601057906be2b5815186de025c03b883e822701042ca804100720dbc2668097112220fc01c867500ee02dc19080e7081a0cbc19b80591302056205bc70d0ac210ca03dc49d0a06045a03bc07b1a090106020863702a20c840ff83890226016419b86b70e1a02dc17a803906de212c41e884501be1b1c50d852918ea287c426886b096e07ec03b86a50b8e0e740a3c6470ae61bc2089c04114f207e4020815103fe0cac1ac86370d6e115c01c836f0e1a08cc281811309622a9c02188950d4a198404c8301028e021a089c321085a044c11c82791076048e0d7812284f3049c1ed8941065e1b3433a808b1642289c13c836682270464089814915e203fa119c041002e049c0ff832b02a20c8435b823310760aee433827d81ce048a119c03906de0f6c366867504660cbc045884d0d8e0c0c1ae42338d6e08ca0ffc70d05ea29ec0bd81b398ea01620bdc1f907f105463868561072a323a09fc41108261e22085c389011d02de17a88308113173c31085dc8083010401c870d011212b417a86a90d4a17ec0d98479058e2d7402c832518e902265848337065e016400b8b2a8083010402c863d04f9010631e8b09065e005c6114039808200e404485910b1222541ab833700b207e4582832f1845022604480410e1a04fc43186fa811300e431e82c1011202dc2a7827c811300e4370817b008100e60ff8041021607e4160870d007202242ae8b09002e0cbc59540898e1a0104044810b027e164444a80990d4a1bd4500410b80821adc38681ff0112283c15d813f0216164444a8150857702dc0ff870d0082022450780390582157413ec337161107fe02084b711be1c3437d8591091d042e09f85cb0b1a144a044c2e515c501063868041074602242ae84ad0a3a09f424e85748113042c1d186b700820b043868a9b002a002c009835f0f96100c20280890ae616342c88b3b03fe2a5468b82ba83ff12c413e81fe85770e8c521427d8cce0aec352408981121c3454982c102161adc3e5800b002a004c2028a9b06be010437b84f10cce156c19e827d15290226020870d0111042e020870d02150e8e02082c10e1a18f4006856f15361624044400d866a0032085c5890a9e02262e28847074501061608675021616342c480890c7a0bbc54780150016004c59d835f080a14342848a95141a01044704089811215d605b8339021f341441f40899486042c2c6810f0d6e15ac085850d0ae6345c044410b85821c342ba84ad096e16e437d86f70cce02640e1810b0a4e0cd454d45758e1a1bec38682c10aea16f42b785c703ee02dc2e9c337107d16f62ba870d15260b042ca833900b2143428181f71266171c13e855a8b3f0cbc43345958d6e15aa2bac8e7058215d42a7855d0b070054005801316560cbc3d345758e1a0e8c2e3456f8a9e157454d42c18e1a0b02020c40d008115ae66288968ab7153c2ae8b3a8ab30cbc3d7454b85c20fba28cc93d114111ce29d82ab855615121a2c2c90be107f63dc886882470dec10a8017065e0c543578d231a96121c438407b86de133404b889f00f6133404b80e7024605e4266832f10b60564271880f00ce143400c842f046a23343398bf91551048e448832f143e056203dc36f099a025c03d851903fa2244239889f0b9a17d4355836f024622641a28579046a175c32386e888e70dbc266809700f614640fe88910a96085419785588247141403386010cde10a409189f508e51566266809710b6227c0ac806709c61564217872c8ab3049c2608321099a025c69a886514ca177c081838f080e33544e289110131146619084cd012e227c2a582150ac22d2c448840d065e216c0ac84e30856177c15ac5cd110907f620684cd012e1efc4468215172e2c840fe897d0bbe188431980e9124e1aac2e882b50a321c943748ab70cad152e266809708fb2aec450407b842a0dbc266809701c2122403d832106f6152c23e88a08a971224388853b158a0cbc00b887080f70384244836f099a025c03d85439142106c4d2407b81c21224388832f00f6005c4388bb10c8101ee1c3801700f507b60f683208a6701840638afc8a370b9c19583f88a2b172c608804289e714a42a084e101eb03d419042d385a60c821b7c857065e13ca08ec54f023909be1b7826e88331064190450f8a0a048a018c50d00ce303401844f390ae292c42b8873002e33aa276c55b064113ae24e814f0292018452344df81ce2cd2262c1f30641090615182410d45122e3008af2811f1c44245808e84bb09746a64321898a0c8440144c78bba176c10b820f0e3913166738808824717e403381230fde2652084c109120d12fe36487ea89571aac3658b550bbd129e1748830806300c404c44a58592) (q (ReplayFast.packedGroup 6 0xf0402582eb06b6309c08943c180721c3c31e824d042a1d321cdc395079e1b8a126c5290a760e5437140ad80721ecc420884b161221141ab8465049a0cac1ca853b01590936232870f0dc614a424183cf0e9a02b4105835b054508262fa8af2826b2e341168135097a0ca209acb8d045a0e6c09a889100ce093430084e1113d04d65c6822d062e0564271883f073610c42158135098620cc2f88209110a2bfc30983c0826b2e34116839b064a2674160813510ea308444f825317a9138641f839b18aa2332261c31702b233ec52d889f0072150a25ec115026a003a256c2d10cb9129e282842e834301e40d0449b80f2031a248c2c107450d3e07a84ed09c10b0e160849105860d3a248c2c106dd123e32385730775122e27b83c583920f1222ac1650f5110de1e7845481e7059421b405d80ba03cc0a74479843a11b610f87a888b30204151445789822c64274428987760a241d8445580d22a6a076c0f301da1ea2207c8c5073f0d0404c4185907e061436086bb10ea341441f832f035e216c1608833073e0c920c2c83f06fe24d429a8431111a1efc52a89ff0da61b4444f85290a921c9c3998d05066e0cbc28481af10b60614271842b056a22145768942830b101c20785d909c20bfc0c2435182c605841a841f183e20f642e342df86120b7a219c5fb0b410c8617b83a282f305e42b6431b82f20c6a07fc17901fd021e0bc8086810705e4041417382f205ca0b8c17902e103ee0bc80fa8337066c19041a183420c820d1c1a30641067e0cf832086c70d8c19041f183e20c821f4c56106410f8e2af832087b3154419041df83be0c820f0c1e1064101e603c832083230644190419983320c820cac195064101fe03f8320831b063419040f381e60c820cbc197064107be0f7832083d307a419041eb83d60c821e9c56706410e3e1c78320870f0e1c1904395872a0c82076c0ed06410206040832087a3159419043cf8ad20c820b4c1690641063e0c7832082c30584190415f82be0c820b2c16506410f36372859c87971b9438b43c98dca0f621e2c6e50b310f0e372847887831b9433843bd8dca166a1b7c6ff06dd0eee37b836e87631bec1b743a38df20dba1d0c6fd06dd0e362c8836e86e71c2c1b7435d8c060dba1aac3cd06dd0d4e1e7836e868f0f141b7434387860dba1a0c3d106dd0cf61e9836e863b164c1b743078c0a0dba182c3bb06dd0c061e0836e85ef199c1b742db8cbe0dba168c4bd06dd0b1637a836e85830f2c1b742bd8e120dba15dc70106dd0ab6382836e84d709ac01c409f85ee027a07cc0f90b95090617482408523115c23640b587c602d205bc6c9016d09e638783408077130c16d401d803a00ea13ac61d04e906be00681ae84670bdc245404b88ae012a0c5c18b0ad507fe28683a083e717ec4d941c185ee34920d9c637150502ae05583b082f705ec45041af907e0cbc0ac41a590e21e8442c417b807203820b5c58906dd047e08f858f09e9059e381836e828f051c1b7416385a20c820a8c0cf09d5051e0e0834682470ba42fd8044824307240a6411d8e0e0dba08cc58d06dd042e285816a820f0bd4388817a81fb026c3e28107064214ec04a40bf8a5602fa07cc7030685031e0d28320816f188462b40b591de0f7c25b86a8811b12d46514063811a12cc031844b029a031c214812480d3155c19040578aaa0c82027c32f051d012668688a08083161c15640398072010402b8059016e2a1c63a40398d6e012402b804f0a2602dc01c870d011a12dc0fd85148083013c020805700b202dc03488ef18e9010602b86b7016e01042a7870d112a0fa42c5831c814f1864350408594a2283a034c04f00ae0104386854f016e0ebc0428a0f00d2015c0d940858e1a0fdc05b404f80ae016463a80b70166013c05b80a70d3201042a780850e1a16fc05a40a78092015c04280410b0e153c293870d016e1b8c1c480f9085a013c25b82f50cc6026408e80a681f313e40a8895a809f013c02480410a9e015c2c38527010a01642fd842d18ea042c0a8404f816e1c3402480410a9e1adc02b849b141e161c29387f7085a32041a940498082153c38684b10092161c280404980ae016463a84b100ae0104386854f016e0ebc01c82f50c022a1c4058049009e01a61188068810b00e402b80410e1a153c05b86b7075e11541ca81f30dc603e425885c70b16149444a8085033e06841fa80fd150e2b2a07cc70d0082153c05b839503e61b8c02b86b7075e115401c849b096e1a6404283f50a4a05a40b1816711de0c741ec8121092213e202bc0b703f203e41ca805681f30c8435b80410a9e02dc1d780f9065e005c15d40f9816e046417a80410e1a153c01c836f016e042c41e86c703f22d741ce811d01f21a940a385c681f302dc5ae803906de0104386854f021620f436380f90a06213435b884b09820f2421584b70b7e026441d82c9058a0c0c67b85f0823b162c4aa4119816e07e436e8057816e01042a7870d0dc60fe444a869900ad042e08580b681f31c34020854f016e07e42e2858b112a05ec05b83890e1a01042a780b7075e1adc0fc83c9023a17142c5889508aa172c25b8525010a0264215803906de2d741de82c9058a03e4425883d109a20ec36384c1060633dc32e40f986420cbc0918866810b0e540d08291010900961838305004a) (ReplayFast.packedGroup 6 0x1dc024802d0902185c29480bb06ca0ba405686470d0a043412540bb8072012430b860f015b02b415c83ba815b0ae408e407d8072006403b8049090216cc29085b10b5e01f4598860f061202ec35382e3039607242c78323085e090c22580ac817700e4240801900ee148403e83091662012430080ad8a4215cc30b8529015a0ae408c40ad890201f430b85290dae0d641bb84451122226461a89df0581029e2fd8235049501de543801900720bd403b83590a522b14046c7fd010f0cdc42a40778e22021a016c02d0e220bd403b808786020fdc05d85b505ee0e8203bc039003200b45438359052a01dc19b8529158a00e442a4077934a1ff2016c019090200e4016854d09da01f41848077010e0ce46874087952e228203ec35f153501de08e80190c1e0c241d183bb06820cf42d885b502320264171896304060882016c0390095006603b802d0032005c24080390a9a00344508135107e2a6c275830912e20d0203bc02d0032005c294856b000a005c30b8039010e0d0403b402d8032001427180170c2e14a401c85af0b761424286856b08562214023802d00fa021e3de82b9114101f61a0833d01320b8c03082510d0a0eea016c3dd0ad5006600284e3106610bc00c8047005a142400b856b1066185c513404b801a1462016c07d00960b8c240808d093a026427584b700c22a240ca8043005a1a4c043829704a10236025806f020620cc00284e3085e00640238421002e02342a68a7f0ad50236118807d00960b8c00b84810a5200e404680ad0d0e047434982cb014e092a056c03900861a54344824b07420b2c053c611051a2a6c6858b70811b08c4025806f05c6005c2408139049e1a1400682cb0c222a6a03ec04b10660014271842f0032011c21085730b5e17dc037c07d16d9012e00280170a52024c0f281151322012c276856b00de07342d7807782a22ab2037c18d02be051402d8076809704540f28481007201bc2d7850900960732037c11513221fe419181e50126005c2758c0d15e20914121808d039a16cc037408d819201de00687a880df024c2d8838d0d4e183c1e1404b8a4615c200ac30107610046387800b05a20e8c1a388950686026410483bb00220c74215843280231c3c00582d107460d1c44a83430132004453c83c70865004631e84af0d49002e387804b0bea01bc00586dd12dd002e02585f5014e1a44005843d00ed002e046870f014e186402584b501321a4425485ff0022002c58a8015037e0fda00ac08d0c32012c05384b5013212a42ff801100161c3c58a86910a4e06e41fb4011811a029c30c804b096a026434884a90bfe01bc1ca832b0bea1adc0088015002605b429381c90199005602585f50bfe029c25480ad161200544058558815b117411785a4802303ec07f801104423092053c0a70dba01ba053c70f01590236037804b0bea1c3c37080a7011a02b2053c2e5014d023624b8039009602342a9829b0ac601bc294832b071205e413681b3167604a42d34179811a154c2b18a7900290236025808d007217d40378395085205e4282825900de0e5419581bd0096023401c85f500de0e5421481790a0a07cc3f041799542110c0bc41f38096202c63a41bd866e09f40ae408d80960234405826a811b00e4037804b072a0cac0c4880b10ce20ec13e8ab880df012c03785f50e1e07cc04686e30a46124c17a86a107f20fc430c81bd11de0f220f9c20700961c3c17a83f907e206f42fa82790d4e10f40f9827684f318642f689fb013109de25a8699133e0262135c869047f0cbc4264207809617d42d08619040e26e46454207809617d42d086190b4a1c3c17a8207047e267c1bc42078d6e012c2fa85a1040e1a2417a8447187200dc1284207809617d42d286b700de168411782f50c321c3c01c84830dc603ec2918521040e033427c845d0a22017c4bc8250840f0bd404f87b5013101be02585f50e1e081c13c806f113a0aaa037c2070d6e012c2fa870f057e17b454583c70c6e06cc046806f04d609dc1ad42bf840e09e402585f50e1e19b4155c2eb0025081e025870f0bea0afc103866d0555081e2fa82070bda06cc5458014857f012c2fa85a100961c3c2ff82ab85d6005213cc6b700961c3c2fa8279055619b41e242ab8bea1c3c15584b50952002c2ff8637036609ac35082bf04da0d6a155c5f50e1e1234155800a878b002c175c4a9055718f4056427980961c3c22f84050806114c13c83e50c32221448882f50a1e02644d384f9039606fc1fa427984f200e214dc4fd078a213a13ccb3b03122214595404b8d6e012a038c6330a7e01c4205847081bb0bd41e0404b853609e4025861705de0bac10a8a22809700e414d804b04f21c3c24180dd143a0baa06ec70f0906039c06e80170b3d09e613c803905361c3c425804b143a120c30b8c9684f3212c14d804b0072145c38782790906185c3d98841081a17ec2f08b930bb6007c35586b10236134c29b88e511fa1c9c39a80d30ef2109c656427980721c3c29d8b7b0f660bd43a682ab04160cac13c83f889070e54241424d849a1d32241c0690dc50a6e14d884488cb0cdc3f643c183d60fe2025ca79009502b62fd8a10809702b4025829b866e0a6a025c0ad00960bae197833710ce044e00b8026809700e433a83db00960f1c5108395110a1282025c70f0c7a)))) (q (q (ReplayFast.packedGroup 6 0x19f200cc00d0012174c3f3847d0ad6228441f804301c200642a0837f00fa066427186d30d8221d4160883302a6231421788910a16019200cc04312f6038441f87e708fa15ac450801910ea2e2417e86c100fa0664271856b0fce22343df86d30a7a05dc49a874500b6224421582b50d6a2bb446a84c9042203ac18a405b8a16019c30087730f7613cc02cc9b713d90066070801907a2015c54d83fd0612057a00cc16301ea0062021c83f114219d42e480c30c4619d441f807d159e21d40b1849118fa0b04122863480830b6c1d183bb067a165a016c363083209140768437003309240dc400980de002400c808518e90066037801918ea002200cc37304b1002600c86b700de006402c837303f205e400c806f00b207e400b8043072a0dcc1a3834307be02bc0a480410232140c557807b005a2a6407f8b090012016c11d835c829301bc1b98019007202bc021834700b2005c1ca80e103f2146c0c181ff1096189c3d981c7108902be1a3837300b2010c0fc851b0072038405785030dbe09b2057c1f9002e060c197886703862182021c373039a02ec02140ad860e0e8a021c37303ce0e8a00cc06f06e6098c025806f003202140a482e705ea02b407040198032010c03740ad803201bc1b983f7059a25241c683a10c8e0eca021c37300860fdc0fc827280930b9c176404392920e340fb4019815a006403780bb03f60c041828373015e12dc02185c709ba01220b5c06b107902be056801900de02ec180830506e6038431180af039a0d640b5850304e505ae42385290dad02be02480af04e502b600c806f017607ec1a3894906020c141b980ad047e038425b820d0b8e07c416d852907c6322432d40ad80de0dcc0ca401980de02ec1828373039a006418d80ac815f07ec0cb40ad803201bc162816b02320c0463a806f01760dcc0e6835903f60c0418280ad01c2012405787e1032f142429940af95ba01aa056c347129202ec1b984b70d4a0bc416f80af18fd0126024883d12a2212a00cc06f060231d403780bb06e60d1c4a482c5023207ec1808305047e038425b86a5015a006435c8509150a065a11fc1cd05a60e94197825310b107fe3fa823f08f5024603c81a10122031a0f3c3f307e2079c3bf41f786e60ec2037c00d00dd054e0a98832838f10342608a1f053e3464580416f85a205ba0c1c0670a1a2f2424a41678962071c4184031893a00c4002406f821e01bc284829719e103e607a8b5e80df20fc2b58cf1000a13040c1893d114200e407080f902ce01bc62a827680df00142868573071a139c081849500de0d0424e4183927a22840c180f8838708544e841838ad62244206803901c2081441f40f984f222842ca82791142059c41f807d1a0a06640e1889101f20ec40ff833d073d03e613c88a1107e341403e819903862244286818301ce138c1c6816b0512103c0fb84b301f10a262948aac838720fc5ff81838072059c1b183e903da1b8c0c1838502d6149c14483bb076217142e3816903860c1c28680ab07aa031c11a8ac0852f04d414b4279907e09e403e8d05026a142414bc4eb037b08c40de428d846a12b213ccabb0ad509de1dd83b103fe0c1c19e809884db059c08c802d0b8a12941d8426b80b21ff210dc40d192e17842ed8b93003e1744493871f0e9e086a0dcc1b9028e06cc063426786aa0c82104c3b5069208241f5426384b202161808084838f00642e041538582071c192810302a509661808178849307a40ef809902c6051a122c2c1072d090e0f781e1028e026207dc4ed0a1203d407d419585a613141a383e107f106461b084588083153c0fc8040831f0d6c133829d0546098c0c88195031e01e403f809907ea2ac422f41d9882a12140ec4221912a2ff2056c0ad0b9508362e380190d4902061e88081018d082663e8a0e840f19341d9420383de0fba0f9c301106507962498161013104f620a81e103de0f8409e41e383de02620ecc3f107e60b7450741cd83f62eca0e4c2f30175071e1608326837b0d0419241b986a60d420d9c079013106660d78d04810728d4422402f85420a740178082832f02ec18084b71076172c28483330fc1064e38887e100a210e424b830c831b16042bf8acd0e5e18bc235819282f30fdc4a4838d076104ee09d81e9115505b60a78c0903d2103a038c49900e1057e16d861482a30b441d1414986020dcc1fb4139866e1ff2094c1d9137104964bb81e308a2026208eccf5018d04361c383ee81f70d3c4ba80c6819b00e4064c017009502b600c80430d4a14841de82c4805b04641dd4019815a1a2c30786850c8e0064240803904e600b45ae839d01920b44636804a81930b241e183bf00c202ea056c01904e600e424080ad005a041c1ac82f516ba14a4025858307b22b14057c10700720c1405d831b096e0a643e640ad803209cc1848461015a1a4c34b86950032120430b8529007233940838b5d03f20d6405785090ae2066454480bb0572012a05dc34706860262057c1f9008602bc0e5809906862b1402540ad80320c2401c80ad0e220bd40838b5d03f21a9c25b85b90f8a0c6c0cb8149038e02641a18359134a012a056c01919c901f60068a5e80ef1804258871112d9016e003805b049200cc0a781450a060492025c871065e2152024c32f192500b6025800d0419006603e80390032) (q (ReplayFast.packedGroup 6 0x38c56c81eb05a603ac0f582d3017503ae43f830507d5038e0f582d3109602ee1f580f501f202ec04084b900f21f3206ac2d3048502be26680470d9a1ae2056c5f91849027e1f581471371011e00c804710aa032409c4047808e005400c832b01d5011e00a8019055a146c20b81f50175010e16982e7078100f65b2839b161100b616982e7005900ee03385f9013e053a00ec5f916be26e41708128802b0024056801510aa041400e4015803a02b400a80190012035400888530c4e0ab43d98017035a20ec0b5830300760a0424f80430cfa09c40e886470e5e0e8c1dd87a3073a15cc2c285a70d9205f4564403b855a06b40b58017107600444298627108a00ec425850b008d00ee422806706d20c0c42087b30a76035c5d08407082610443dc884d09822ab425f803d041e042200ec0ad0076215400a8019003a214c06a81eb015d036e0f081e2815f094c41e8305070e152c1f782f303c90076056803b10aa18c400c801d125620f201dc019072a00ec07540ad815e02b400c8009066e041406487fc815f005400c80af01ab07cc13940af815a085400c80af01c2189c59780c906fa27fa057c1eb042a0af405782f507ee0c04695804a815f0d6406e40ad828202b400a801900220ab4093837b042a00641ed800901c2189c197847715ee039c07180d507f608142ee82810ba21c8405781d103021cac1678284815f010c05740d1802e219a056c0d10281027e60489490251011e15680670216036c05d80ad076226e40908098805b0fc41fc81ef017500560168019001200540238855020a1e8441e8273070e0c1463e8a0302c207944a48202808f314c09c401d85ea04ea00ac019055a00b4004812d02821ecc42087e103aa005407086270086007200ac02d02820cc400c802d001204b40a087e118ea011c15682f506020fdc00a81bf0132133408088450382027c1ab831d085d050619b8027150904ee15e8305070e099c1fa83b1037e078a096c39501d706dc1394047855a0d0c190404180820fc455983f2805b00b400c8009008e04b43138c55108a215453e8253020a0b3441e81eb01d504b607082bd025a215408287a101ba0e1c41e412d802e0af4096832f020a21c2096c01701ba0e1c19781a4808f006401680090076011c09687b3108211cc198412d80120064016803b008e28841978119802e043635b8866808f2114197804681d70c1408640d180760062020c347044202ea016c0090082038462a8019005a0344082885481a3006400b80090082038462a883b005a0ab40d6816b0606034419840db802e07d429940d198aa21043d986270b9a14ec4f4820f042e2e841d580db01ae10445de890680830064033801705ea0af43008773077e082c17b8d1b0d4100b6033801703d600b4070803b01f2315442a884b18aa21043d986270a721d444f487a118321afc41e835904f60c144b381a707dd00ee0f582ad072a0fcc0e483c0805b0bd415e860101860fda00cc00900320104006802d112200ec313888d0f7e041445085450b2900ee006810f01c20024006802d00820064093810511420aec01d81510bf60b441dd81cb05c605bc1a684bb00c20ee442d8931065e1bba01dc595001a00b444887bf0c1206ba016c00d00820064004803b005a043c08c86270b2a14ec5d084070f722264407883e807b033c29d80eb0bba00f448d88fc805b3424450401d8b9a189c0ea89e9041e085c2ed891d050204b42638055003a03443b781310e821d4c199802c825b036c594411998aa20fa01dc00d0076043a082c6310702313201ec1cf03ae06040a282850506040c15384568077019c070800d0082006441f821506f600f44508631065e00ec42d856b026a142c4f48672807b038415d803d05a2054411983bb03962d2201ec0e10576003441f80670032066403e84e3085e04141d182f714ee00f208ac00503f903fe22684a7088d030e4ea83be8083003441f8d0500821adc00c800d107e08542b580c3113e189c4e8889100ce31542fc832f10b608d4127819d0bad030e2b58019001a20fc10a832f10b6056427180c3112210ac590828c8187010415d800d0032019c06180ed01fe10bc08283a305ee01ec568803c820b006419e8341007903fe0a8833d0f35030e1168c63139d01060068040808f011c430404191420064318883f08360854502403b8012006431885390dad006600680188053103401d8ba10a6e086a00cc019001200a441f8d0501c220fc5a88cb710b605642718041101e1652020c2ef06c61b8c21b8069008100a600c80290b2902be48e871c8053174c014402d825a04142114029801222343df80190fce20fc197885b02b2130440780651122019c03785cd005a21d417e84bf0d6a1b2c04280af037a0454014821101fe27a44c783150c4a134407580c2822b104c10c898e81ff0ac4327822504b60aa415b40eb835215ec4ee40c38f32230404d85ad0132073c56840298982173417e86b50d9612fc061820b062201d467e89811196241c2ec87630052259c15482d50282026c3f88647013215cc19e836e81870bf418a80d9095502be1b1830f155a14a40b681bd0276051406381150365021607684bd133901ee0f481df013101be11a8bf908f22332032c40d143e2e5c51480e90622242202dc4111741010e24f8bc7091e) (ReplayFast.packedGroup 6 0x20ec48386830d661dd405e84a30eaa22c4115831e806f119442240338012005435d800713fe005401b802d06fa0dac41e803316b209ca01bc02d008e00ec01b4047809e211201dc009002a1aec0038011070227fa01bc02d047a00b400386270012005435d803703f20ae44ff854706fa2114019850d00ce125402e85f9006a040c4c18a81109900de5cd823c8067002400a86bb000e27fc13f8206805b002400a86bb000e00b417c833913fe0df441f402d801200544b8817e803b001c00e8008804f001c004862702650076328846e802b003400a801d107e215401388410f660cc43328431000e002433a8627081a2e8429484d70a8a176c0678395098a1aac063819f0156171c2b981c50dda252455a402790821ecc19880070012127c313867d0c960a0451180bf00b6103464b820f042e1c9c483843b0e66034c029401d803a0094197801d000e08544e88027002e00741978007042a27440138bb501a1009e2188009001a001c2b5885b026a056428484eb09c62f5c118842b068a20ca00ec007001208540068627093e2cbc4248205166e0a04138840b065e0cdc24f8477161e2f1c0d581dd182a1e6200ac02d05b200b4004800d107e211442a8841003a001c3138015107602cc00b8a7b107a09ac1ca80df008e04dc28f84d708221c9c3bc8757004e1dec11a8425109a31741914027800e002431389e9164a2c0c1078228802b00b40068855003a0c5c1398317107e1994422800900ce14340fc81ad029a20f408183a7002a17e401a8063109a235c2608359004d00b600e832f005a023c0198017004900ce0068595114100b600e832f001a0cdc135802d051e2242016c33704d600340168033002e34142fc8235099a0564466850d00ce25e4127841f18ba21f2019c215007500b60038627197a21c455c8665042a07e40d68287072201b200ec033006e007442288d110c2005c016401d806e00cc0038009003a20ec00b80230fc1011e00380090b9e09d200ec0070c4e08544f4804700e20074047802d0ef6240a00ec005003901c60038627001208544f48579165e1ba432889c30bba0a0435884e506ea2c6200ec0d1042a27a4438826f003a01b60678af6808f0034023805f81762ae2023c007042a189c0048205080e21244f4812708ee02fc3c18777084a2f1408a4037928200cc0068036807731dc00340378012062418b80070c4e212419787b3109a028c13980358f7214142878035007500ce006883f1122001c313821513d2003445085f9065e216c11a8595000e00243138b2f02361a7c44c401580120e9c00a402798520d9c12b84e904aa0c4a00ac007164a0022008c1eb01f1001e0048015000e00444298039152e2152008c00912e200440038025866e09aa008c01506f600244d28007001a05ec06680e0800f00540048a97004e214c42087b3001200540068855107e00442e680070fc209cc0ea80b302d62ccc2978033020233ec038804706d2002436387270e52009435a82af099603043cc815500d900ce00882f50e1e211430080330416092c21f8251045a08c402f89c90f4d00ce00489e90112185c31986a90d42125c32380e30b55001e09380270012003441f885310aa00442e688410f66005400b808b10760da41d3830303122134003884500e20d9c5c384670c16055a003c2f5002e121c008870f0c02019c1f687730a0a030c1c583bf058e252c1f88007006600dc3508171029611241ab86e109de149a023c653016d009e00a8105002a0cdc070804704e6009c09c4047808e005c023832f009609f408c40478012003410a81af00fa011c2718cfb085e22443008067101e263c2b5840712e5023e0868870802b002400a885301ba18c406a800d107e278c4958359011e20f206ac00901ba18c400a885306e203ac3f08c7513c624ac1ac80d51079029663e80da80a3076c02880a481df194c30640eb802a03741b8863110a607ac00486bb002e20ec0c4884d17360ae442580f509fe045c2798bcf0cc5037600a800d107e214c42a870f072a0bd406e87e118ea0fc41fc81ef11dd016e29b863300b5038e3a18a32802b00244b88015001a341419780bb003103561da8c7d01b6325205dc139005b0cdc013401581c2003400a8039005a228200ac01501c2002402380170016012a057c663022d011e004800d0bf60cbc42d8159046a24e45278875190620ca00ac0e1001a0054016c017065e006643883951251005600688a10b2a002401c84890b9a08544f48617131e2c8420388910c02019c07f8497065e05642608bb71a6a14a443a838f0dc50026023800901aa150405d802d002a0064071885318ea03ac057816a81d70c041738349136a2d6450183ef03760b0c29280cb02e5038e00c801505ce0354016804700120af463a830107e20d641a48a550d8205aa06ac019002a00b41698c7506020fac0f081ef14a2026205dc3370059010607780f70f4d00b6023801500320024016854100821f841bf82e71832038415e809f0d8205ac182834907e1027e1bf8a548083005400c8041013e05aa020c0470012006400a804101c21504057c36d183101062a082bd00820cec1ac89a102d5027e1828349013d00b602386cd002a006400480af005a0af407080bb05ce03543f286c1063227fa06ac2d3060a03541f740bb81c2))) (q (q (ReplayFast.packedGroup 6 0x9400782e703d620f41b183eb0f8a018403c80b9092e0024002839d042603f441d801316a633f459a87750e62009c206843b12fa006c0294027801200140c484cd012e028c42680351089004e01281eb0012001441d8189000e003c1b18675019e009c017819f079e01a400980f3107900be0b2883c804f07ac0038363000a20f442682e707d6009c1db87c500fe087c4138045022e064422084b8804f10643d3402580fa00242668097000a00cc003800f06c600bc3638b4316662d8405f80390416084419787e303d60fac1ce8b2504261bb40128925004d00e600484cd012e0014019802f0d8e2d8401c8007001e0d8c197897d0fc6101c20681eb07d6013c1ce8b25164e07f201cc005001202fc36380d901d20c4459b84cf027e0f5a017c009099a025c0198007001e0d8c017803904160cbc42c82e7083a0644595806902d21f8c0f583eb03421f1201cc00500122cd467e8b531576133404b8007166e25f4393873f08260bfc3b38383062900be00484cd012e00cc003800f06c60c440178ab880670cbc23b402f83d600141fd80e901b2033c00383d7065e10341f5886110b21f1403c897715aa22bc0cd400f8cea2aec00484cd012e001400388a1079a010c3fe4005800a003c2b5802f047a1fca017c005048e003e55d8009000a025c017883f001e001c45083e906c6341403e819903da00cc27184c110ea1b1c69a85cd046a02143c380c70c8e01e4375839d118900ce1b1841901da00e2017cabb001e131400382d3005e005c0ec826b0cca021a017c0330095003e017800f000a097a018c0d10fe500be017800f000e00c4070835b0e220bb44a8816a8063151c018402f805e003c003826b066e31d442a832b14f500be55d802e806330cc004402f801e001c0188007001e005c197802e806307e40198854805f07e40198870804b0b9c056400f80120094002856b012e001c41f807d035e039c50f889100ce00c40498075001e082c10f82930f5221d408889be804b00240028097021d00761d4865518d90016002802f004a00741b8801d00ce141c003833500fa04d43dd84eb181201d4007846c803b07e414380670022001c004803b007a010400e8cff072500be0028025005e0dc401f80090d761b34284833519e204d427589ff18fa2e2201fc00d17a900be00480250a1200bc0fc80050cea00ec35d803f008e05d441e4047800e0b9c1a483eb0f8a01844bb80410402116a01fc005004a00bc01d803d80121aec415403b800e07e406480338cca146a012c00d0066009420440338012001435d800704e600cc682833704122b5c3f240338012188c35d8007107e082415c89ff107a14a41ac836d098a0fac1ce88ef15f601e404882350066031c27d812b0b8602c41c94039818e067c03f845480671f841ac800706da0ccc262883b07d6258c477812b093500be00382d3005d00160068005006633c2017c1ed01f5001601c8509000e038417480050c02019c23a87bb00b22d02002c03900660384017800d000a138c21582b50a12224409a84eb054a08c401d85fb0c3217ba01dc0090f7e223428486bb0842277c2f28653031a02742038185069d00e60198d0506e100ce070802f00661c44003800905d207e41fb839d020e0d6428486bb0da614a45b785c480670384388800705d2002401786bb0066141c03b895702cd00ce01780e100761f84003884510821ecc004871105d21aec63a8049150e00cc41e835905a622dc50c89350a92185c01c884d084231a404189df0c8e0acc0c98acc807310b4004871109f613c408f85730dd21bb4323839d007100ee017800901c21c4400383370fd21fb4197827300922a1c3f2835905fa00cc2e6803b0fea10844ef8d35055e31a451984c915da1b9c552803e8077001c3888033085a01243f282e909f613c408f857300121c4435d86e90dda2b3c323839d0c2e00e656985b707ed00ce54382e90bf620cc0538295016900be070800d02f6033401c808c8033006411e856a80332aec005c0e1000e002c47c856b0656062a00acaa1091613c2005c009012e0064070800712f6002c00a883f10aa1034003832b05de0ebc387824d0a52082c26d87e101be01a40c7803c802b001c00a400b800e25ec0708015107e2154004800706560bbc1d7870f001614a42e687b30fc221140d884690c8e125c51985e7176e16b421181cf03b6074c3bc830b0b46089c41d4015907e215419582ef002900660708009012e001c1978033144200bc08782d3003204f42448138805f288420680e1000e049c23b802f0c2e00ec00b8018807722840ac848906c6305c5144033865e001c004809712f6038402f8007001200cc00b887110c21c3c005841700ce180406140338012001c450889110b60564177848900ce18042bc81b10772093c32382230ee21ba2017c007109200a2016cc7d136a0fac0dd81e2804f2e5c00486c7000e056c67e897d0432241a00ec22f072500561d7870f090e0a4402184170a3607d44de802e800f00cc0168009002a1aec003801d04a627fc013835906fa0e0441e8b5904e600cc218802d002a1b3400480070c4e19d40f580fb079a29f416689d8803b00cc0168009002a1aec003862704a60ae44ff802706fa1ecc420884b107a288c64b8b7d003a10342988b59041e085c13d8d391726) (ReplayFast.packedGroup 5 0x7c3cc809b03b6028447785ad07d62bd43c28b1d03c21e9c01b821f09b1007e0028007001215dc67c85a9073a073c1f5401b801200040028007024e005441e8019003a2ccc33a82d307b6000c296853d0f321c7c04d81db0e6e1d7c3b788ef05ae0fac0f08b6d0206006c0398051006e01545ef84d8803701340988021003e263a00cc5cd00121aec30f89350ca603bc19f8c6c802b0b4c1da802c8027001c169813d05ce002411a88330bf608dc62388ef07ce04ac3d38079189e066a008c01110760ccc0004011866e000600881130022002400985cd000e0b4c001800500321fcc3d587fd0d761f84173813d079a005418c8ac50a5214b429e8d35003a2ccc49a88ed0e52113c04d875d11de0fac0f08b6d013200041a5873d13c2033c00d40018002031412e401b84620014003800909c633ec5d28c1d0fda191c0d184d905160b2a00ac2d30fca03c400a80a50035006600b801180520044139401585ce0b4c1848269054201e455e4011802600640048005004a062419780f503d6001c16980050012213400884ff085a005408e4025800e0b4c1ed8005004a002200cc00300321fca009c0270226009c00382d3000a0024017801705ce08d409e83cd0772029c59888330056087400988ef07ce1eb419480cb034100be0138317000600c2013c02700531adc0018238804f009c139401b8026020400d819e804f002400382d307b600140138025804a24a2013c00500120624197801901ea07ac00280070012213402184ff015e0f3200cc005000e002400c8025808619d41e6401b82d231fa009c3d100ae31fa001c005099a2aec00580030012003e01180048007004c3f080130012133404b883f002e004c3f080130012133404b883f00261ecc0098009000a003c29d8b7b1076062401380050012003c29d8b7b017e004c06b8007093e287400d874d01ca173432680030bcd004e0048005001e14ec04a8b7b01ae133404b84df01ce203c67e84d514821ac42be8013062e11dc5ee84630dd62d0c158806b16b2056417c4013801e0014004853b01ce29042be84db080e13543588cfd101e288426f809516f6035c266809700662f7423186eb05620eb43f181fd10c1003e00484cd012e003c009883e801f003c18b8009000a2aec2668097000e11dc00982f91142056403288651122040c033802510ea0cb4037402586c60e6466a80ed00f60512009c00f157611fc00b800f8012133404b8025107e002400280251076003c00986c716862ccc5b08b8712d20e9c57d864b0aee0574004800503121ecc01388c100370014003840d0052061c21a4013804a1f8401287b3000e)) (q (ReplayFast.packedGroup 4 0x1adc0048001000a002c5f88be4800f001c00b800e800f001c19780131769001e41f8009000a20ec0c48409001e213400080050a82002427f800705ce0ae4562861706b20db40b5801100820492008c265043a0a72007c00f00220cdc23f8013800a002400086bb013d004655c800f8006212c41f86b7000a001c13987e10002075400488550a82008c42982b9158a185c1ac836d02d60ed45ac812f036a25641f5839718fa125c42683c3133202a41204001800600042b586b7001e0cd400780130012000400586bb00220c5c0028007002a27a41058d0502b215e467d8b39112211d444f401580020014004800b0d76004418b8235002a056427185790cee1ba200ac0011a0a003a009c00f066a00040058623001e098430b80090d7600141e58011000e004c68281af0af233ec37488910c8e06c2009c00700020ba411a85fb1a0a048c1258bf9043a1ea2008c00100fa003e00083708017003445040018006000445486b7000222ec000800b1082005c19b87e88017000400486bb10ba10041ff86b505f62102000c01100160024007800080171b340028007001603841e983ae8023000404380030022091c000401180020cdc008800700121aec0008005024e0b4c3d982e7027a0f340098015107a2ccc00e801900360ae40a1862f109a) (ReplayFast.packedGroup 0 0x1a000c00780010ad60344000832f0006212a000c007107e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292763 : (runProg 6 (evenMask 217) (s2292763,get4 s2292763 0) p2292763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h50 h52 h58 h59 h60 h64 h84 h90 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292763 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3961,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),(R u84 Z2692 84)⟩,⟨⟨Z293,Z4057,Z293,Z293⟩,(R Z1098 u150 150),(R u101 Z1939 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z492 u90 90),Z4143,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u57 Z1245 57),Z2254,Z3292⟩,⟨Z663,Z1520,Z2401,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4000,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z915 u90 90) u114 114),Z1773,(R u50 Z2760 50)⟩,⟨⟨(R u7 Z343 7),Z4077,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1126,Z2029,Z2907⟩,⟨Z540,Z1384,(R u101 Z2304 101),Z3319⟩,⟨Z702,Z1560,Z2439,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4020 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1000 84),Z1861,Z2795⟩,⟨⟨(R u1 Z396 1),Z4102,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨Z585,(R Z1468 u157 157),Z2345,Z3388⟩,⟨(R u71 Z742 71),Z1586,Z2482,Z3910⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4038,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1051,(R u101 Z1901 101),Z2836⟩,⟨⟨Z456,Z4122,Z456,Z456⟩,(R u84 Z1213 84),(R Z2165 u105 105),Z3204⟩,⟨Z628,Z1504,Z2371,Z3550⟩,⟨Z787,Z1635,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z3942 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3965,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),Z1723,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z305 7),Z4063,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1106,(R u37 (R u7 Z1971 7) 37),Z2888⟩,⟨⟨Z509,Z4149,Z509,Z509⟩,(R u28 Z1290 28),Z2262,Z3299⟩,⟨Z680,Z1530,Z2411,Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4005,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z938 u20 20),Z1799,Z2767⟩,⟨⟨(R u71 Z362 71),Z4085,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2049,Z2911⟩,⟨(R u28 Z552 28),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2329,Z3324⟩,⟨(R u7 Z710 7),Z1568,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4024 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u84 Z1017 84) u92 92),Z1868,Z2807⟩,⟨⟨(R u65 Z418 65),Z4106,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u57 Z3123 57)⟩,⟨(R Z595 u92 92),(R Z1472 u157 157),Z2349,Z3443⟩,⟨(R u71 Z749 71),Z1591,Z2486,Z3923⟩⟩,⟨⟨⟨Z189,Z4042,Z189,Z189⟩,Z1058,(R u37 Z1907 37),Z2843⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,(R u84 Z1220 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z635,Z1508,Z2375,Z3609⟩,⟨Z795,Z1646,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u50 Z873 50),(R u50 Z1729 50),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z322 71),Z4067,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1112,(R u101 (R u71 Z1997 71) 101),Z2895⟩,⟨⟨Z522,Z4160,Z522,Z522⟩,(R u28 Z1302 28),(R Z2272 u124 124),Z3306⟩,⟨Z693,Z1540,Z2418,Z3703⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z948 84),Z1818,(R u50 Z2771 50)⟩,⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),Z2054,(R u57 Z2926 57)⟩,⟨(R (R Z568 u44 44) u140 140),(R u60 (R u28 Z1401 28) 60),Z2335,Z3352⟩,⟨(R u7 Z719 7),Z1574,Z2463,Z3902⟩⟩,⟨⟨⟨Z159,(R Z4029 u90 90),Z159,Z159⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1889 101),Z2815⟩,⟨⟨Z441,Z4112,Z441,Z441⟩,Z1197,Z2135,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z599,(R (R Z1496 u89 89) u125 125),Z2359,Z3495⟩,⟨Z762,Z1597,(R u57 (R u50 Z2497 50) 57),Z3929⟩⟩,⟨⟨⟨Z267,Z4048,Z267,Z267⟩,(R Z1073 u69 69),(R Z1931 u166 166),Z2856⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1224,(R (R Z2217 u105 105) u123 123),(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z646 u69 69),Z1512,Z2380,Z3633⟩,⟨Z799,(R Z1654 u92 92),(R (R Z2642 u113 113) u123 123),Z3950⟩⟩⟩,⟨⟨⟨⟨Z35,Z3976,Z35,Z35⟩,(R u50 Z884 50),(R Z1759 u114 114),(R u50 Z2754 50)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4071,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1122,Z2022,Z2901⟩,⟨⟨Z529,Z4167,Z529,Z529⟩,(R u28 Z1346 28),(R u37 Z2278 37),(R Z3315 u124 124)⟩,⟨Z698,(R Z1551 u90 90),Z2432,Z3757⟩⟩,⟨⟨⟨Z87,Z4016,Z87,Z87⟩,Z961,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2783⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,(R u71 Z1158 71),Z2058,(R (R u122 (R (R Z2998 u90 90) u114 114) 122) u124 124)⟩,⟨Z577,(R u60 (R u28 Z1413 28) 60),Z2341,Z3382⟩,⟨(R u71 Z733 71),Z1582,Z2472,Z3906⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4034,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1032,(R u101 Z1895 101),Z2830⟩,⟨⟨Z450,Z4116,Z450,Z450⟩,(R Z1207 u20 20),(R (R Z2142 u58 58) u170 170),(R u122 Z3195 122)⟩,⟨(R Z620 u5 5),Z1500,Z2367,Z3505⟩,⟨Z774,Z1605,(R u50 Z2560 50),Z3937⟩⟩,⟨⟨⟨Z287,Z4052,Z287,Z287⟩,Z1083,(R u101 Z1935 101),Z2869⟩,⟨⟨Z484,Z4138,Z484,Z484⟩,Z1228,(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z652,Z1516,Z2388,Z3645⟩,⟨Z803,(R Z1658 u92 92),(R (R Z2646 u113 113) u123 123),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3962 u90 90),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R Z295 u69 69),Z4058,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1101 u150 150),(R u101 Z1940 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z493,Z4145,Z493,Z493⟩,(R u57 Z1248 57),Z2256,Z3293⟩,⟨(R Z673 u142 142),Z1524,Z2406,Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,Z1787,(R u50 Z2764 50)⟩,⟨⟨(R u7 Z344 7),Z4078,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1128,Z2030,Z2908⟩,⟨Z541,(R (R Z1388 u89 89) u92 92),(R u101 Z2311 101),Z3321⟩,⟨Z703,Z1562,Z2444,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4021 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1002 84),Z1865,Z2799⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u57 Z3116 57)⟩,⟨Z590,(R Z1469 u157 157),Z2346,Z3390⟩,⟨(R u71 Z745 71),Z1588,Z2483,Z3916⟩⟩,⟨⟨⟨Z185,Z4039,Z185,Z185⟩,Z1053,(R u101 (R Z1904 u69 69) 101),Z2837⟩,⟨⟨Z457,Z4123,Z457,Z457⟩,(R u84 Z1215 84),Z2170,(R Z3208 u125 125)⟩,⟨Z629,Z1505,Z2372,Z3551⟩,⟨Z790,Z1636,Z2594,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3967,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,(R u50 Z1724 50),(R u37 Z2716 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4064,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1108,(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1296,Z2264,Z3300⟩,⟨Z683,Z1534,Z2412,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z940 u20 20),Z1813,Z2768⟩,⟨⟨(R u71 Z364 71),Z4086,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1137 7),Z2050,(R u57 Z2923 57)⟩,⟨(R u28 Z558 28),(R (R Z1392 u92 92) u123 123),Z2330,Z3325⟩,⟨(R u7 Z713 7),Z1569,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨Z141,(R Z4025 u90 90),Z141,Z141⟩,(R (R u84 Z1018 84) u92 92),Z1869,Z2808⟩,⟨⟨(R u65 Z424 65),Z4107,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2086,(R u57 Z3124 57)⟩,⟨(R Z596 u92 92),(R Z1473 u157 157),Z2353,Z3445⟩,⟨(R u71 Z751 71),Z1592,Z2487,Z3924⟩⟩,⟨⟨⟨Z247,Z4043,Z247,Z247⟩,Z1064,(R u37 Z1910 37),Z2850⟩,⟨⟨Z462,Z4129,Z462,Z462⟩,(R u84 Z1221 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z637,Z1509,Z2376,Z3610⟩,⟨Z796,Z1647,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z881,(R u50 Z1732 50),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z4068,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1119,(R u101 (R u71 Z1999 71) 101),Z2896⟩,⟨⟨Z523,Z4161,Z523,Z523⟩,Z1305,(R Z2273 u124 124),Z3310⟩,⟨Z695,Z1541,Z2420,Z3746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z950 84),Z1819,(R u50 Z2772 50)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2055,(R u57 Z2927 57)⟩,⟨Z573,(R u60 (R u28 Z1404 28) 60),Z2336,Z3353⟩,⟨(R u7 Z720 7),Z1578,Z2464,(R Z3903 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4030 u90 90),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1023,(R u101 Z1890 101),Z2817⟩,⟨⟨Z444,Z4113,Z444,Z444⟩,Z1198,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z602,(R Z1497 u125 125),Z2361,Z3498⟩,⟨Z765,Z1598,(R u57 Z2499 57),Z3930⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4049,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1074 u69 69),(R u101 Z1932 101),Z2858⟩,⟨⟨Z477,Z4133,Z477,Z477⟩,(R u84 Z1225 84),(R Z2218 u105 105),Z3247⟩,⟨(R Z647 u69 69),Z1513,Z2382,Z3635⟩,⟨Z800,(R Z1655 u92 92),(R Z2643 u113 113),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3978,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z885 u20 20),(R Z1761 u114 114),Z2755⟩,⟨⟨Z334,Z4072,Z334,Z334⟩,Z1123,Z2025,Z2902⟩,⟨Z531,(R u28 Z1347 28),(R u37 Z2290 37),(R Z3316 u124 124)⟩,⟨Z699,(R Z1552 u90 90),Z2434,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4017 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z969,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2788⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,(R u71 Z1163 71),Z2059,(R u57 Z3106 57)⟩,⟨Z579,(R u28 (R Z1415 u20 20) 28),Z2342,Z3384⟩,⟨(R u71 Z736 71),Z1583,Z2473,Z3907⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4035,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1034,(R u101 Z1896 101),Z2832⟩,⟨⟨Z451,Z4117,Z451,Z451⟩,(R u84 Z1209 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u122 Z3197 122)⟩,⟨(R Z621 u5 5),Z1501,Z2368,Z3506⟩,⟨Z776,Z1606,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨Z288,Z4053,Z288,Z288⟩,Z1087,(R u101 Z1936 101),Z2875⟩,⟨⟨(R Z489 u90 90),Z4139,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u57 Z1239 57),Z2250,(R (R Z3260 u123 123) u125 125)⟩,⟨Z653,Z1517,Z2389,Z3649⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),Z2679,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1102 u150 150),(R u101 Z1941 101),Z2886⟩,⟨⟨Z497,Z4146,Z497,Z497⟩,(R u57 Z1253 57),Z2258,Z3294⟩,⟨(R Z677 u142 142),Z1528,Z2408,Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4002,(R Z61 u130 130),(R Z61 u130 130)⟩,Z930,Z1788,(R u50 Z2765 50)⟩,⟨⟨(R Z360 u136 136),Z4080,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1129,Z2031,Z2909⟩,⟨Z545,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2317 101),Z3322⟩,⟨Z704,Z1563,Z2450,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4022 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1006 84),Z1866,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z405 1),Z4104,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨(R Z593 u92 92),(R Z1470 u157 157),Z2347,Z3415⟩,⟨(R u71 Z746 71),Z1589,Z2484,Z3920⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4040,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1054,Z1905,Z2839⟩,⟨⟨Z458,Z4124,Z458,Z458⟩,Z1217,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨Z631,Z1506,Z2373,Z3583⟩,⟨Z791,Z1641,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3968,(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,(R u50 Z1726 50),(R Z2722 u181 181)⟩,⟨⟨(R u71 Z320 71),Z4065,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1109,(R u37 (R u7 Z1974 7) 37),Z2890⟩,⟨⟨Z514,Z4152,Z514,Z514⟩,(R u28 Z1299 28),Z2267,Z3304⟩,⟨Z685,Z1535,Z2414,Z3691⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z945 84),Z1814,Z2769⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2051,(R u57 Z2924 57)⟩,⟨(R u28 Z560 28),(R u28 Z1395 28),Z2332,Z3327⟩,⟨(R u7 Z714 7),Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨Z152,(R Z4026 u90 90),Z152,Z152⟩,(R (R u84 Z1020 84) u92 92),Z1870,Z2811⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4109,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1182,Z2117,Z3158⟩,⟨(R Z597 u92 92),Z1487,Z2356,Z3469⟩,⟨Z754,Z1594,(R u57 (R u50 Z2490 50) 57),Z3925⟩⟩,⟨⟨⟨Z261,Z4045,Z261,Z261⟩,(R Z1070 u69 69),(R u37 Z1911 37),Z2853⟩,⟨⟨Z467,Z4130,Z467,Z467⟩,Z1222,Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z638,Z1510,Z2377,Z3613⟩,⟨Z797,Z1648,Z2639,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u50 Z882 50),Z1734,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z331 71),Z4069,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1120,(R u101 (R u71 Z2000 71) 101),Z2897⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,(R (R Z1313 u58 58) u154 154),(R Z2275 u124 124),(R Z3311 u124 124)⟩,⟨Z696,Z1542,Z2427,Z3752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z952 84),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2773⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),Z2056,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z574,(R u60 (R u28 Z1407 28) 60),Z2339,Z3359⟩,⟨(R u7 Z722 7),Z1580,Z2465,(R Z3904 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4032 u90 90),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1025,(R u101 Z1891 101),Z2824⟩,⟨⟨Z446,Z4114,Z446,Z446⟩,(R Z1203 u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨Z605,(R (R Z1498 u89 89) u125 125),Z2362,Z3500⟩,⟨Z771,Z1600,(R u57 Z2503 57),Z3932⟩⟩,⟨⟨⟨Z284,Z4050,Z284,Z284⟩,(R Z1075 u69 69),(R u101 Z1933 101),Z2859⟩,⟨⟨Z479,Z4135,Z479,Z479⟩,(R u84 Z1226 84),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨(R Z649 u69 69),Z1514,Z2383,Z3642⟩,⟨Z801,Z1656,(R (R Z2644 u113 113) u123 123),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3979,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z891 84),(R Z1763 u114 114),Z2757⟩,⟨⟨(R u7 Z341 7),Z4074,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1124,Z2026,Z2904⟩,⟨Z535,Z1358,(R u37 Z2291 37),Z3317⟩,⟨Z700,Z1553,Z2435,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4018 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z997 84),Z1851,Z2793⟩,⟨⟨(R u1 Z389 1),Z4100,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1165 71),Z2060,(R u57 Z3110 57)⟩,⟨Z581,Z1447,Z2343,Z3385⟩,⟨(R u71 Z739 71),Z1584,Z2478,Z3908⟩⟩,⟨⟨⟨Z182,Z4036,Z182,Z182⟩,(R Z1046 u5 5),(R u101 Z1898 101),Z2833⟩,⟨⟨Z452,Z4118,Z452,Z452⟩,Z1210,(R u122 Z2155 122),(R u122 Z3202 122)⟩,⟨(R Z625 u5 5),Z1502,Z2369,Z3524⟩,⟨Z779,(R (R Z1630 u64 64) u160 160),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3939⟩⟩,⟨⟨⟨Z289,Z4055,Z289,Z289⟩,Z1089,(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z490 u90 90),Z4140,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 Z1242 57),Z2251,(R Z3262 u123 123)⟩,⟨Z656,Z1518,Z2392,Z3651⟩,⟨Z811,(R u37 (R u1 Z1672 1) 37),(R u84 Z2680 84),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3964,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1712,(R u37 Z2703 37)⟩,⟨⟨(R Z298 u69 69),Z4061,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1105,(R u37 (R u7 Z1962 7) 37),Z2887⟩,⟨⟨Z506,Z4148,Z506,Z506⟩,(R u57 Z1254 57),Z2260,Z3298⟩,⟨(R Z678 u142 142),Z1529,Z2409,Z3668⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4004,(R u65 Z62 65),(R u65 Z62 65)⟩,Z935,Z1791,(R u50 Z2766 50)⟩,⟨⟨(R u71 Z361 71),Z4084,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1132 7),Z2033,Z2910⟩,⟨Z546,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨Z705,Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4023 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1009 84),Z1867,Z2806⟩,⟨⟨(R u65 Z415 65),Z4105,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨Z594,(R Z1471 u157 157),Z2348,Z3427⟩,⟨(R u71 Z748 71),Z1590,Z2485,Z3922⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4041,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1056,(R u37 Z1906 37),Z2841⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u84 Z1219 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3231⟩,⟨Z632,Z1507,Z2374,Z3604⟩,⟨Z794,Z1642,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z871 50),(R u50 Z1728 50),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4066,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1111,(R u101 (R u71 Z1988 71) 101),Z2891⟩,⟨⟨Z520,Z4158,Z520,Z520⟩,(R u28 Z1300 28),(R Z2270 u124 124),Z3305⟩,⟨Z687,Z1536,Z2415,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4009,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z947 84),Z1817,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z366 71),Z4088,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),Z2053,(R u57 Z2925 57)⟩,⟨(R u28 Z563 28),(R u60 (R u28 Z1398 28) 60),Z2333,Z3328⟩,⟨(R u7 Z716 7),Z1572,Z2462,Z3898⟩⟩,⟨⟨⟨Z156,(R Z4027 u90 90),Z156,Z156⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨Z440,Z4110,Z440,Z440⟩,Z1186,Z2126,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z598 u92 92),(R (R Z1495 u89 89) u125 125),Z2358,Z3488⟩,⟨Z758,Z1595,(R u57 (R u50 Z2493 50) 57),Z3926⟩⟩,⟨⟨⟨Z264,Z4046,Z264,Z264⟩,(R Z1072 u69 69),(R u37 Z1913 37),Z2855⟩,⟨⟨Z470,Z4131,Z470,Z470⟩,Z1223,Z2214,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z644,Z1511,Z2379,Z3632⟩,⟨Z798,(R Z1653 u92 92),(R (R Z2641 u113 113) u123 123),Z3949⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3975,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u50 Z883 50),Z1753,Z2753⟩,⟨⟨(R u71 Z332 71),Z4070,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,Z2011,Z2898⟩,⟨⟨Z526,Z4164,Z526,Z526⟩,Z1341,Z2276,(R Z3313 u124 124)⟩,⟨Z697,Z1546,Z2430,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4015,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2781⟩,⟨⟨(R u71 Z370 71),Z4094,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1151 u151 151),Z2057,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z576,(R u60 (R u28 Z1410 28) 60),Z2340,Z3372⟩,⟨(R u7 Z723 7),Z1581,Z2470,Z3905⟩⟩,⟨⟨⟨Z178,(R Z4033 u90 90),Z178,Z178⟩,Z1028,(R u101 Z1892 101),Z2829⟩,⟨⟨Z447,Z4115,Z447,Z447⟩,(R Z1204 u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z609,(R (R Z1499 u89 89) u125 125),Z2365,Z3501⟩,⟨Z773,Z1603,(R u50 Z2551 50),Z3936⟩⟩,⟨⟨⟨Z285,Z4051,Z285,Z285⟩,Z1076,(R u101 Z1934 101),Z2862⟩,⟨⟨Z481,Z4136,Z481,Z481⟩,(R u84 Z1227 84),(R (R Z2220 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z651 u69 69),Z1515,Z2385,Z3644⟩,⟨Z802,(R Z1657 u92 92),(R Z2645 u123 123),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3999 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z902 84),Z1765,(R u50 Z2758 50)⟩,⟨⟨(R u7 Z342 7),Z4075,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1125,Z2028,Z2906⟩,⟨Z538,(R (R Z1367 u59 59) u155 155),(R Z2299 u173 173),Z3318⟩,⟨Z701,Z1557,Z2437,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4019 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z999 84),Z1852,Z2794⟩,⟨⟨(R u1 Z392 1),Z4101,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1167 71),Z2061,(R u57 Z3111 57)⟩,⟨Z583,Z1449,Z2344,Z3386⟩,⟨(R u71 Z740 71),Z1585,Z2479,Z3909⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4037,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1050,(R u101 Z1899 101),Z2834⟩,⟨⟨Z453,Z4119,Z453,Z453⟩,Z1212,Z2156,(R u122 Z3203 122)⟩,⟨Z626,Z1503,Z2370,Z3545⟩,⟨Z785,Z1634,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨Z290,Z4056,Z290,Z290⟩,Z1091,(R u101 Z1938 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z491 u90 90),Z4142,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 Z1244 57),Z2253,(R (R Z3263 u123 123) u125 125)⟩,⟨Z659,Z1519,Z2394,Z3661⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1677 1) 37),(R u84 Z2683 84),Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292763 ok2292763)
