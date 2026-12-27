import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2425679 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11363446580124630417428) (lf 1013431976714764448) (lf 3195211)) (node (lf 14026940553) (lf 125907840311429) (lf 1925227) (lf 3473791)) (node (lf 119307817394327) (lf 5839151123) (lf 2023635) (lf 426028)) (node (lf 55528894275589) (lf 119311441764505) (lf 3350935) (lf 15436636262))) (node (node (lf 10000343173) (lf 1107986125593821334) (lf 15772442787) (lf 3539287)) (node (lf 46730922074131) (lf 876635) (lf 132507057823949) (lf 647175)) (node (lf 10404368998033204142098) (lf 119311307530389) (lf 7986798679) (lf 475188)) (node (lf 127005875298467) (lf 14967070931) (lf 3260687) (lf 14362001487))) (node (node (lf 1630343) (lf 69823216705583) (lf 1044961022799544484) (lf 3539301)) (node (lf 116558232961156) (lf 14832771277) (lf 132507192058031) (lf 10200907800)) (node (lf 12819095707) (lf 103367511405016791359471638) (lf 2089211) (lf 12214403126)) (node (lf 58827831877675) (lf 14832804045) (lf 3522845) (lf 139652204838996))) (node (node (lf 647185) (lf 1614019) (lf 1908841) (lf 3473779)) (node (lf 118209782145171) (lf 1712209) (lf 1085498367919587536) (lf 360476)) (node (lf 1335331) (lf 6510288983) (lf 1148555360443547838) (lf 15033172026)) (node (lf 16040452263) (lf 140202833862815) (lf 3359031) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 31339772698647) (lf 1859683) (lf 3440973)) (node (lf 1812127763) (lf 56630687899719) (lf 16040943843) (lf 229383)) (node (lf 119307280490633) (lf 14698602707) (lf 2056371) (lf 1597484)) (node (lf 125355399856260) (lf 119311374647448) (lf 3490053) (lf 17047249022))) (node (node (lf 11074117765) (lf 3825655833) (lf 13134568226422340206628) (lf 3277151)) (node (lf 15944596496389) (lf 1794253) (lf 1957999) (lf 14228185172)) (node (lf 15944730714125) (lf 121510599237829) (lf 17114783959) (lf 647220)) (node (lf 15637733541) (lf 9224371956933029675162) (lf 3522835) (lf 15301640271))) (node (node (lf 40133852274697) (lf 17114325175) (lf 61029942616103) (lf 3457383)) (node (lf 30238650343447) (lf 13758931085) (lf 140203773452463) (lf 10201096216)) (node (lf 1318945) (lf 122609976631495) (lf 17114816731) (lf 117659958689846)) (node (lf 59926403964965) (lf 69825498701915) (lf 3178789) (lf 131955757547606))) (node (node (lf 1433745) (lf 1613893) (lf 7584161895) (lf 3408249)) (node (lf 7896026205551489900678) (lf 53331750363153) (lf 974947) (lf 548892)) (node (lf 11208532131) (lf 5973401625) (lf 1040481) (lf 17046683706)) (node (lf 3691421747) (lf 8265145767599913156766) (lf 3440955) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 105015642841255) (lf 7181492323) (lf 3424597)) (node (lf 14161191059) (lf 48933166964805) (lf 62129722712109) (lf 425991)) (node (lf 972865490711134356) (lf 1744981) (lf 1126035161941164210) (lf 14227767340)) (node (lf 56628540203047) (lf 6376104027) (lf 3383707) (lf 14362001480))) (node (node (lf 7231862348606289805445) (lf 11585104751532957909034) (lf 130307497681093) (lf 3490145)) (node (lf 46732801155093) (lf 1794243) (lf 61030076833839) (lf 15301640199)) (node (lf 10478164980977407000588) (lf 990910679573217428) (lf 16577650871) (lf 15033172020)) (node (lf 127554490237064) (lf 53332555702301) (lf 3326231) (lf 16107823216))) (node (node (lf 9731907717) (lf 140200551833759) (lf 108203214755541699262988326) (lf 3244399)) (node (lf 47832447049751) (lf 663631) (lf 9372022478413690945710) (lf 13892780056)) (node (lf 10805829785) (lf 9076770979996205891734) (lf 16779149532) (lf 131953610063926)) (node (lf 11068532859376786243596) (lf 105784551419033653416149022) (lf 3326247) (lf 131956428636256))) (node (node (lf 927837191354318982) (lf 55530236715013) (lf 62129454227529) (lf 3506553)) (node (lf 84628054252200188107210772) (lf 1080987069898670284) (lf 1007699) (lf 1695772)) (node (lf 12013887651) (lf 5973385289) (lf 3162371) (lf 1597519)) (node (lf 3691405331) (lf 106389051217826615441096736) (lf 3350935) (lf 3691405331)))) (node (node (node (lf 4630585349) (lf 135802505322647) (lf 15772459235) (lf 3359063)) (node (lf 7748434236364146507923) (lf 99135754527527676485877828) (lf 132507057873125) (lf 1105978)) (node (lf 1269787) (lf 12544182333624451366932) (lf 974935) (lf 15435874348)) (node (lf 15503515811) (lf 104576584825608357357961242) (lf 3326217) (lf 16107044936))) (node (node (lf 581639) (lf 1564735) (lf 130307766132901) (lf 3391845)) (node (lf 46732801122309) (lf 1679437) (lf 132507192090855) (lf 16107233392)) (node (lf 6375596055) (lf 1761367) (lf 2056315) (lf 17046683700)) (node (lf 1400875) (lf 14832853205) (lf 3195163) (lf 123159530176596))) (node (node (lf 24740957921293) (lf 565315) (lf 8781695141208057757862) (lf 3482023)) (node (lf 118207768879251) (lf 1712335) (lf 132507192107217) (lf 125354526933016)) (node (lf 123705863905425) (lf 53332287348821) (lf 140204310257855) (lf 647226)) (node (lf 7449468967) (lf 140202833862875) (lf 3391797) (lf 139653278580836))) (node (node (lf 5435957257) (lf 55531042021381) (lf 15638257893) (lf 3416479)) (node (lf 88520954929301) (lf 5839167571) (lf 679987) (lf 15301640220)) (node (lf 55528357404707) (lf 53332287234073) (lf 3285391) (lf 15033172035)) (node (lf 12282388627) (lf 123710025113761) (lf 3375433) (lf 12282388627))))) (node (node (node (node (lf 1106053) (lf 1387137825643986964) (lf 1013431976714698912) (lf 3244363)) (node (lf 14027071633) (lf 125908377182341) (lf 7181459499) (lf 3277185)) (node (lf 119307280507017) (lf 14430150867) (lf 2023603) (lf 12214255660)) (node (lf 10773348923200854310916) (lf 123709622509721) (lf 3416479) (lf 16107044931))) (node (node (lf 11074084997) (lf 1107989974220062870) (lf 1876069) (lf 3359067)) (node (lf 29139004465171) (lf 12175328519692063703106) (lf 16175177933) (lf 1105999)) (node (lf 10404369013426501148690) (lf 121510330785989) (lf 7986798647) (lf 548916)) (node (lf 127005875364007) (lf 16846151899) (lf 3293455) (lf 14362992726))) (node (node (lf 1122313) (lf 11732696719070564040734) (lf 1062975421309026468) (lf 3359079)) (node (lf 1237015) (lf 15906513101) (lf 140203907735727) (lf 10200973336)) (node (lf 12819095703) (lf 103367511432038939215052822) (lf 2056427) (lf 12214460470)) (node (lf 10994736874783114616866) (lf 1008927827197329612) (lf 3178785) (lf 123159664394326))) (node (node (lf 9961593105864873607174) (lf 1630403) (lf 62129454243941) (lf 3506547)) (node (lf 118209782210711) (lf 53331750395977) (lf 132507124990160) (lf 426012)) (node (lf 2617548835) (lf 53332287348761) (lf 1148555359906676926) (lf 15301640250)) (node (lf 16040583343) (lf 140202699612375) (lf 3408183) (lf 16040583343)))) (node (node (node (lf 1204359) (lf 93696104730989123407855654) (lf 6913040483) (lf 3457357)) (node (lf 82814444134824463330082835) (lf 98531217785703672605851654) (lf 16846282987) (lf 1105948)) (node (lf 119307817394313) (lf 14430134419) (lf 1859795) (lf 589868)) (node (lf 1368103) (lf 123159866687640) (lf 3514795) (lf 647240))) (node (node (lf 11074183301) (lf 3825639449) (lf 13134550210374361710628) (lf 3293535)) (node (lf 29139004497941) (lf 1925325) (lf 62129856929895) (lf 14362402902)) (node (lf 51129237020685) (lf 121510599237781) (lf 17114783927) (lf 1695796)) (node (lf 15637717129) (lf 1810525) (lf 3162391) (lf 15302516836))) (node (node (lf 9739988966106397196292) (lf 17114325167) (lf 57731273252903) (lf 3539303)) (node (lf 47830836387863) (lf 15906611405) (lf 8855513644349823500462) (lf 13087473688)) (node (lf 18143888220177) (lf 9076798002144061571270) (lf 16846266589) (lf 123157516910646)) (node (lf 59926403915789) (lf 53332690034719) (lf 3211559) (lf 139652339056726))) (node (node (lf 1302663) (lf 46734412161093) (lf 62129454243913) (lf 3424633)) (node (lf 7896026205551422750854) (lf 132506252353741) (lf 974931) (lf 1597468)) (node (lf 12013838499) (lf 53332287332425) (lf 8523751521) (lf 589891)) (node (lf 3959857203) (lf 9371954918371161129118) (lf 3473723) (lf 3959857203)))) (node (node (node (lf 1597603) (lf 105015642841239) (lf 6913024035) (lf 3473749)) (node (lf 10403111059) (lf 57729259986953) (lf 59930565189677) (lf 1105972)) (node (lf 972861642219094152) (lf 46734814781461) (lf 2023543) (lf 14362001452)) (node (lf 10846928735012479320070) (lf 8255168603) (lf 3178761) (lf 15033172040))) (node (node (lf 73735) (lf 11585104751532957909018) (lf 130307497681061) (lf 3514795)) (node (lf 29139004465157) (lf 1925315) (lf 69826438291503) (lf 15301927012)) (node (lf 10478164982626875768844) (lf 972894631594852500) (lf 860217) (lf 15301640244)) (node (lf 127554490237064) (lf 51132995575837) (lf 3408153) (lf 17046683727))) (node (node (lf 10268778629) (lf 1144019320927797406) (lf 108203214782563847118569510) (lf 3285391)) (node (lf 84023517438318590189256710) (lf 647239) (lf 1974385) (lf 116558433779736)) (node (lf 123705863954585) (lf 9076798002144061472918) (lf 2089087) (lf 139650191573046)) (node (lf 1433647) (lf 105785658228184424664121374) (lf 3195179) (lf 139653010145376))) (node (node (lf 1187857) (lf 55531042086981) (lf 7047258185) (lf 3539321)) (node (lf 84628054252196339615170568) (lf 1008921229322190992) (lf 1007667) (lf 14227767324)) (node (lf 8338730055520019054755) (lf 48933972287513) (lf 3195139) (lf 14227767363)) (node (lf 3959840803) (lf 123710025212121) (lf 3547567) (lf 3959840803)))) (node (node (node (lf 2483200005) (lf 855784546461073558) (lf 15369789603) (lf 3408215)) (node (lf 1220629) (lf 99135754527523827993837576) (lf 16175177963) (lf 1597575)) (node (lf 32437673631771) (lf 12544200349672429617172) (lf 974903) (lf 16107044908)) (node (lf 12282355879) (lf 14967087323) (lf 3162383) (lf 17046683720))) (node (node (lf 1122439) (lf 34638576148527) (lf 128108474179749) (lf 3424613)) (node (lf 117108257235091) (lf 6241755205) (lf 140203907735787) (lf 17046683655)) (node (lf 10805829783) (lf 52232641470487) (lf 8523833403) (lf 12214288438)) (node (lf 32438747504683) (lf 123709890928845) (lf 3244315) (lf 125358553464916))) (node (node (lf 24740957888517) (lf 581699) (lf 9076843046387410583718) (lf 3359091)) (node (lf 100615985504407) (lf 1695943) (lf 132507057856721) (lf 126454038577176)) (node (lf 15100813465) (lf 48934106603593) (lf 140203773386943) (lf 1695802)) (node (lf 7449600047) (lf 123710025195679) (lf 3473717) (lf 131956831289446))) (node (node (lf 5436088337) (lf 97926681115943859833552900) (lf 16175145191) (lf 3359103)) (node (lf 84122774184073) (lf 6107603027) (lf 13651140118577370775602) (lf 15435874332)) (node (lf 29140078338053) (lf 6510288921) (lf 3293443) (lf 15033983072)) (node (lf 100067571941522) (lf 123709890961617) (lf 3408201) (lf 100067571941522))))) (node (node (node (node (lf 1204357) (lf 1387139475112755220) (lf 1013431976446263456) (lf 3260747)) (node (lf 936836693155217544) (lf 954875284410613892) (lf 109412288176133265261609002) (lf 10200743943)) (node (lf 88520954912905) (lf 14698586323) (lf 2056419) (lf 475180)) (node (lf 15369281699) (lf 123709622493337) (lf 3457285) (lf 16107724912))) (node (node (lf 13221568645) (lf 31339772813337) (lf 57731139264581) (lf 3211615)) (node (lf 46731190509587) (lf 1695949) (lf 15906676941) (lf 1695879)) (node (lf 10604470418) (lf 121510330785941) (lf 7986667575) (lf 1597492)) (node (lf 8486322024707295297670) (lf 14698569883) (lf 3326223) (lf 15033172047))) (node (node (lf 40133315338245) (lf 12819292335) (lf 1062977070777794724) (lf 3408231)) (node (lf 30238247673875) (lf 14832738501) (lf 140203773485287) (lf 100065759117336)) (node (lf 14966579351) (lf 122610110881991) (lf 2056411) (lf 13893025846)) (node (lf 129204361715875) (lf 1826911) (lf 3359011) (lf 125358687682646))) (node (node (lf 1187975) (lf 1728707) (lf 7047274597) (lf 3252619)) (node (lf 6715326495144419672198) (lf 62127843418185) (lf 132507124957392) (lf 12214255644)) (node (lf 2886000675) (lf 5973401673) (lf 1148553160883421374) (lf 15435874362)) (node (lf 1071961176664260774) (lf 140202699612319) (lf 3309881) (lf 1071961176664260774)))) (node (node (node (lf 1335431) (lf 93696104730989123407855638) (lf 7181475939) (lf 3375445)) (node (lf 10134659219) (lf 963883583311200390) (lf 9224444023324234498218) (lf 360455)) (node (lf 720660063086346376) (lf 14698569875) (lf 1859763) (lf 647212)) (node (lf 30239724199971) (lf 123159866671256) (lf 3522821) (lf 1695816))) (node (node (lf 13221666949) (lf 1405154423445291032) (lf 13134568226422339960868) (lf 3318163)) (node (lf 46731190542357) (lf 1794255) (lf 62129856897071) (lf 15033171975)) (node (lf 10478164982626875818004) (lf 121510330671253) (lf 16577781975) (lf 14227767348)) (node (lf 11141415048) (lf 51133398294557) (lf 3211543) (lf 15436734566))) (node (node (lf 9740205138888510980100) (lf 17114325151) (lf 108203214782563847118798918) (lf 3441003)) (node (lf 47832447000599) (lf 14832738445) (lf 9372026984762365821102) (lf 10201137176)) (node (lf 53328528777241) (lf 8191327264458147414166) (lf 2056429) (lf 125356540198966)) (node (lf 11068532859376786292748) (lf 69825498701911) (lf 3227943) (lf 125359358771296))) (node (node (lf 1433735) (lf 55530505183301) (lf 7047274569) (lf 3449251)) (node (lf 1253401) (lf 123709085556881) (lf 974899) (lf 589852)) (node (lf 11476983971) (lf 6510288981) (lf 925793) (lf 1597512)) (node (lf 3557187603) (lf 9371950412022486253726) (lf 3522875) (lf 3557187603)))) (node (node (node (lf 873787397950718084) (lf 105015642742935) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 12013723795) (lf 44535120437257) (lf 62129722662957) (lf 12214255623)) (node (lf 972865490711134344) (lf 12544200349672429731908) (lf 1040503) (lf 15033172012)) (node (lf 10847144907794593103878) (lf 6376087579) (lf 3211529) (lf 15301640264))) (node (node (lf 188423) (lf 11585104751532957843482) (lf 125909316706469) (lf 3228003)) (node (lf 46731190509573) (lf 1925339) (lf 110620845065368920025317422) (lf 15436144742)) (node (lf 2080595991) (lf 990909030104334484) (lf 729145) (lf 15435874356)) (node (lf 15570616456) (lf 123709890978005) (lf 3490073) (lf 17047347326))) (node (node (lf 10268844169) (lf 1564833) (lf 9076870068535266394310) (lf 3309935)) (node (lf 84023517546408279781031942) (lf 778319) (lf 7584211025) (lf 117657945423896)) (node (lf 15100813471) (lf 9076798001593970114710) (lf 8523735135) (lf 1597498)) (node (lf 3154468903) (lf 105785658223678075989245982) (lf 3522861) (lf 126459138850916))) (node (node (lf 1140957193) (lf 46734412128261) (lf 7584161865) (lf 3187075)) (node (lf 84628054252200188107210760) (lf 1080978823360118928) (lf 811091) (lf 14362001436)) (node (lf 1351717) (lf 5973385241) (lf 3227907) (lf 14228676692)) (node (lf 3959840787) (lf 123710025212113) (lf 3342661) (lf 3959840787)))) (node (node (node (lf 4630814725) (lf 1107989974220161190) (lf 15772475619) (lf 3424599)) (node (lf 15944596496403) (lf 99135754527527676485877768) (lf 15906726117) (lf 589831)) (node (lf 32437539397651) (lf 121510599237843) (lf 8523800663) (lf 17046683692)) (node (lf 15503581351) (lf 14832853203) (lf 3211535) (lf 14227767375))) (node (node (lf 1237127) (lf 34638576148511) (lf 1062977070778040516) (lf 3457381)) (node (lf 117108257235077) (lf 100344827939109294114897932) (lf 132507192090799) (lf 17046757502)) (node (lf 14966595743) (lf 103367511432038939215151174) (lf 8255266875) (lf 12214362166)) (node (lf 58827026571307) (lf 15101305045) (lf 3440925) (lf 126458065109076))) (node (node (lf 42334217805837) (lf 680003) (lf 9076870068535266164902) (lf 3391859)) (node (lf 118208171548823) (lf 1827023) (lf 1085498367919587536) (lf 131951596797976)) (node (lf 15100813457) (lf 5973401685) (lf 1148555360443678942) (lf 14227767354)) (node (lf 12819226795) (lf 140202833862871) (lf 3506485) (lf 139653412798566))) (node (node (lf 5436219409) (lf 125908377247941) (lf 16175145189) (lf 3383707)) (node (lf 119307280507029) (lf 5704933395) (lf 2056439) (lf 16107044892)) (node (lf 55528894341157) (lf 5973286937) (lf 3318163) (lf 15301640259)) (node (lf 1387139475112869924) (lf 123709622460577) (lf 3457353) (lf 1387139475112869924))))) (node (node (node (node (lf 1335429) (lf 1499191) (lf 1013430876934635680) (lf 3342667)) (node (lf 1543675923) (lf 1026932878448541828) (lf 16040960235) (lf 10201653272)) (node (lf 119307817394325) (lf 14295916691) (lf 2056403) (lf 548908)) (node (lf 15369281669) (lf 123159866687700) (lf 3482023) (lf 17046683715))) (node (node (lf 10000375941) (lf 3825655861) (lf 13134568226422340206660) (lf 3244383)) (node (lf 46732801122323) (lf 1679555) (lf 1080994218402152652) (lf 14227767303)) (node (lf 18143888236565) (lf 117112149942421) (lf 17114783975) (lf 589876)) (node (lf 11208532105) (lf 16846119067) (lf 3358995) (lf 15034081376))) (node (node (lf 40133852209157) (lf 12819292319) (lf 1892455) (lf 3424615)) (node (lf 47830433718291) (lf 15906480325) (lf 140203773485231) (lf 10201022488)) (node (lf 14966841503) (lf 122610110881943) (lf 17114816747) (lf 116560447045686)) (node (lf 11678343330) (lf 53332690034775) (lf 3522851) (lf 126458199326806))) (node (node (lf 1302673) (lf 1859779) (lf 57731273498697) (lf 3375481)) (node (lf 7895918115861830975622) (lf 44535388905489) (lf 132506990739664) (lf 475164)) (node (lf 87650737709102135901454371) (lf 48934106505241) (lf 1040497) (lf 16107044922)) (node (lf 1466419) (lf 140202699579551) (lf 3359035) (lf 1466419)))) (node (node (node (lf 1335443) (lf 93696104703966975552176150) (lf 6778806307) (lf 3391829)) (node (lf 12013707411) (lf 1035941177349128326) (lf 1941613) (lf 1105964)) (node (lf 7969714099905612644488) (lf 8043744303020015894674) (lf 1728691) (lf 1695788)) (node (lf 56628540137507) (lf 1794139) (lf 3547567) (lf 14227767368))) (node (node (lf 13221798021) (lf 11584834533905444192282) (lf 130307766132963) (lf 3342687)) (node (lf 46730922074117) (lf 1925327) (lf 69826438324327) (lf 15033491552)) (node (lf 10478164982626875817996) (lf 990910679573217476) (lf 16577781943) (lf 14362001460)) (node (lf 15570616484) (lf 53332555767837) (lf 3293463) (lf 16107044943))) (node (node (lf 84122371432581) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3211631)) (node (lf 47832446984211) (lf 15906480269) (lf 9372026984762097385646) (lf 10201194520)) (node (lf 10625756950164884619280) (lf 9076798002144061571222) (lf 1941725) (lf 126456051843126)) (node (lf 11068532857727317475340) (lf 69825498701855) (lf 3309863) (lf 126458870415456))) (node (node (lf 1433759) (lf 55531042054213) (lf 7584161893) (lf 3473785)) (node (lf 13745439023113) (lf 132506252353681) (lf 1007715) (lf 647196)) (node (lf 12013854883) (lf 53332287332377) (lf 211114689167456) (lf 647235)) (node (lf 3959873587) (lf 1843297) (lf 3244351) (lf 3959873587)))) (node (node (node (lf 1089541) (lf 135802505322663) (lf 15504023779) (lf 3539285)) (node (lf 12013756563) (lf 57729259970569) (lf 59930162339885) (lf 12214919222)) (node (lf 972865490711117960) (lf 12544200349672429731860) (lf 974951) (lf 15301640236)) (node (lf 12282290339) (lf 6107586587) (lf 3227913) (lf 15435874376))) (node (node (lf 319495) (lf 11585104749883086422042) (lf 130307766132933) (lf 3375461)) (node (lf 46732801187861) (lf 1053962173398220994) (lf 110621361578709332567638062) (lf 16107044871)) (node (lf 4228112411) (lf 990910679573102740) (lf 1693418338057388088) (lf 16107044916)) (node (lf 15570600072) (lf 15101305051) (lf 3522841) (lf 117661971955796))) (node (node (lf 684626317392527492) (lf 1556640) (lf 9076870068535266394278) (lf 3342703)) (node (lf 100615582834835) (lf 909391) (lf 132507192107241) (lf 123155503644696)) (node (lf 10805780625) (lf 1777753) (lf 115457101795695841518534718) (lf 589882)) (node (lf 4228243495) (lf 123710025195735) (lf 3375413) (lf 131956697071716))) (node (node (lf 3288473609) (lf 55530505150469) (lf 132506789404901) (lf 3219847)) (node (lf 84628054252200188107194376) (lf 1728595) (lf 811059) (lf 15033171996)) (node (lf 29140078338083) (lf 6510288969) (lf 3252619) (lf 14362894422)) (node (lf 12282388643) (lf 123710025179345) (lf 3342663) (lf 12282388643)))) (node (node (node (lf 78582687194285503361908741) (lf 1107989974220161174) (lf 15504007331) (lf 3490135)) (node (lf 29138736029715) (lf 99135754527527676485861384) (lf 16175177957) (lf 1105992)) (node (lf 50031738724379) (lf 119311307530437) (lf 8523800631) (lf 12214255668)) (node (lf 15503646887) (lf 16846135515) (lf 3244303) (lf 14228774996))) (node (node (lf 1368199) (lf 69823216705591) (lf 1062977070778040484) (lf 3506533)) (node (lf 83572884127876) (lf 14027432133) (lf 140203907735783) (lf 10200776728)) (node (lf 10671579287) (lf 103367511432038939215151126) (lf 8255135803) (lf 13087719478)) (node (lf 32438613270563) (lf 15101305037) (lf 3490077) (lf 131955623329876))) (node (node (lf 13691363460) (lf 811075) (lf 9076870067985174806694) (lf 3424627)) (node (lf 118209782161559) (lf 1958095) (lf 132507124990184) (lf 139648178307096)) (node (lf 1008894837821472912) (lf 48934106603545) (lf 1148555360443678910) (lf 14362001466)) (node (lf 12819226791) (lf 123710025162911) (lf 3522869) (lf 139654083887216))) (node (node (lf 10805715081) (lf 117111747289221) (lf 131957033582820) (lf 3441023)) (node (lf 88520954929289) (lf 6107619411) (lf 2023651) (lf 17046683676)) (node (lf 55528357404677) (lf 123709622509781) (lf 3326211) (lf 15302418532)) (node (lf 1387139475112869908) (lf 1013431976714764496) (lf 3490121) (lf 1387139475112869908))))))
set_option maxRecDepth 524288 in
private def p2425679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141446f8269057e0b1418c879b0c1a18542c8858b0c3217741018175087e11f423c87df0fba15b414487d3067a056c1e2840291c715043b481eb05f20d7447183190c2a162c2ee820311cf05f438e48e581fe06b2471c54111c309bc3cd48df8a12141427e8443087a06140d481870442035c00a465b85f20d7428c85390a0a07fc2eb85d90bba16442c1858b0cb619a430a84fb0a6e2164212846104d210f43ec4605832e08722bcc2a30af218122dac6330b691ff628284190ffa15420d9c8b9030e06cc21f8441058e0094142482782a6209a46ec0df0441236e28d822706ee14da46cc8b511af1fb40fe48cf8772233a46ac0b10409234e33e861891a3055c12b48cb8a0e232a467c3050669232e19785430a8a09f415b48b9830e0a0c22048b58dd61bc445a846111721bdc37684750dfa11b437d84730df2232c175849f09be12e43fe82b7119b15142a848cb916a1bb423986f908ea1bf4230849f09cd23262a08417098a127422b848d033206740e348c781b601c2462c305065d230e24c8419087922e62b688b90df9230605e8332917f12fc0cf8456917b14142af48b9916a22e42b486fe917322e425f86fb08da1bb245cc46109be127c37c84730dd922de124855e916b22d428985150a2e146c37f86fb0dca22dc37b856d0dfa092443ec54110f922de45a851b0dca146437a85170df6145437f851311720f7437e84bf0492159245ac537116e1bfc2b485670dee1bf437688b506ae1bc4375837106ca0df437986f50d7e0ef418183d702b60cbc45e8407057e150c15b48b586ae22d437983bd0802056c35f837d0dd922de29b88b70dea0d9437648bd877a154424d88bc916f22dc37b83770dd922f625182b6916f14a41ab86f10d160f742a0855d0ac2078c126807102ba10041de88b691770bbc20248b98ace1bfc28985190a361bd437283dd1137092444d48b78de622d61b886ec9167102c21448b182820492457c2f9067d22b614d8079053122ae058837303fe13e418c48a98a7608c2453c81303f918463368610914b147c11f820c9147077c0da48a18c020a8a44fc48f0aa116fe2c585be913b14ac10f489b8a82158244cc3dd0a5215822c0c5810c0d225e2a18545056d1fbe12587ee912b06d40b481b69127065c1104891833601c2447c82b0405223620b843c9117127c21f4889891e221e1d58550910b0b1c16285509107067c0d94881898601c243fc49f10f521f625f855e90f715042a848799032114243bc819085521d61cd855090e7159c36f4871832e07dc110486f90620802436c1e9044e0802435c40b08ca10aa434c2490a56157a433c24704ad2196409842a90c718f432c861290c3066c42ec85d048a088e281822290bf065c0fb821a90bb091410d47f1833606d22e0c58f0b8118e63f8863890b719e431c45af836e06d40b481888afb15f42d7410f82b6043a42cc35d10af0be418c48558a520d3a429c3af06da0c6a2dcc6770b7121462c186690a6d174e33b85d2909f0c64426c8010cd11dd63ba801490971aa43cf80708c7719b431d47558eaa1a6400a484982b6101a2d5c6750b55211e03182a30b3a19dc3004845828a1582421c21d0442050c07348418a160c7c220483f877a0cc2318c6330c6120f618183508c8f19b4323467b8cfa19ea335c66d0cd520ee20b847908ad20e640b8666906f04fc04980e4906b19fc30ec66d0c3920ce1b487909063163c2ef482f86060d2a416c5d90cf216ca415c8090bb920a605d83070661209e0ac80708feb09243fa48258cb613ea411c15104ad2086031804d0b3619d42c945a580c616042d2481f82fa07f240ec15502ba01c240dc5df0a6e163c33947f5849a01c402a87f4901701540da48098b1618523fbc5e10ccd10d63fb84bf0f2e12ec21a88090a2614ac3a0872703d2089c40548198c6e205e33e86428bc319f42f04815826604b402d811d0236203e00080630ae619dc2ce48098ac220243934577800215d62bb8574901310d43fb84bf0f2e12ec28b880904921d040f4880b901e1544247849f10161e540fe840b0852204e2ed88118cb218f2407c78d0eda1ff440186ed0f261e3c1b680b7101b14dc33485830bb207fa405c49f0e1605f43ca4809844e09243a0480786120d52402c1e903fd200e1dc83c1056d1ffe061820c886b11843fb84bf0f2e11943ca849f0aa210d416084e6886b1db43c687f70976127c2a887fd0f261bb41d584bf0f2e145c34f828f056e0e741dc878f06da1ffc27f8561047210d422281750e4e02dc124874103d2089c10085d70bba16442c585e10c2a083418b80c305f20d543c844358eda10d41428025036d200633c860e8fff10fc21e818705091ff61db83bf056d1fde2ae85270f2e1fdc23084650f2a127c26f47fb80020a8c2ba86650c051fe61de85508fef157429587410a521e442b182390a261a7c3c6824d049601c43ab87f703de1fe429b86670cd216442c185e10bb2083406180cd0d9a055c02a810d013607fc39347f9844e1c9a3fbc3570fc60bbc0ae84048feb06d40db816903491fce17784e48aff00042c0857e8fe319e433447ef849a01c23f6c6690fd719e42ec47e988ca067c3cb47e788f61f960cf81b485670acc00a47e38fc61f0c1b287928fc70d841bb87908fc31f843ea84690fad1f8623784650fb5) (ReplayFast.packedGroup 6 0x18a2d8c5b10be2195a2e8c6730be602dc4a945738ae600022e4c051035916ee3378811085916062f985ec85470a8c2c085d08ae319f42f341838002060c2b886750b9115d633e88248243048400085750b75180615184b50c0219dc327497180a604524b7c0550aca045c166802700bd25b61ae83750da925ae29880e3043d183e28485608bbf16dc29b439f873e0e6c2b045b78ce619a42f986790bbe183c2db81fe927324e42b0819b12d3142410e4967801600f4001803b018204324b2c4c309c5248e3ad892292c711cc29b496180aa04324afc47d09cd257623e86fc92b70c4c18a4959897e137a4abc37106da1e4a41dc52d1075194e262855e86a70b7416c8404869b0d3428083528b43194c2d048bd897e22f448b48f98a2a23e24aac5190a361d224a9c5df03fd2546113822b0d89253e05b890e8fff08e43ff431389ea0c4c215494d81b20d3a4a5c2f9062d224610f821d01b622424a4c19b0439251e01580c0928b11a423a879691c714544714943844e20124a0c247048a01c249fc5070ab924f60ad893b8492095a49cc52b0ac6158416f8509091608740cf84ca926f093c1288070926b234c333456580aa02122b1c56509fa158a499c47d0932106421f493185be0b64272492f85f20d02496c025035924ae4708792925313b4275890e924f105c48b492588c2139a491c69900e1248620b841909a1247e0c3843e923b07ac10143c785fe0f1c19e491b8cea15c400049198ac208e410545978cca165a48bc527097e115248ac527083e1442489c4fd1223128c2a8402180fe00840828056921f07fc4158316920f02ac48146078c0e0a8a482c36f0162240e07b882d03fd24060f4820e91ef140419748f5815607fa476c3b90751232e23e87d8912f08ac05880f6912713f410e485185f20d6c137831910c6109a401c41108261fea32dc4f1062d18f606480c5101d176613788f48b6f13e418b4591819a14941064587851211422c1c44d0952138a093c5410f6a150c3c4858b0f82200c44b87690a0a164436f81270fa6160c3ec84a504fa232c21e844306ae0dfc23081750f961ce4115851903d6235a2c1c541024e1f4c2c886df0f6a150c3c4858b0f82200c3b485070e72160c198835706fe1e6c3e5822b11da146442889048b0715042c587c1013616dc3da87890a0e16442a18803065e09a43cd87390ed207ac36f822b06fa23b40ff85d90bb6160c2c386690c7a14dc27488e7085516de2a087390ed207ac09387d30b221b7c2c587c106ae0dfc3cd87cb045623b428c880c8b1f163c2db459d8b3a018a093c5410e7215042c886df0f3623b4093864381561bfa2d9c4730f35049e09385410b221b7c115837b0ed207ac0ff85d90b0616cc07b80430cd214dc2b685170a361f7c3ee87e70ea516462a087b50a861e242c587c11006225c3b486bd0a0e1e6c39c88ed12021f4c2c887d904fa0cd4449809b017a02ec3a9801511ee236a2c8c5410f121ed444b858b0f821c743cd8543100624043e9837711da1da439c81eb02fa240c113865b0ea61f2c28c889304d20b1c15f89070c6e1644321856d0fbe138c27384a908f61f74144890b88161132449c507065e224c19a49038a0e07f42ed85870c7a235c274851908561f2c1348381065d24060ad8902824f150439c85410b161f0448086df0f3623b43c487690d7a049c04d80bd0176005448588f783d614e4284850509fa199c33485910b06179c2ec81ff0406089c0ba8753032e08740b9823911ed242e2a087890f6a225c2c587c10a86200c0a489010dbe240c3e9812701361da40f5850711b61d4c449832f0e3a242c46587d8921705f4485890d9026080a449c6bd0f1202f405d80150a1213f407e8892921709a416382bf120d049e2a0858b0f82150c3b487890f6a225c0f5880302921bfc29c8507066a09a416382bf04fa1e6c3ec88ed0e3a05f448386370c7a16442c385e70bb6080c0938233121308e412b4907885a21ac24a87dd0fbe11ec27348d791ae14da480c5410a861e243da88970b161f0440189070fa60524480837f0f9614643cd83570ed21bfc39c80ab03d608ac0ff85d90b0619a44768536920f053437f490583d6176447381fc9203141c48049038a0e0e14480c407057e0cba47fc7df0ada1f4a426c51905f214dc426831691fb0b2422148fb88ee10fa47cc51b0ea5180e30182a291ef06e411848f58816109a479c0df06a111c61378471085923c61d788ef86d623ba42bc26f10ad23be137831a91c7145c3ee461988f210fa30ac0e10441162e2a087390c321f2c32d876903d61e243da88970a0a1bfc05b81ff0bb217742c1858b0cd2185447187dd0f360dc4476853709d60c64134826f0fb2129423c843c91db15043c487b5112e1414230847308ea1f643ef84a511d710f4474c2bf09cd238e2a087390ed21bfc05b81eb0c321f2c32d81ff0bb2160c334879b11c3145c1b888df88da14da32dc5410f6a1af43c485450a12141c27e822704561d4c36f80df10c2088410f819f048e01c40ab8055022a0e0c1f5828f06a918662a08619016e1bfa30cc5410ed21e243da889703d6186424784a3094a1f7c3ec871d08de05f410185db0b0e18f4470842c8c33150430c88e30fb118662a0876903d61e243da88970cb608ac36f82270ea60be41ae85190d7a)) (q (ReplayFast.packedGroup 6 0xe141de877b0aa1282605589e10ce620c4102499b8a32146c28a875f0e761da4093899a918f14bc4634a07897621a231cc63908512816264824b0abd280e06d81149403045c09d811293ff0ef44fec331065e026c1348865040927ee0cf852f0439245e23d891690fb149c43e49f989ee10aa4fbc17d11ad27d623b888c93e702dc4f8c26f10b127be25c841d08ad249e23b892693db22cc31c853693d7199c47049e984d20cba4f3c2f309cd279627c834093c702742bb49e182fa1c124efc42712f325e414c49dd8a020cca4edc14501d517f62fe86128c1f04ec09e860e93b3026c198460f8c1e087a4ebc41b088210fc252828493ab0be419e49d3818604524e8c303065d273e021829c939b13d422649cb883a14424e4c3b9066126d625d89b50aa1271e40b844c938b200430d49c381621cfa4e0c427137f218c18a49bd82fa08124dac75b077226d24ddc14d01e126e620b845a936f049c4c849b587820f3a445c47d111526ce0ef81e10abd22ae3f588011155039609d80e493630cbc4d7c331135b00b414349ab87760bac20348c79282087410f81a3118d203e0fb81f904c1032e06580c7101d26a61ee882e847b08f411d8588934f07cc20785a6934b1034213499383de03244c949a389ea11424d0c4bb0a8e15724cfc603081e15da4cec6b70f06211a4bfc37d0f1d2276124889c84bb097412c8314806700cc4bf88469337092444c4999861214424cbc41b08852656278853d0a7e0aec3034993847a0832336c79f0cd9264624f8550914322844c7c49f094a26363d880130012004400a48a18fae1eac251801300122282457c519115d262e38d849f0e2d262637e849f0df1261e0f58832930b146c38f498384ca099c28842bb862e0aec18c43998ae6172a1c8c2fb023e0eb41c8839893030e441e8497f84ba096418c439185f60e4418b46818d0217f4226466d801219b24bec11d046d1e06004878092f70bac2734033806a00cc079497990b617ea4bbc641085525d6252849d109b1cac4264973818603ca4a9c4870995248604680e68cb31d140098009002219621b7c36f015a0ebc18b4835906a0cf2476c26f08551d562058450879f00243aa43c987920f3c423459f837e104c2cf459b85fa03142cd48c98e1e1c6c25186238012188a450c0110c592136009801100121932419c0b103fd1fd624a84708f130d341a7804106120c2c00982648f0b07043fd46238022004c3114755802600443aa478180260044319466d802619b21afc59106be08e41e285608eff06ec407451f8a3e082a3bdc50706611dde262841d09191dd632e83690c911dc636f837b0fa51db632f837b0cb91cfe0f4867503fe1c963f585e28e131b7c375c37d0f351b2e36588330d991b2e1b2837d0da91aa635486d706fa1e4a354c37b0d4b0ddc36646a3869a0d3c296828a8d371064288468b85960b1c19a467d80a2021233cc117021a0e0407546778a1e0cd233ac1e9041911760f4820a88b3116427f845c8cdb0044330466584961fd2331c47910990d7e292835e802b1ae400a465f8d5e197a32ec6870cb9196634b86588c9b1a4c32646618d521dd2324c6ab0c9118d635a86348c671a2c319462d8d6618b2315c6bd0c55188e34786228c3f1a7c30f45f18a8a23b215bc6a5056d0a3e35185f084c70104131428d85b60a32145c2db051d096e169825b05150ade34d82b68027004c15b400980120ada008c011056d00563c280148cbf1dec00a465d8d96005232cc73f0029193639280148c931ddc00a46358f020052319c6eb002918b63bf80148c571e2400a46238e12005230fc76d002917c63b8801485630ac400a426384c60052132c26500290a9e153801484c3098400a426784ce00522ccc5f10b31018e3168062800318b4000460b8c5a18aa20ac6650829173633285cc8be719dc45045738cee15ca2c6c6750b19059e2f98166811717cc045401f8be6007a2eac5f30ba916a633685a88b4f19e42d3457b8c6615ea304c6330c3d17fe31985fe8b4719642d145858cb216122fec6590c91171e32c85fc873319f41cc459f8cfa167a2cdc67d0b3513ee33084fa8b8b198c27d45a98cbe13ea2d3c65d09f512163268484882b18d420a43998c460e6215ec6090579168e30582bc82cf171c0b3459f8b8a059a045c5a90115166e2d3808a80c7168c031458d8b36018a2c4c59f00c5007e2c6801e8b0b161400f457b8b12007a000c57b000118f601a863c836700240d9484d8a4e2322300c2d70c01200e12f880290430d7442645e7806620821afc35f0bcd225e1ba88968ffb099c3fe48ed860a23b2459c465116522960f788a48fd311cc3f44193806e064a0cac0370329105612f8414896f0b5c25b44b585ae12d21eac2d507a90f4616a83d087a70b541e9427b84b209ea026c0330099012e019804a851700e414540d5806a0352069c03501a520de16f8920850b098414240578076015a17ac2d905e90bce16c82f285e30b6417840e7807a039a075c03d01d5039601e80e481d300f407444cb85be132a0d2c03f03490fae16e83ea861f0994187428784c20a1a266c2df0999133e16f84ce87db0b741f643e985ba0fa2146c2630519134616f84d0851f098c147402180760082412c03d106d195e205844e8bdb0f7420045e785f2033419f45a18b42) (q (ReplayFast.packedGroup 6 0xcf2483c14d120d1ec606b8220854b0a943d882d905be138a28fc1ef0a3d21e61c0882e8f1b0b6c16e82df0a26145428b851b0a321ed43d687450f46158c4eb893f0a0a085422f45bb86e209bc2dd8536855b0b7416f82ac86a7056c1a9470f90b6176227dc40b051221e42ec42af903607c2156c2490ac50a96152818b0e1e123c3d882db05b20b7416f893109ca1eac230847b0f5a1e3420585170eb61cac0be81eb116618dc3208811102e20c422881fd0512089c11587a30e8a1b4406f8531127e0d543da82f70a7613ea152c70f0f620ab415782a51141275e2958a16854b1d6c4eb87ad0816123c15682af05b20a9416f84e508c2145c2a7854d04461cac0f5817d085218dc320883103fa080c0f88227013602dc36887450f3e21a43da853b0aea0bdc2b48331070a1e9a52fca5f0bb524c623e893094e7149c50b49d788f6275a538c5670f6929be0c284a694db2864453c17d114d29ae2b387dc905b20b40784a6987ba0a3228ec51d0e5d299e48d859294cb07a42c8451f847e147a531c5091435298627282c309bd297e40888b28ebf09bc1b8875e90df21bc339465580c6195252ec5050ac1296e24d8658929b0c2c4a64a5587ba0e0c2004a37875e02dc17c8359121d289e09389c3877215422cfc22513850946295825083e308ac2cf40a1814207c241fc303107d285601f804108b1275e16d82df08b1273650b8a1488d711ac51342598a422952065c259146d00d601a80ca872314fc1c843c985aa0f224dac5211399267600389d691eb1ebc4ce478188f21e02307c22713690946128860e917b149c45e459f83d623d22cdc1f30b3d07c60f8859a8bb3119c2ec424f8a56093a479c53111e523ee20b88fa915f0d7445746158a62185251dc531147527d624f89f4931f12744c747778a8e1dda311c70f0c450f3e3ad83ce851701041454a5989fa13fc0ee81e30919294e3da800914a5295e1cd83ec8bfb102c17c828906b609bc22885fd063129561ad828905f2102c233826f085618dc31f88d30bfe20241a0829b0632030c021809b0225280650080ea86c703341b189ba8c5f019c02a80eb02290606138818108550f4e31783d294a71ed400980110c55294615f82f4949f102c2338428949b11ac14489cd91a6205c4e683409497067c29789b8949302c4523c26f063126e623c89b880471fc40cd8a47004606ba421ca2310850a36020828c948f01a402b87f092d725044b58070948b143c1a54a1982fa125450c4a4380a206da520c22b04521c7a51fc0ad11e11d562338754947b0a1c19a4a3b861603841aa48ed88ce102c476458788ce102c2c342e985d20a7a51cc20908a128de13682710ff528d601682849467137c27282c301060bca509ca1309c918261a086090b8928c625581c1090928761558a1c945f182431f4a2d894e1542486c49502fa243450c4a2b83f2039a514c55f0aba051c1f44a2784de102c2ec863713be205c26a844c944b0ccc19882c5050d288e01e803f0441093e0cd824f043928860d780230369122624485108c0b07dc30249a393460d0209fc19f0441024e049813e943f061c0db4a1d856a0f0a50dc24b0986157a50cc40b08c610a250bc2df05ba157250ac0710fde095c09e85609427121c268413f827e039a41fc37f107d28461ec85490ac1283e0fb81a1044128360fb8262941702dc05586d28c2b07e430a4781882e061c0c2826308b5088e37887808437088c10d4a098ada27e62b387d293c30c0c1bf83bd136126662a48529133124fe16d82dd05be14a449f835491fb0b3c47e480785621924131803d0a52201a45bc013116d26d60f4851b11ad22de0088009056e07ec4c148818a820b7c16e82d90de21ec439587450aba100c293852907560ef43d687a30f3e089c2348821816e20823afc31909ea109a31cc4ed09ee18e429b46998ebe1d8434c83770ead1a663af87610ad2049c2b687670ed21a644fc87650a2e119429b8669136a1d7405b83af0b6d1a663ad8699044e08ac39d86c7049214ac49d88b702ae22024dac75f0ec215b43b3870502fa15a43b481270fd6216c4f088b30e76123c29589b5116d27860f4822713c207f24ffc081036927e63af87610ada1d9c2b48769024e149c25f8757116e11cc39d870513ef146c11381e913ed267e0c581ac933710344cf48c581be14c41c0883c9103208c440475f933608ac36382270e76108c38288c514161d7a462c15b0eb61a6449d82571282091c462475f82fa266c11586c707060e143af87570eba09bc05b89f30c2e184c418881113f2080a462c055022e045410a808d01be06b401580c1077a101c20082ed07da0a1c462499b933628245058537141e1d942058a110d8e056c12b870502fa28541ab83bd13fe10041818305028e0fb41258a0c9423266c5048a0b0a6e0d5c1ba83690eba1d7c18189e113fd283e4cd8537142628443ad8a170ace1d9c23d84df09ce12e417583cf076e283a50bc1270ff228563ae83710ead284e4cd853714261d9c2b38769024e28142a78a0d8d321d6c40e83570bda2832502c5271409284e3ad84a309360f3c1db8a0f1423056c363837d0ead283e1ab840107ae28363ab83650ebd28265048a0b88e61d5a504ca0b14121b1a505c66910b619cc418870502fa07f410284f7013602dc214875d091e) (ReplayFast.packedGroup 6 0x24009801104cd23661f58354916f14bc50748ad84de216c400895b11dd14764fa849f050a00bc47d4513905608121f3c5431395068620f81a085b30a5428e8738852b0b6445b85170a361d3c14a86db01be238c2898249043e0dcc1f342d98a360a5428982d912d622b44aa86c50706056c4bf85ec915b144c16c896b115a0f7446c48ad85b2146414a85130daa092454788d106e6036c494429b853622b4025496b85b2146c289896b12aa29fc3a54a8591a22a0e549856092d70b642a0851b052a2a0c4b58249152123fe0be8714836714340cf81b311fd25ae28c896b0ada1f0a541c6c50dae24fc47cc56d0db91ed6004801315051cae1ee87b5098a1caa3c4c5470a92004a395c3dd10aa0d3418480410e5629541df80090f11217624f8a8485b3146428a829511f21b7c35e87cb01be0b6454581a310b90b6628a82950dbe14643e588f901be1af4289819f151e185411087a303ee01544b082d90c55230614188c087cf086c284856113660f9c46880708ca7151c3294a9387ce01c2548c0df151f067c10d4a8d80aa0452545c15702a201c2544c3e90ac52a1e2a483e30ab92a1623b84de9507004432e40dd8222045c06e805500e12a060b8848c9333002400880130c5925fe2a083dd0f6a0edc1df84c5054924a60cf84ed00e2143434dc4c908bd06860d0845a89db288c3cf875a89d71a6c4a044e9847212a41e28562809f013c08b4353833e29f411041b388f206ca16cc02b03590a561158513052a145c28d82d906a622dc3a783dd04921584302850909d225fa1a9c51301da0a5428d82d912520f7446c874109d613b42a0889113321d1c1a9874c9253144c494895485b3145454087c111f2238c09382d89503145447c851311c614643e58a810fb21e6c27584ed06a52a060cf861505b925fe12786d1127524a60cf824911b2086c10e83e1145523660cf824912d21582422c37512fd117e146845e8fd3010c0d64771898a107422f42d98a2a14643e582950a260ef41bf830314ea0b7a14ac2950a2e0b643de87cf01620dd449483af0df513a600580030c690b6628d8519052a144c27487c30e96067c30a879305ba0b62274c51b052a0dec2748747016224a41d786e489d3144c0cf877104920874284821b007a030c1bd84ed140a15840a2807104ae052403f81ad02ea07f446c85dd015616d407842958ee2211428b87cf15021f5428d85170e9e144c124837b09d213b42a085610df61c641e280ab029a05f40ff89030bba176c2da8631102203c4061821b0f2e1fa42158429052a123c1f883ab10f52a0642285170f9e0dec28d874f0ee2144c1248605116e13b42a089070ac21bec1f180ab029a07fc2ee85b501e2030c10f850d03f218d41418187001229ee24e8442916f145c28c87c6908b1dc40768513108a146c53d874b033e185416e88b694f7146c42287710a2629ec53fc5410ada1d4423d84bf12b2298424d855d07c60a9253dc5130ee2211428d8a7b01da22de0cf82490436038c10e85090c0a0c0c45b856104ae057c1f1834700fe0b7c0d683c10012062253ec50d033e116c5108a0c94f70c0c23c8417117229f42a08663120e144432c83e314f617c253ec19f049223fc10e4a7b8ac229e60a08096908b1dc4076851312aa067c124821d043614240fc884501cd29de2a3869a94eb11e420b88b911fe1442539c3c1135926e64dc87d708e61e624dcc47508de1e5247fc19f141a26e23fec19b00e11dc628a88e311f2067c07687710fa623fc23d81b500861ff437f48ff8a2a23fa538c3c10772294a506c1f9141922de2a388b69493004400a4a1786ae243a4ccc51b0a2e144c4638a1707ba22642ae8249049a1d3c20b84c50cb20edc18489990752025e04b8124942f146428b851312aa1f1c1248869142213144eb48c7877e231a4ebc0090022004c32449ad80220024009865e92d714644aa893f0f912506141827d056e00440098260927f12fc43449378022004c0048634920f0f04463c4a510f522de262886891230f74181837f077a20fc42a802d011a02fa440c0130c3d209e41881fc903b0a2c1a54373807a0dca3fec4ed120d0dce01f821a85b313ac27687b905b21ee41b987cc8fdf025c1d447b58a8215721b9c37314911eb629185210e910a9615288b68f570a944b547a7854a231a004c2a50011004615280108f130a943c44013854a004a3d1c2a512811e7e15289368f1b0a943f7475b854a22423a2c2a50ff91cae15288268da30a9440e4665854a1992038c2a500e1115613f833686a70dcc1a9883285bb11e416e435390562922016c32f005a0cc216fc32f066222144d642dd8f0206ba16dc3a30a210b664158832855b0ee41e08222854b1e341528455054a0ab4234846f0f5a1eac16d852714e10ab616c879f05be0a9416e86d106ea14dc2b382290f6a0ab43a242dd854a134c2b387b5055a056c44042d98e560a9416c82dd077a100c2b387b504aa24fa16fca7705be1ed412487450cce178411c875b03de150450b85290f461bc436882a514e61eb423483530e571e9c2b682a48de308a42c843538de20d4c4eb872b070a0eac1138a7494ef0a9449f8a7094eb20843cf44558ada1e9a16fc56705490b6e16d82df082e11e422a49d785b20b740ad84028b3f03342cf493f85ba0b7c2b149318512)))) (q (q (ReplayFast.packedGroup 6 0x130c519407f80fe2c7c37d407f80fe095c122893b162a0e341bc8a13071a2c5403f82570e6a1d940f586b50f461e5c12886da86f31cd43b281eb0d6a1e8c3cb86db09ce094604089e515e101fe58a86db0f2e0de41c683ef0d6a1bec52e8b1f146601fc038825109a20aac24389e680ff1e5c36d873500fe020c4f284e7091e08ac239863915e12c7e58a86db0f2e0de439a829508c208ac29b8673106207c43b24b1d83d605f45784b15963a092458a4b1d8d6a2c54531c93b0a5623445458a6309d90e363ea838d0c6b1cd435a822704561d3c36d847d136e2b7c31a8a1f80a6287a56fc19715bd26de24f847d09be035c4308a8b1276095c26888370f460aac4b080bb123d0e361c686fa933f0c0c1c08330873b07ac11b438d8faa15a439a847d093e1d940f584df09ce0fbc35a87dd136e12ec1608937144e0e6c1ce87bd123e28dc27f899f0f8e19941c64b1b8472083258cc4730f2d2976034806f02bd028608e80a0933f13fc52e48638cce17844cf820a8feb218c3fa4b178a8a150c49b4b158ad21f72589c56d0fb52c46294855e961f037c1c183dd05160d324e5c3710f2d13a6114851708da0a2427446758a4e272a0f6c2390ce9027e04f81ec8c33105c30c4b0d852a07ac29d85749487061c5214b0b88f629f44fd40d9861603641a8483584aa086408846818d02155c27a88348eff14ec11988a9023604743bf4b0985820bca40cc5871032293a340c6810aad12262a384890abd039607c808d01c92c1e56881fc956f29040668ab682d305a422f4b059432204c57f4ac788de2b1a581c2b700260024008826104ca0cba580c9c9066214044ad4345868a0a324f2c175036d13a606688d313ca26d4274834290cb21941014ab986ae0dc455886d2895712ac55c4aff83d6207a1b1c0ad06c507760ee81c695fb0ef4558899095f70dec29b4af986fa258a57bc37f13a12bd61b2853690c7218c4f84af3877a0cba578c47315df08ac1be88d692d314ac4b4855e95db0d0c49a8536917f14ac23d88be95d7001401380eb12c1280650081128d37067434d4ae98c6a18b6232862c95cf04ec07349cb8a8e272a572c519051211b4228483986ca145c41c85868cab0b5c32a84b695c712842734ae187c617c2416c82d100917b61bf85ec9577250455d4adf830a06ba56ec94108792b6e0b581fa95b305f452749a986fe26a24eac9d510092b5e0f786f095ab14dc3fb86f09193232424d871a91570a541ba847304de14dc4558668911311cc29b86691002216c44443a387460fb240ec3a107d90e361c6881c8e4b1c9422e4839907214da3cfc52b00e21e7c264855e9553128c5544ad3918e1274152447182fa11c2568c1e903d61cea235c28908d52b3e4d6849b0fa12b364c788a109361f5a4f2c52513c92226239826f0ebe222418d43e587ca1582565c1eb121d2b2644284a511192b1e0be8ac58c72235a4adc2b70022256a524c3af025909d616a827493ab033441647898a8e15240048789149109d616989d50f4102be057827483e707cc0df88a892f725ec48f4ac386ba0dc43c84ac18a8a0edc4c840b9817205ec10249c78016000c32e463d938e199a0c8c20b041a06440c7863c957f027c04480f0957b11342aa83429563141c2a1854515612aee250843c9573104422649e5819a178446989e4956f02ac39f49e593ca164255ac02f04c12ace2a18550956325041974a5b8946296a518c0bd0029013e05e804e9307014c512497788da11943ca4039807200dc228413f8a5e04fa4adc0090026260a2bec5cf0afa034a46ec1ef0a7625dc28f427584ea0c6a054c19f0a5e141428488dd08bd007e054801e915b0dac456494b88ce256a395c52d0e5516ee23985ba86a714bc1a944fb8a4213ea248c49114610d661ac894a89db14ac2764a398a4228e200fc271003d25fe296897e950b14a4542472b87061caa4cdc25f133529d62978a7486a711e41a944fb88ce13ea526c521149928c629e8a308e7f0a5439f48d7852a235a53ec50314f9167e292859e8bfb14842fe4a99882e2a622c3c5210b0d06ce28181b292c3055c4b04675852a19d222ec29508b9038629880e094e70ef45394a878a522a1a329c5270ca51dc62938770834314bc0d04aaf8846262a053c0a703db07b40ff48578a622372415c35b100a20ac42b4aad83d220ca555c4a50c4522060088009110125de118804782ca065200fc05b02fe011c00f897695530efc2a844af895e1212553c055022d2a9623e849f0e8a10f2551c3b304e60c522fec4670bf90e5e17c835d062d048e1cb82fd0245038618580e1069d2a862c0861689c3127c23e84e0889f075c22748fb932223ec4fa4a9f89361ed254ec46111292a6e31b842694730a24233840b0b4e18243228a3894f7106453d49c9860a272254cc479088126be4d789d09217119448545c59012171254bc3b912812a56533804a9527126c3364a458a062912539c3b914e52a4605b880494ff28940178332941f09643ec45c78b8e19ba441ca090fa11e060cf852f08f21e04441491f923e0a1421e49bf85ee0cf2043c301010e0d022b5c56b002925ae2b985cb03251ff61b987fd0435256e205826f137e10aa4aac4a310990f361e688ae92970ebc05b894a92531a643b148fb858a1472477c3b907820c741f38511056e) (ReplayFast.packedGroup 6 0x1fa005c1e9044e207c0be8a5e8007000c005800d03a6010401f803b0d2607a411380650d72159c315877100fe00f424e868f14da1aca01ec03d156600ea032c03d0076150c24d8550807b0034005800300d61abc1de8661075600ec31981d3008200fc01e806d0d72159c315877100fe11a434981e9044e019441086ab07ba16c450b834c821f15d4333406d801a002c001806b0d5e0ef433083ab0c66074c28d86930182089c032806d10421aac34b89c706ea177a036c06b0d5e0ef40d8406b8076150c15a81d300da01040068003007a002c1f7856d0ad2287435c862b093612ec34781c70d26123427f841914521acc1b9883d02fa0d5c307403b801a000c005803b021e197c2b6806b0d71043e1db83bf056d01ae087806b056d0dce00680030016118426e42cb844e2082035c00d0016000c01d806b0cc20e6c1db865f0ad218ac2d8836d075618cc0e9869303d2089c4a7410f801a002c001803b00d619841d581d305820b2c1df865f124a139c23e86b30d3e043c1138692821f0db40e9851b0a6e19a408788ac80d70ee41b9403b8006002c006863303a6146c03586bd0ace15a435c86af0d26089c0328559100a1fac33486350a6e118401d86b3093e2b043a28adc8c6b01ac35e85670d7215a4357855906ae18d435583650d3d18d6020803d107a0d3448983d7056d1566001800b001a18cc349806503a6089c28d86610362030440288310ce614dc1ae83750d561a5c34341b188c200ec4bd86b28077118401f803b001a000c2118189036101ae31a86b90ada1abc035800b10f6049436d823904aa1c6415b86fb0586156420147198d26000c005800d0c66074c10383d9100e17c455b89670d0d1bee31a86b90a821b6c12a868f10f6123c0e98693044e15b43578207056e2b4c16186b3080e0d5c56346db8a8218d435c86930ada1abc001800b001a18cc03281d3044e20142ed88110d1e21ec247820711321b6c2938a11056e2b4c16186b3158e0d5c42487748db71ae4036807f099628642b186b307b2231c15b463590fe000c00681890c69137657484bf1429126624c84dc8d6b0dd411484e913d5043e0ba863480cb026c036806b00ca00ec01e80b70156212c3438385021d1a5e01d803d0706043a2d8c041007a0bdc17c85b10d5518d601f803b035916c6294835483a71a5c0e9803f0a561af42b386b90076003400181b5035a11f40c4437387820ada0e9c00d0006002c34b85b1001a002c00181d30ad2197a0e9c69703a6142451141d38d2e0dcc35c81d3001a000c005862b10d2092425d8a1115520ada0e9c1d30c6a1a1c0ad89668c6b074c1b986b90d261454006800b0006198401f803b016208ac1ba81b508fa1acc444869e86e7159c0068003001618ac1b9869683a71a5c00680030016074c32f85690b61074e1de81d30d2e00fc01e869303d6088410d85090a1e092435e85670d1e1ae44c886b30d3e0b7c0be8af1070a1a1a2d8c62b06e709241b941d380d60194036892280ff1c6439a81d300fe1ef405b86fa80ff074c04d807f0f9e24dc41f85b10f8d074e31a81d30f8e16c43de87350faa05f43cb89f10c2e20c44f382028b631cd43ea817d00fe1f3c36d815b0b621f6c3f085670fba1e5c1b2860f12761d3a2d8c07f0f9e0ef436d838502b626ac58b87f905be126c44d41d38c6a074c3de86db00fe1f3c1c1815b077a101c57b82bf13c1074e0e9807f0f9e1b6c0ad8256896b153c27141d38c6a1f544a289cb09a61b6c03f87cf07060ce40ad88bb078a0f7c0e982ef12de101a0e9c2390e6a18d43ea817d0db603b414a86b50f4601c43a78ad10eca074c113886d0a76175c39f85710cf608cc1188557011204d40e084b50b62034a45dc73502fa01fc3e786db0d6a22ec3d1874f0f2e2c644e9c3710c1d272e36d807f0f9e0e0c35a87dd0b160f7444c88bb0f19251636d807f0f9e1cd40be82950fb612542b387dd161e1d3c3cb82270b7518d64a287c7126e1ef431a87db0ace274a31ac9370f7a01fc3e78735052a18d43b281eb03fe1fac334897b08c2272c29b49d38db601fc3e7838302b61cd435a87dd0b160f745878899080a1d3c11c878d044e1cfc04089d2928b25143de89378db601fc3e7838502b60ef455887f908022644252849d0fb624dc2b383d90fb928ce25d84de928b1e5c39a8a33044e1d3c31a87db128a29aa519c73500fe1f3c3b281eb06b60a540ff85dd0fd6202433488590a6e09a423a8aa50fb5284e40d8a90928b1b6c03f893d0f9d115605e84549177056445d489b860a24da448c1e309a11b6e3b28a130e6a226c36d807f0f9e0a541de86fb03e21fac33488910fb61e5c1be8af90a6e1f54230849f154a264427382bf162d224639a889b00fe1f3c14a85670fba2244365894494271ef436d83750e6a226c14a8a330f7a284c03f87cf08fa25ee24f874512f528ce3ed8a33128b251429b4a338db61cd444d86731062261c3b24a138db61cd444d87d511561e5a4f3c73503d61d924f2c09b0e7d226e36d822b0e6918e6295889a80ff01fc589438d86520cb408b410195160404430425183d607f203fc73500fe1d3c0f4838d04a21b6c38c817d15e21e5a1bcc5290f1a2a0a128c07f0e9e1cd4113838d0eca1c6457f87eb0cd2094423088db0f2d09462b487dd07de1ad433282571516)) (q (ReplayFast.packedGroup 6 0x95c1c087c30f260cac1ab831d0dee29cc14a86ad0ef21e9411c82490f461f4c3b0807312c207ac061821901ae084c357851108da0a2420484210cbe005c28e85e90c3a191c55e451d83e61dfa07cc31d14e60ccc05d80bd0cbe10840fb851101f209143d182190fb62a3207cc85f01f2095a18ec50f0a020c741928321022e015422ac7a30eb50c86280850f0fb6055c122875a80631c5445e8031135a183c22a874b09a603f4183850105e20c8419b80bd0cbe1ee407c887086430c0c26982f1060e140419080030f72014c28e47b980be197c2b287a30c0903f61978335020e02ec05e80fd05e2017c32f885f0aca1e8a22ac455065e0d5c3c984750211183e567855088ab226418187e302130a5411385370ce620c40f4860f103e05d453d87cc80631c5445e89110fa204242858501060e0c0c3dc82a708aa02f402983570f2611d445f874b0c1e05d40be803111fa1f3245fc7d10006147608680db07d214723dcc7d10f721f3423788bf0e96181412489f8917f05f43f1860e8d3f1f6c08a41098e2a0cbc19a835701fa02ec08480bd054e1ee434f85ae8f7312940c289968d3f11843e6803f02fa1a7c3dc48bd852a141c27e854314e626b4197833506ae03f404d80bb021202f415388710e96089c40287eb0cd22a7429b48bb8ace1f4245bc41f1123105c0fb8510911b00f446247b98c1e1d2a34bc5451385189e2398ac484b306c434b40c584b208ac3dc837501620a5444680c50e961bdc3b081f10bba1fac2da86690f2e167e23088ad0193067c20b868f007608840218972818b08ac05882951136031424f87cd15f21e4a062c22b052a02c41ba889b0f2e118444887d303d21ab43bc87a509be12a43b08aad0e2a1bdc29d823f0bae17742cf873f0ae219ec40480c9018a07cc1188557072207044c086270c4a15dc2f980af876602ba44dc67310622012448c1e9045602c414a88050a821fac44886690f861e5c230889b115b11b43c9489b89a606c42648a61150e2b3a446c25904561ee414a87d1111a1d2c55687eb0cd21e5c44cc4750f25224606683750bae1fac2f088d30cd20d7c107892f0f2e112c23b488d8fa209643dc85b114120924115837501620a5412b8149106617743f585b50cd203c43cb80c308d2198a2d8c1eb0ec1096636b82590f721bdc3b080b703d616c43a582271522175c3f585e10cd2220c2a0887d04ae1f6c495855890fb089c14a82390e7e082c061818b04961e343ed8055022a06d40d6835708c205d446b45b18ec207ac37b87b9016e09643e889570b62095c1248a088b630a543ed88610336030c06f80ff035a1f0c0ba82f90406175c469833f078a147631c8a0884b31ee428e874b0b6221f4468882304ae1d3c3fe80710006037c07f819b0f861fc40d6847d02ea1f3412c879290fb1d840f586f7016e1e8c02a803b0f26217423e87cd081609bc3fc485d8f46015401d81b7036a225410a8961005616bc3b2865e8b6311843c9846d0b62212e3a780550f4521263d182568a3b1bdc3dc8295044e2a444ab87eb0cd214dc230879308da11cc3e6849f0a3a23a426847e184921f8241fc4730f2520ee24e887a901f036c10d48078316067c3a5851f0ec11fe647f88648d03033445244b3851214844978a2f0bb1090629d824109661a023f3c8d3102e268a3f2c30308b61442080c3c107722632001c00302010de600183788fc3000c531476580061d923eec00315691cae001872a8fb7000c54540dd800603723eac00315091eae00187aa8f9f000c4e647c78006203a265c00309950986001826084cf000c13342b180060ac2159c003056509960018264854f000c15346a380061a8a3d1c0030f451e36001878c8eb7000c3ad46d180061b4222cc00308b101c600180708f7b0d9446f47a7852a1cda3cfc3bd15ed1e5e1ba853684f71f5c3df826904f6233c53d82b913191e0605589ba8eef14c447980df070623623bac457082e067c145476d878a155a32ec0030cba0984132835706ea1db457986608ee3130c1258562888f111c4484765888e26da03fc91700fd1a6e34d807e82d305a403f46198c3201fa33ac67500fd1d3e585807e8e8b22fc03f4735888e254a395c79f00fd1c66564807e8df720ec03f40a9815201fa09fc13f00fd1b6e4fd807e8d7b292c03f46b9953201fa359c8fb00fd1abe477807e8d571e0403f451d8a3a01fa34fc8b700fd0f9e1f3807e836706cc03f469790ba01fa349c97f00fd1a3e53e807e8d0f1cac03f4665888e238a331ca8f00fd194e329807e8c6b1dc403f463394ea01fa2efc93f00fd06860d0807e8b631f9403f435386a601fa22fc45f00fd0b7616e807e8ab3281403f452f917a01fa296c88d00fd149e4f7807e89bb21f403f44d193ea01fa267c92700fd132e3d3807e8993256403f44c58eee01fa260c91500fd12fe331807e8347068c03f419d833a01fa0ccc19900fd12e6260807e88ff132403f447b898a01fa23cc4b900fd107e20f807e833f067c03f44778a4e01fa22dc52d00fd1166223866488af11ec03f441d88f201fa20bc52f00fd0dce22384ca834b111c0d2434d88b201fa15bc45700fd0a2e22d807e83a7111c3f041b1897e01fa036c447099d01ae20e807e80cb105c03f4041888e134201fc44708fd00f6223828a80771f9c03f400d88ee) (q (ReplayFast.packedGroup 6 0x19445c84410a5a0614147856d0f5e133c0d888c309420a3454380108d430b5c23987b30b6219cc41880610362150443487430eb2089c57f870c8b630ddc14a853711b608ac2d887428b3f0ddc16982d1052a167c3d4847304de0a642ff86710a6e236c2b6822b0e861ebc2d8c7e10d9d167e03084d105ad131e14a84c70ad200c2263c2d505a60e143cf83bd0f4226fc197406180c21ebc2cf85b080c301842b6803085af15b43d7406185ae131c3d9859f082613d427b876f00c21a8416a82d305a20a5401e878b08da183c3d0852913521e7447083710ce619c446b88310bfe07fc41980a7053a006c54a467f8b2a012a307c4d5126a1ef22cfc4c70f6608ac11386cf0e861f843d7856d127a00c2263c59f098e16c616b840b0f5213dc20485b1111619cc0ba8826898f089c3a1822b0d9e0b5c20587a90812131c2cfc5670f5d131e445847d0eca127c0c287dd08790b5e2cf87af052a183c3d48465098e191c33f82d505ae1ab411582270d9e1d0c3f087b30ad200c43ac815b0a76095c11c85568d5b1c3430787a908ca0a54263864b10622bfc3ac46a98f1a095a307c60f0f5e167e14a8469098e205c333878b0ada00c4354859f0d9e0a540ad893d0e86089c47087bd0f3a1e841de85ec8b3f0a54115859e8d53159c3d9460f88fa183c11582270d9e1d0c56f8a1f0eca0a3a307c2950b62199c40b84c708da1e2a2d8c47d0b621b3c30780310ad21ecc22c849f0cbf095c26f84c30fb5183e2d886cf0f1623843ce838515f916c614a859f8f1613861be88de89ab0d9449844c785a60b5c22644bd8d7a1d4a255c1eb11ad10de0078007017d10c602a884887cb1f6c0cd88e510c10e36425803a86531fb40f842e58a920ca2163c1f90f6109fe0ab8aa683cb020408b407f884e1024205807e838b11dc0d8855e81fb019428840f9909e14da062c1b10ab9021e22b834c80631cc4062803105520ad42a283b9060a021c113822b0e961b5c07c87cd01fa134c51640fd8e2a05f41dc85450d5a1de43d287d10fc215442d887d3091e1bdc3b080fd116618dc32085711062080c04d80b31392000c12b82390f4601cc28e40fd88ae21743a740f981f226443e840f98c66134c07e82830f8e159c3e98869049e1cd42a84087877215142a8871503ca0ee42a285b104fe1d2c0e2808706ae1f8c41480f91411021e15a871503ca0aa426984a7113216c40e282f10f260ee41c782950d5a1de43d2853711ae199c339867102ea05ec0bb85e111a6205c41885ff100a026c467899f04d20a0c21b87c3058e0a242558299010e0b943fd42c78a8a0aa416387d308ee156402f87db0aca0ca63c683e500e10b1e40381ae838b1c540f28899052a071436b427f8552134c15a84a711320c141dc8545052a09fc35485370ce620c40ff809b1392233c1c58283086214c43e3851084ff134c07e828308621f1c288852b13f1079618283b90a8a1f442a88991091e1f343b0817d15fe176c408883f02132b14216835713d103e61f18ae10a5222c42b040318e2a031401880f90e9604243e88a090dae08ac14a85410dee02ac40287eb0cd21aa429b846108d211bc3e68719097e26b2084c74b03d21b5c11582950212071637b80ab100a1fac33486a90a6d042623081090a0a150c4d68abb0f9a05f45788792821304243e684650b0629cc48889ac82131184269898f1322137c53988ad08f103e636b80f90ce620c437b81f10ec103e636b822b052a03e437b8761015607c42ee85b50d521f442cf853681f31b5c11582950d52226429b4031818a1c5414a803104d203e44d68941058e09fc16482bf0f9a05f40e2874b044e04243e884e708ae1d84435881304a107163c9847304d21f1c0e2840b10d6223431b863f0f861f8c40b85ff0512113414c84a909aa138c3e841c58996050e0ab856481f300c413487150a8603e403585830fa2050c3a5819f082e1d840f581c50f9a26e40be8495085a190441882030136079444883e703f21f1c3ee892c83cb143c18f8321154e132a0e2c417033e18cc18382dc8287160c3e8826902121f3425f89f8821307a4113817d08de1254453842c81f300c408480f90e950426263832d06520c8c2a785430212260c0a1838d02261f6c06b819b038a1f740d6410986460ca4196841911821f1c288852b106a234458481091105050e1918329065a260c1c687db04aa066c0a181e50fa612f445d44c78a860aac3078ab3090e21a44fc40f98a861c5446c855100621c5446c854301f2234458481090fa228240a182918fb6095a0a1c06f098e2c44544410991a2208c45f84e281f3081c1918329065a09541c6811100aa260c0a18b090f1a094c50481e309c21f42018c715117a00c453980f90e96089c3ad82910472197c46c88ad021200f43f183030666026c39f80c30d460d440a3852914b2094a32fc715052229cc45e80f90e961d6c1e085830fa228243c6815705e225ba148ca730522160c3e886531411160e22b885e852329cc45e80f90e961d6c357810903d2089c14a88d90f261f8c1818333013602ec05e88050cbe175c2ed88171022234458488e30f9a102c50c87f90fa20a442c148e3830a29ea46cc48f093a002c3e648bf897a01c242fc49b0f7311e426f475b86ae0424357c79308ea11cc23687d109a21f3207cc0f90006) (ReplayFast.packedGroup 6 0xf42368c11d023e179a1a5c2d306951b3e0aa815d00e11af604c89908d67128c54946af85de00c2356c2ef077a2122332c36505120fdc1fa8671031617fc4e781ac89d31364274460f8a520b4c2b0460781321aca23cc00d07b611e4303440582ba05542024607855e0ed45294499823a0274096447988f21262062c4770189180e2948a768a3b267c4148a00862f0be41ad83168a2710f421f826902ea144c18d406180c214722f9c0610efd179e03087fa832301840c845a580c2266a065c061019500d603080348b4301844ca423d80c208f22cec061108d00ce03080328af301842bc458d80c217ca2c4c0610c0d152e03085a48a7301842d0445580c21672031c06100c5110e030858c8593018430142c580c21622153c06110050a8e03085e68503018440a40b1816221bc3cb420586e214da100c1fd0502081204cc665024e080404c86ac8403183c282847d11d5026615c809902ea152c0938539054e0e9c0308ad1059211d423687bf0ece1c6c3a886b70f061bf41b88227047e02dc10082c50bae185c2f085710722147c11881d503820a8c20042c98ace1efc4e98750854f049c04c8187030a0a9c307817509fa142428285ed0f321d9c0f5868708da2bbc2b484430dba056c21e845500aa0b2415f80848d0f1af40cf8615051919963078099024e15142a185050022004c3ee843d08fa159c4c645c78ace1c6a221c1a90442035c34942c580c207ac4188581040608cc11881f302f6047c08e87848133049c2a28505013225d421f856708fa1cda04cc1270a8a150c282842301320044009800904c2171c22140998132199428288fd094a110c15f822b024e0b1444586928ccb141404c8227024e222c2b38750858b050c22a40998a0a129421f846108860b1415f82690a96049c28a80990cca07fc3f585690cd214dc1ab884507b6056c55c86cc8ccb13e40f5875d0eae0dc407c40998a960264140c1eb0cc9026628284a508860a0415f88fd0a96049c445809b0a72141c28485050cca1a1c0a1845502e602643338567116a02dc3df445589fa142422a4687941622d43f6856a8373078427141738dca02dc3a340998ae21784452823f0a3e030c1198231031604640dc817301320a9a332c75d016e1b9a2b5c6f310661afa2a5c5430a8a250428385050cca10f422088b9094a127c2a58a6f00220cd42b580be8ccb150c2a289410a0a19942a684428ccb11f420e8187030a06a433280ed0d0d199609386650d4315a407746658a8219942a185451282049c2838ab1066a0d5c35086ad8ace1cda350c1750136118427e85090d4208ac05f8537011a19cc110883115a20802350c5430a8a2504282860f0886061c0c2868788fa049c343856b0d27159c36e46878a86159c080456b8a8615144a081270a0e2ac419a8259017615aa307c1270a8a150c21185c68bdb159c09345c78ace22821d3c5670f310b6e1d082da874b0e941d385108b6314a416983830695167e0aa80708a5f056c12b452d833e06ba291c303135d13a62b184cf85de1e32263c3df01060f72250c52905a62682199c8cf06660fa412c447193920cc41f580ee80c30184394440785a61572202c07109721392201c15b07b5032622b80c88323148c0c84401847e2372120c52104810d9e1b384e8844b08944ea43ff844a20b21fec5210c1d00de01b896a87f7125456343f98a4224c21fbc5210f790fd6233883887e7089453243ef81de1bca1c3c3ef070d057e1f7815e87870fbc1e1438b87de0e2a179c3ef05e50bc61f782f087d70fbc1f543e987de0fa2018c40500610f86201803087bf100401843dd87fe00c21edc407006105660ac803082bb0574018415382a600c20aac15500610f5e1eb8030876f0edc01843b5876a00c20adc15b00610dfe1bf803087070e0c01843d987ee00c21dfc3fb00610ef61fe803085db0bb401842ef85de00c21ddc3f900610e161fa8030867b0f7c01842eb87c200c216bc3db00610b561ec803085a70f7401842d185d600c2157c3bb00610a3e1df803084eb0fcc0184259870a00c2077c3bd006101863c5806105a60b4412c803101de11d4147879d06e21c342b387b305aa09d43d4847104de25e213ac06104b200c407785670f660a3c3ce858b0ab20abc367815b06e20a5437780b705ae0a3413a86bd0c421d0c418894285af295434380df0d250b5624784950f52107403288c7123d0abe030828f0f3a0dc416882d301de11d411582950f2e19c42ff829904de1ea41348673106202c435c817504090a3e077847504b200c403082950ace1ecc23b8541077a156437786d10bda1d643d08365051e1b3c11582ae851f1b442f6838510521f3c49d862e81df096401880610f5e115c07787b303621fcc3c681b10a5e29a42b140ef80c21ebc22b8259006203bc1ab837d06ca0dc436787a10f3a056c4d5858309422782077c7af052a018412c8031051e0b5c33386710bfe19cc41888d308ae0b5416982d10b0612843d48473053a0a64134826f0f3a131c3cf86cf0f421c3419e834302fa13e40778200894325ec5528ac112810b5e22b853708e61ea45528ac10b0625044bd428f80c208ac11386cf071a1d0a12cc56905ae1ecc030828f08e609643d4428f851e09a43d9837705a60b442d885c705310a3e3d980610b3e1e7435087a9083a))))) (q (q (q (ReplayFast.packedGroup 6 0x6143f0803e844307dc2a981c300d600f4462856902b60964501822105620fb412f85670029097e0ad852f0d5e1e8a110c15b003a01ac0c2803f0a5e1e8c177896f07b507de035804f003a061c015803f034e1f840fb82210ad21ce2110c06b007a0ddc061801d030e00fc3f0802b118a15a43e582210642000c53f422180d61f8400e81870fb2102c144871d0f0e134c014801708c2145c076825704721e8c039867d0ed20b840f582130432088429e81c1092608c456c88110bd5088614482c90b1a165c327804b053a17e43f389b503b212da10cc26d092e277a109c53f05fe18220fbc15b04b2045a027c01d0f1e070c0fb861f030e013a0fbc01d030a013e02787268387035c05d81a6809f01ac00e8795007e1f843cd804f0a0213f40e181a714fe08640fb41c382ea026c3ab891d0bb62044459848f0ad21aaa027c06b007e1f843cd8795081600f446287910ed61a7400e81a908c205d43ab81eb0a760b1c0e1804f0c3e0584302870b04721e8c03986ed044209fc04d88650406175c2b88b0d115208cc2f982ff038206ec08d8276809f00740d4806b007e1f843cd802b042608743d18255009e08862b4825884270074287821314fe07de00182568387007443881a70056187a0d5c8610d3d069e43087db0219065e10a8256829f1e8c00e88610fb6009c086802b0d5a02a616d8564804f00740d380550f46086a00ec0a9004e00740a785670f91053e05483e503561e7c08a8569070502a6013801d07ca06ac3cf811503ee1f2c3ef856d0705009e00e83e503561e7c086809b03ee01ac0db846108fa009c3e5879b0e721da43ec888d03d6102c3e0826f11ce2192013c56903ee0f940d5879f022a043412b87a30706009a00ec3e503561e7c086809b0f42062c0fb806b036e0074054814f0f361f7c2fe88ca829f007417887670f321e840c580a900d60f940d5879f021a026c2fe801d036e053c4ae86f8829f14ec03587a1031606ac1f2879f022a0d5c086819704ae06dc23080a905f20c5c2de85e9013600743d18073047203b411084f704be104c20882f1115208cc08f811b029e06ec38d414f8d6e115422188f50ba6170c1d9814f03850c5e14485210c3a191c1fc855508a50bc63cf83e503ee06ac0868115032e095c3d18339004f1ab42b2802705b7017c1668784844317f417c852115ca191440085a7062e07ac1d587370d7a1cca054c01d0f3e0f9403581f70f4206ac08a819704b2095c0db84610f4601cc11c818b0f1e1f043df87730d4e1d7423e872d0de61eec0f5840b0b0e192c322858110b61c440c08060803b1e7c1f281f7035604540cb825908020be41f281ab032e1e7c03580a903ee1e84086811506ae095c0db84d3007e11843d18073042e08e4290809b031603b42b386bb0f0e1e6c39c8769051207ac37f858b0e3a08842eb85f90c1a080c18b8319057600741d583ad04d2154453d842f094a294c16d83e105c20a7402585950b3216342d084110b521242110c2890a4215c446988170fce0fe45728453027213bc25682330a96047c1e941ab8f42066c06d821511a201c20cbc33907ca07dc3d08257032e1e8c10a805512c204540d5838683ef02a4276824911a106ae05e80bb0ad218aa0b4c39b07d102a63cf81ad07ca084412b406b833e1e84035805503561a3c265406b8d3601a41c6819f082e07dc36d88570442092406b806b083e05a426682b5090e122c054841707ce0c742a840a9861e22da035c19f03ee215c36d8249082e088406b82390d36055c034807306a605d41c687dd0cc6005c01580290cfa045c03584cd05560bc412c80a90eee159c37f87390f361f2c3e0871d08bf02dc3fa40a98d6e1e0c3cc87670fae1cdc3e487df0f7e1c6c37e81eb13e62a84030406b82ae045c1a9838d033e105c054845f00d6142c25382f1077e15423bbc5670fb1142e28582c105da0cd41c346638566099c266845e83ef1a6c0ab80670a1e07e40fb87a901be198c08682490056283415887768f5307dc0fc850d0d36055c034838d033e105c22f87a90492084c266810d00560aca3d4c8d10d37105c26587a30a1a198c06d80df00e21a6c1c6825702b61e962b685690fbd1e860d6879f87ca10c239fc2270e7d079619b81e514a10d2e1bf83030a520d2a0a9c15902a601c23cec25905ea0f7221fc461131e10fc224c46d0f310ade0c584610952112422d82b68f2702ec518478b87120f7a3c2c2a905a20f840a383ec8eff09640778828867f0c04067833e8ef3115c0ce81ae887f019421f476f89b6154237dc41d02ba055403884b9033a0d3437d828c856f019415b4761852a24023adc47d123d1d6629887a312921eaa3a5c3030f951d0e57c879a8e630bf42f3472b833a06d2207c49709261caa00dc37108e609bc213875f085a269427a840f0036029418a857f075a0ecc2c443139002216c18a831b05f60bf405a83130e5705e42f345a5884e02d405285a48a271064289472986e20d943e087cb01de0c0c16f46ab81de15420d1c4770e5601c428481a304390d4e1a980d70d5518f623683f7051218f238ac5670f7d1c3621f84df03c220da13bc2770b391bde1db828f0cd9064603981908ddf0f7c16080308daf0a3c2a8460b82fe09c4215414f829e0a02200c5670f810e560f7853b080208cc2e783950c16) (ReplayFast.packedGroup 6 0x216c402809b00fe1c742b482590ef6069c109407f89a621ec24788c9119e09a403f42db85b6267c04d870106321af438d431982e21c0c113822f0a3611d413e42f182ae021216dc22f0e2e11cc0b887030a36267c15fc09b0e02089c13ec89b0a6d08be1ab836506fa0ddc38986c1045e274413e8523057e100a13ec9d10d7a026413e86ab03560f5c263879c845f0ddc07741d78bc2089c0f480cd0b220d9c3b081d70329071622c865e8353115c264417186320ca40b8871d035208e412287a30d9e0b6c38241a98e1606a417887008353071c0b8c0030d821c040b882950652154c3858319038a05d411788d511561fac38b87050cd20c742c584e108ea2abc0d443298e0215a438e82490e160c640e281750e0a15b418e871b08da1372190c09901f90c7618c817109550c660e1822e838b071411c82490f461c74382825505b71c0429d8515045e05c40f585670ad21c6c37082ef016e07fc2eb87eb0cf619a429b846109ce13942a784a90eda0f820e2c22f0e021b8405b8701052a05c438281eb03fe1fac33485370bba20242eb88d30dc20b6c38e812703890b6e29b846105b50716230822f0c720c642b6835910a61c6c3898269038a0f8c23288c9088a1c5a18cc639078a1184117860f05aa1c4c1cb8859115e0eac13480c3113a1434220887b0e2e11bc464422f845e1c02153c24f02b108be3888171045e1c7415382450f461c2c18c85690d9e159c38d80ef052a0bbc35e83db0e2e0d5c4b143198e3a1c143d182450ce620c42b3871b0ad203bc36782ef07b60964360831783e21b82187c45709c90a9e153870b05e31c6c0b8829500061b043a787050dc20ca427042db835e15a4163c19b02b10a9e11781c6852303bc2a886e103561c140f8830503d61b040ff825913b108be388822f0522150438d863910d215b435582d50356121c25342918e2208bc38d824902e215b415785410c72221448386ab0c1e0bac38b82c308de1c140f582770a1e0c1c14883db02b6057a148c25901ce227213bc295066a0cbc04d8357101908be117871084bf1dc436783e0848714143a242358a8e281a117c4d30492154c0b882950a8218e426e8869095212ec1088717081608841f187130c7a1c2a110c8c90c460f042a8421f8316195c0cf421586fe2742109c8c90d55064e226845103b2064a108c71d093e241c5138622838f159c38e402787ea009c31e41c386e21c2a0b8c22b02e106ae24e8aaa835315440b683b7051e188a067c52511a6205c3f383c708a2033c15341a78772151418282de82e3000c360416d8a9e150c15a84770ca611ec262855d028e07740b8800f098205b431a834902d203bc187419780b601640c3c1ef00c1057e2878501060e0c0c573821e82b3047c2cf8256829f095c09d8ae702be04941eb83a8828b05f4432411f82ba095a06dc21b04ae2b9c0ae8005001e062402b81ac81af22740a28638815300bc4964091874a0ea2036c4a5093a0042035c2d5076e0f82027c11f0236167201fc22f09e608d2014c05502b20452013c1d9006d007657285870826060a001c003004e03fc2184003803a01ac04882210006037c29888570c2a00f40d381ab043621c4287835500560e0c12482b107d5000e01f8029000606ac06b80910442007402781870485013e001804f005206ac061806b003a05d406d87e100d900fe04881b5003a0614035803f0fc2013c01480030356030c0ba806d80da15a43e5406d80da15a4507406d8e4e1e6c37683cd138a0d62014c00302b6045c0d5804f003a035c1888946800702440da806b003a000c01481f901ae0b1c430889d09fe13f4054806d029e00fc21c81c7091a070a0a7c0a9000600a406b81f9113a1e92054c003005207e406b889d0122086c0278311070e053a001c003009e0c4400381970fc20e1c29786ad01521e8a0cbc01d030a036e04881b5007e01aa014c003012206d4027831100d6007406d8849030e00a41c382ef007d036e0488221036a007415882130c56159c0c4847d002902460cd87db032e0242014c0290cf9024600e81a701b6085c1088249005606a402783110b5e00740358947012202643b285110f4a10cc20c81c38aa20a3c1db801081b7066c148404f809e1fc43ed88950386036c33081f901ae045444e82570f82159c3df85690706053a06dc04f0fe2036c00e41c3912a1fc400e81c301b700ac0d380db04290886123880e8387088412c87f10fb6219c0e1806b111a090e1588569042618aa110c7f10fb606ac501821580e206d410a88d083ef159c3eb416183d62432027c01d035201ac027816103ee061c0158029007e1f843e0856902b614bc08b87a30d5a15920fbc01d035201ac330816b030a215c01f87e10f8215a40ad852f0f460bbc054416183f2035c30a8861043622743ed87c1022a15a40a78714809f013c035803d003a06a446281c303ee08840b082b10c56092410d80db042714ac12487e11272095c1f4815a82c301ac01e88c50386097c230801d02c2061401f84d30fc21aec3c3871d0fb21ce43b486ff00d6102c1b282890a2e00740ba820703d6090c2eb8637040621ac45981810136028c1368493034e179c0618212848707ac20582890ae2205c2c3844d03b2064c2e685ef0ca212dc29e81c104620e7409b824284bf007403586490f96)) (q (ReplayFast.packedGroup 6 0x233c2f885730daa1b343658269023216542e5829b007e0a2423b81951231081600e82bf07f615641ab86cf07be0b4c36541a180a2053c36f829500421b74252849d0f6a0b540b8853706ae0f7426382f482e311d4366414f80421a4a028c54f0d7e00740778a0b0da60eac01086dd0d8e07ac0288951029e1b544b6839705f2183430b88d31062080c0ba817d0db218642b386cd0dbe0fe41e28638829f254401086dd10e60b4c31c405183d60a540ff87eb0cd21b3401dc4750409008612186c3003a1af436c817d0d8e07ac01d86cd08e6235c1ab83710d961b4c1818331005a27f41c384370042102c0b886ce8077090c35e86c312a200ec121815502ba095419d87fd0a12143c0fc85511222053c54f403b8d9a0b1c36f82430d7a1b0c4a882df003a1b640be86c70d7e1a1436483e107b6095c11c87a3048e01cc1a4838d068a00ec0cf8457034201440c481ae871b0b1c12186c3003a1af436c817d11da2b64369848f06fe0e8c355434983d618dc32085711062018405982028677057412a86cf0eb2036e0cd80da85bf0bbc35687a304ae05643a783bb033600f406d8a450eb1090e36682430936120407786d30d7e0a3c1d586850d921b1c00e86c314160cec09882df08321b6219dc58304850b7e3618a0b0d9a1b4c34286c902621d6c36c42c7858e0b7c121849b14650b7e43d84a309361ed416a825f0946126c3da82d509d10b1e16382df093621ea16fc2c705be244c43d87b509b60b5412f42df8a820b1c16f855d09ae21ea16fc2c705aa1ed4251887a858f11841d586bf01de1b4c12184a10daa1b340a286c312a22082121c3b7071908d62db88e0828b1504121846d0a56092431c823510d212a416381450f6a0e841f1839f0daa0e2c43f828905be1b0c36c801d06921b4c205826f02fa21da0a2c24308da128c19d86bf0d861b4c505839310fe1b6400e840b04de1b1c0f581448727128c19d86bf0d86282c36982430582128c23686c7003a07ac273847d0db2102c1378144858f09241c982c712d10e4e26181588487090c2ef438d851e1ed21c3c35707b60b4429186ca807f08ec2f0857108ba075401f418d8476063422e436781de28f21a9c0a5081d0d2628b890a86770f0443d41bd896206f424240fd88ee150407e433789a21af454b8606859319ec16486010af210542ab8629161a0cec1e8408f811e02fa145c47703620a2c03287d6866b07ac51b406985e627fc0348081065322540d24327851e088a18fc73308e61c9a18ec1ef047e22a218dc37d0e4d0c66343819f05b90c5e24d895486270f0448842ff878219da16dc2db0ada1bf451b87be85b715b43e442bf94da0072150c22b044e1afc00186e485231be414881d98dca0a8445a86731062076437142a1844e1b8a148c6e300061afc115825d916a19cc41881d995fe007203dc1f11251012633885ff0ce6163c024829d00f603d20c9c8d305fe15d41c983f882730dfc41740638926125c2c6403988e6182a01bc517051211340ec8039032600dc2e7830100c60d0409c84d483b7076c227422f881600e43aa844d03b20f2425b86550c9e0f2c2c64221892e124c400847304de097418942138a7608cc0f986d084230bec1d68314826309bc1b8831b0c2e184c2e0881111da17640bf8179092e072c3688130838f02642a841c380061d020d5c5690dbd060e4a88a410d8504de23a8536824307ac15081c10a7a0e741188137024105c60c4819d035905b64128354804b15742af824d07d1007600e871103861c2c38081710e060094113801d0e22146c2398a130dc103163f68a90804b05c43818701044e0074388816d0e2e00940b887030e02089c00e87110a3614dc23081ab0ad2159c1d5828f076e262c3708623016e144a012c70b004a1c4c370801d0e220d7417c81710e061c0411381e90a3602dc548882b121e1fac38b83ab0cd21af40c18536804b1c740b887030e02089c00e87110a36162c3858371004a0b4c3708a910fd619a44708537018a060e23a871a804b15b40b887030e02089c00e87110e3600940b6c67310622a443704025844e236c470846108e6262c264401d8e021c2c11781c70e3a05c4381822703d2146c2a086e1042214dc46b86670ce6178446988171062201405580b301461b0401283b901de0f04311848102da00f42b6871b097600743898529070220f43ff8b10803b05d40b887030a361c1c346801d0512058c1e381830bce0b8c332416d87720f040b6862284231c74239847508da1c5c38d84bf0421071e0e3870b08e611d423687170e36026435e8583077208820e3c6a102e21c0c113870b045e146c29b86731062084c0e38704842705c43818227013215a414841e586060dfc19841c782e21c0c01286c10452146c38b8af90ce620c418b41ab8d7a171a03fc1e507b5009603f871b038e08bc03f871b08ea06ac0128212835705c4381851b057d00960128717060a06ac43d421380fe1c6c16d8330804b01fc38d8475045e05c4381851b0846084c38e854110f61c0424782270a6e19cc334883110b6201404d831904d222142138287094e102c0028007004a07ec18f867486330cdc16dc56d04b1084e03f85c6804b0b7c0b88327110a0a1c012851c80ff1c0426982db051a08bc0b887030a36089c35e871708e614dc33986691062) (q (ReplayFast.packedGroup 6 0x2b52012c529080d005603f8015004a1d442b487df049214ac12780d700a21b6a012c737044e0a543b386fd004a00cc0f887eb0cd20512019c02500fe1e9422480950dba00740198737044e005403f83110ece1bf43c186b70ce619c441885ff100a094457f809b014602cc0ba81770fae15fc2b985f50b2a1e6413d837708da0a6c14487c90606267c3018100804b1cdc113807f0f4a009404a86731062201404d806e812b1cdc03f88db0f3100962a0803308ee01fc04a8303060a009423d898d120e26e204ac01501fa26e2037c7370ece09440ba8033002a150400e8aff0fae03f420e84bf0e321ae442083231601005639b86fd0ece1e9c03f879906ee02743a880150dba08a40a68509006607c405585690fd608943ef86690f922be427087d7097e1564483898d06f22b840338096802b01bc04a8015013a2b6a00ac01500de025404e81ad02de07ea00ac06f012a030c03f8799013a1d44287803301f603fc0298103002a28940b58737044e272421f88db0cce17840f6825680df01fc2878503006603cc007800702de05ac0d68055020a01bc1c08351144a00f416e410580fe03cc0b7816b035a015408285690d521f7a079c09d03f600cc3c989610a1e140c00280f302261f240d1838103560d441a78101144a11c401e84be822701fc019833900df15a43ef85090a061e342b0850f0f9e095c037810b02d20cc2079c07f000a00cc3c989610a1e1424281810d02261f6c0a883810ad21f7c3c689b30ac206b40da83330876062204ec09d0f3101fe03f87510f32027412187370fbe14543b3879900061b7437e822b03e21fac3348af909c21f5c050c4170631027600186dd00661d9c37e85090a1e1e9c39b822b03e21fac3348af909c218cc3eb407f8e6e00cc04e809b0dfa02ac36e815b04b203bc03f409d844e1d9c0f7803303fe175c2f0809d0dba09640ad80a10fbe2294061802901de0f7c1ed8a51065e095c0a382151039028611381ff0bae178443e852e813b1d9c0f782270dfa07fc2ee85b50bae178428d80330d6e264c05087df023a02743e486f1019a089411c820f01e6052c0b2823b0a9505960c587c90fd619a429b87df0bae234c2fb8165078a0d0c149844b04b5059623085630f320a342368473051505162708798813b0c0c169820501861cfc1ff82390292183c0a2809c81431d9c0f782270dfa07fc2eb85e10a36081c019853b047e147c4528ab701861f24050811d86fa1e62050c30306fe07fc3f586690bae19ec29b89b9056e155c1e286a280671d9c37e87830d6e1efc01982070a3607bc0d98737016e089c0ff85d70bba17842b888d30cf6202408e8375015e264c1c880a102ca075429d823f0a3e2adc3e4839513720adc2ab41d58d6e1f7c2c5856f08ee15641af86830f9214e4039837882cb07bc11d820b03aa0c74118856f09e214f434182bb0af1028611381ef016e07fc2eb85e10a36264c05080af0bba20242df83af10a605344828133052e006403a82a3009a0634533411d8e6e1efc3b3803303de089c37e80b703fe175c2f081b30dba04742b483350fbe162c3e4855910fa1f5208ec6dd0e6e1efc3b3803303de089c37e80b703fe1fac33485dd1012175c2f081b30a361e0c08e87c906ba0be442c83910a6e0aec06887df0b16156443e815881a315c42f0853b047e147c452831d161a07540b280d1084a120c164411d8dba1cdc3df8767006607bc11386fd016e07fc2eb85710bc206cc19c82bf0fbe14ec11f851f114a0c7411981d5008e046c08e857c857f150443e860e854f0e0c1ef41b38ece00cc0f787bf0dfa1cdc05b8227036607fa123c78d049606942e4421983c60dca0d9c7eb0cd223843cc40338dfa1d9c3df875100061b7401989b90e6e02be14a821880671efc3a880030dba1d9c37e80330f4e06cc39b8449043100ce3df87510dfa000c36e80ad06ea1d9c01983af0e6e08ac0f5856915960b6c3ef82f70a62092412780d700a203f2019c7670dfa000c36e80ad06ea1e0c35b82430fbe14ec00e8737045607ac0f885d70bba15c42da88090722091c11c87a3046208cc03981c10376046c03080af0065091e00186dd0dfa1d9c121873703e217742da87df0a2a0864230815904ae1fc40a48043112d090e12482a6843308ac0f887ed0f2d08161bf8854813b0dfc16983de811707d408e809d0602022c3108340835701bc0a880dc83470e0418189d1105200b413041a186361b0a0cfc115011a045a0cac49f0d5505161578788823f0b8c10c4119804206ac01086cd028a23e2028c5410ac2157c1b9873505560ad4244855107860c0c1f4403f87ae0f7a010c6c300421b74028803f12a204642a8811f0db2129424e87b510e605c616a863881c30f5c18480e107520f7c0aa8124823f008436e842300a204642a8803f12a2047c0b884a7090e21a44394171807e00740be8051023215444a886bf110a05c208fc03f003a008436e89510d8e05842b386df0c720924175811f034505c6247809b1416079434582ff0daa140418388430d9a062c40c819e823300842f686dc807f014401086dd007e17b42a8403f80a20a5401086dd0d0a1b242a686bf0d8e00740f5814f0dbe081436c84a5093a06843da86670ce619c416a81710bc220c42ff863904a207fc362817b02ee026c50580a303ca) (ReplayFast.packedGroup 6 0xc5c08980ff0042056c49d888114b6029e1b280a681ff05f41b4822b158903f607e825f099e03fa089c4a309a60426450810588e6220207ec54f00d7012c2a086ab00d60b44177887b0f1a0eac1c283b7064e1bdc26e860f0c7210d4426846d01fa0b2c32c406b820a056c2a086ab009601ac084828f0dee004c004801104ca098c2d880fd06ba213400880090026000c4af81a90cb200744cc862d13ed04264b2810504be0bac03884e30ab62342082c5410d560b1c08489650d9e0414163810912ca1b3c03585410d56012c14783270dee004c0048011109a257c0d489990c5a02bc34c41098a821aac02582d105de1e3426e860f10f60e141db86f701fa18e444086b50cb1041612f83db05a60e22081c4650203145c4f640ff8ac6136443d404b8976126c43d804b077e138a025c4bb01fe158c025878c81ff126c25d887b09360e1427140fd876e0a3c4eb40fb822e04341a389da81e70a544c240d786ba146429b866910b62004137801b111200e41a9842a81ab088400d40d382fa080c2ee88090bae02e400180d513ee034c3a040d588e615a41c1879105f221643ab8425161902e60be8311000602e43a0847315a2034e137820310ca177427a8809148d02e60be8423044e27dc436856908c2175c0ad852f0bc208e422e873f0316030c51081af022203040078188811305f4076835706da0d741b8815b0ed61a7400187410a5e07a443682390bae176c39f85710186045402187570a7608cc0f98089026a034c02385ad032e15cc13c858481631fb44de40758812102c3ba406f80aa067c317403187b6295c018401980ea1b7c00c87df00de1ce41138295008e02ac40287eb0f361c243348136807f0edc01f40a788e627da03ac07500de1ce405387d9024e00743cd847313ee0d5c39440a780ea01bc39c8227052a029c00a80b1017212742528a5301aa09644e4879b013611d440287eb0cd2056c29b83df06ca0f5c3e540d5814e00540378739044e0a543e0804715221fac334803b0f3502e60e380b180ea01bc39c82270dfe03bc1db828f0f82294c24e841915221fac33487c100de1ce4113879b123e238420e40a7813201d44c88195093e11f41db828f14a6106448f407580de1ce411380750fb215b400a86bd014e1fac2f1847d093e257c26f82c10162202c17940b18316078422e87db1211029e39c80470d7a01bc11381e9152207f43e08175126629c203ac01d0b661ce403781e9044e207c3f5866911b61e6a037c0750ea601bc00c809f8ada005203ac7690ea61ce40938003008e007436f8019002a08ac0f885db0fd6204433480750f8203bc355848f013e1f640be83fb08de04241b4874a813f1ce41158753052a12742528a53060a03f431940758ea6000c36f87390456006400a82950f2e11d43cd404b82ba1aba023c6e70522011c37980a7116a19cc418804b0dfa1af403a82ac8097007402386f3014e22d433988310cce1ba434485670ada1bfc1f789071076088c37186e702e207ac37686e5160e07fc0bd81770136012c4e486f504b21afc04f839903ad01d637186e703d601d40fe40a785421b8a028c03d0695012e1f781e4808f1b8c06a86f901321b9c0f5829500960c4437486890542007445a80510ce61b94418804703fa15ac0ff80a701721bfc0bb809b08ee156425f841d0aee02c438c80c3054a258417240d58dce0a8412e40b18096156445a866711a61784344820d047208f42b08073078a0de40584047847e012c37486890542035433386730bc215c4418851f063a07cc05c80a703760e6402340b1915e1bd2025c6e70dc60a84028804b0dc901460f58311116a19cc41880030ad5012e37186e7016207ac2118311044e035433988310ad607f40ba804b0dfa262423e81c50e1a06ba025c3110dce1b8c0f582270162007406a8673106215ac34486670ae202e40fe81770dd2029c0908175106619c42ff86691002081c04c84d308d2159c37f856d02b6014437683710096088c41d8a7b075609a41428315000e091c17c80d68097246c2c9838f00d6179c17082f504d60a7c039804a81af183c37a40b18df2119428b86e701ae1afc371822b03d602c40be801c81af1b9c00181d881ab089c45a409d87b60f841eb838880eb05d449940198dfe049c00c87c106ea02b439c822b00ea1f644c8879b0c0e0eac11a407580321f0439c822b01f5006600c86ff029a049c00e81950fb21e6c04e873880331ce437f80ab01ae1bac11582950f0e1aec07f85d70bba1fac07985e10b6a16fc40486690f821e0444b8a4906de214c29b83af06b22afc09a8297003204cc03a804d054616542c985b90ae616ac091818d01a903fe0f8876881e7049c11582950fd619a407987d9132229c42c180fd89c21e6a079c22b052a1d0a06bc0d70f8208ac07987d901f722ac3cd40f38ed208ac06b87c1130e1fac334879b11c2181a06bc6eb04560a543cd80d70fb21da40f5847d01e6190c0ff85dd0fd616d433480f109c2030c37d80fb06fe0c0c22d84790d460bbc19e83d700e2294c0ce852681f71f2c1468225097903ce1688ae281af1e6c115829508462be4339883100f61bfa04ecb1d0ed1025e0018748812b0ca40da407f8d0a000c34a406f80061b7a000c0b7015a02d4052822d00021792028c4a5051e21ea019c51b0452)))) (q (q (ReplayFast.packedGroup 6 0xfc000822700062b443a680490e8d000606b8009076e00742a287210d7a1ccc3938473006a0e0c39780270e5a1a44391838f0096123c035817502f20004001877908ae14bc0d781b704a6066402982d70282029c326403f80120edc025803507060b64013801d0d7a0e3c00c8037006a0d5c013801d0096006401f817d0d3207ac46b84730f1e012605b80d2807f00241db804b006a0e0c16c8357004e1af41c7801909a61eec3ca87c50ec60be405b877d03d62b2c0ff83b30bae17743f588090cd2000c42c88e10a6e03443a6403580120edc35e801d004e056c01f83df05ae0f6c177804700e20f14146804b05b20e3c00c8035006e01243dd87950f8a0be41fe84b9033a021a024c04702fa08043f5866900921e3c3db847315e9012656180b7017100de39186910e661cb4390872f0e4e14ec1ae82f904de11cc29b80f90cd202d4052880110b6269c2bf8aa30036124c2c4403580120edc35e801d004e056c01f83df05ae0f6c1778071051a012c00c852f048a078c0ef80350e661cb4390872f0e4e1c7c29d835d05f207bc51c8086806b089c3a3874d02e6022405c402780120edc35e802704b2069a013c02700120edc35e82a906fe148a013c04b003200242a283b7029e009c11587210a761cbc35e87330d221c8c29985351482145402386ab091e00740d3828d0e4e024c356807510c2037c00f86cf04721e8c1f08073078a00d421386370ae2234c33d80610aae13e425483f9061d00d600f838f006e10a431b857103e6018401a81e7027d00de0ba8179006a115c29640358a760a2412080350686022c30e807d0195009e00483b70d7a151402580190a2a053c355848f01c60d5c14680e50e461ccc39087270e5e2be423986670ce619a42f088170b1e216c074871f01fa09a413888cf0136032403a8587149e058c1448af90cce205c2c388d308e6009c01b80c7009103f603a842681d308fc56b40e580120edc35e804b00321454023807b0156175c2ee87eb0bc216d4334853712ee0324072869908e61d043c8823f07e503963b187c50d021d32071c009076e1af40d340df90c20562049c259060a0aa404980df05ae17c206fc2591242039c002836681af002406ac3b7119902fe29883551476038c09240a7861a0ea2000c35d081612cc27d885101ae0824000407d838212ba035c2f904de0dc421686410c7e1754404885915460c5405a80a50256073c027c1bf0382179a022c13b01ca0794074403986e2200442d80d4802705fc207401182a60e0c06e4009802600e407786bd12ee00e407786bd002611842c1811309ce1aac16885070012004403580bf06cd00e600984d30072160c02284a30211011601c858300261184273860705a204144cc403980261184269846d08ca2b34273879505a203f444040138096006400984810936150c35580470a2a007401c814f0b0603f442280450456206c03d40458d561cb439186910e421c9c39980ad110e04c201cc0130b06056c009801d0936150c355804b0032029c1c18047007a037c08780390e3e05cc568874106e2040438f40398a2a00e439380b7044e20143f586690a6e022407e879480730444348872309021c8407e81ef047e1ccc13780390c6e190431f863b0ae2175418e8197022a01140bf818704260b9c027404583de08fc18e8197022a09bc29d81d1008a061c109807d009f0ecc15e404584de02d42bd8131008a0ecc027411584de14ec0e484970426013c05a80450af500e6137840b03de14ec1b8851511da00e42ec81790392125c18e85e90c2216a41088730822302dc11388050fda2382087c4810e5a1a9c3b9875d0f1e07ac3a38227047e03f43dd840b00162bfc24b85d70bb615c440881810425037e29880df01b204444b880c0814f004c001801d008e126c2a186ab00960064053871f0e8e1d2405b8ad106ba040607e80d30e99029e02580190936150c3558047003a145405381010e421cbc29d81ef06ba0be407e87270e6628e4205810f0a6d040605b8ad1044e07fc3f586690a6e23841ae8790814f126c2a186ab0e5a1edc07e878f014e1eea07ec49b055610643ad40c5815a0e42027c231046606ec027401381fa012c00c801305720a3c16889130d7a007402380c50e661c8427384e30e4e115c223804103c2102c297814f0342007c080821d0d221c8c28a8a410e3e14dc11f81ef0cce15c418e81c1042504062848550818b004c14780fd008e0b4400e86bd0096006427384e308ae111c062852f01ff14540a7807b0fd619a429b84e106ae211436587950606102c0be89fc818b08ac297802080272134009822b044e008400186588027220402580190a2a004c062814f09c219cc41883cf03e2011a062c06b000619b432c8047018a2382009c88100260024008826104c6099c268877513321964080806b0cda0dc407f41018012004c008865d01ff27dc00e40fd8096006426984a3003a22840098009002203f40a7865d020203fc08a8a5b13ee0c5a08ac4a30012004c008826304ce1dd2080c4a30456213207fc4a30012004c00880fd0cba134c450801d091e04040be884c81fb128c42684a300d61acc26988a1003a123c02580190a2a05f407e85bb110103f6113800314b501ae07782591605012e269804b00d6123c251801d01fa0b4c16a89d71142) (ReplayFast.packedGroup 6 0xe0429b88d704ee1f14333867102f609a414382890bfe02a414c818b05c6033a020c0470e66000c5688037024e01cc018829506da02dc1d78a370ada16dc3e287d7159a14dc05f800d0936038c230810100820062039c0010fae159c018854d008e000439980730db201d43a6802f0266037c02587c500fa02ba03ac0010e6608ac14a89b9001201d2057c0e102b101ce018854f0006056c03987bb04b21dfc1ef804b0c5e04d2039c7330ec607ac0238311016e034a01fc18f0b35008e1db815b004500c639980af0062150c02386ab052a00fc36c822b00f615b42b487eb0fae035c33484df08c22bea01fc733015e1d8c0f580310a86011c00e86ab055600dc001874d0ada1f5c006897700e61f141c0879506ee236c46b867302ea20c4402809b035600fc13f81ad00e20bcc0dc407381da0aac39982950efa1ac41b085690a6e235c06b86730ce205ec0bb84e3106217fc17088050f2a0bcc051828900e615cc33f829c815f1eec0188543056a0aac39985510ec6011c1d583c303d602dc00087d701a61b6411580af06ea074c487856705f203e408a87c481a700043eb87bb0e660a5401b81ff0fd619a401d8794806305143dd80d313320f042a8812703ee05143dd80d313320f042a88031024d00de3998227006d051606a814f0e9a034c4cc8047024e15441d5828f05821ccc0a2836d0e6602dc14a814a829f1ccc0698999008e02dc14a80d5024e15441d5828f0582089c1b6814b8b6e15b429b89250fad035601881f681a703542b480d5008e289c3dd83af0e6602dc0a5874d03d20a541b68227146e16dc3e28537017e038c069414b8a8a052c43a802e829715a406a4145845605120a3c56d0fad051600186d8828308a428d8369019a14dc3fb820e82170f1408540d3824e25dc06989b8827f1c7c3618183019a2bb209dc569027300042b38014826f056c02a813580a6095a099c0df017203fa096c32305061f1c27540d381a60062089c2e3022504ae2f386d10a7e08ca091c23b047a278c14041218096040208ec0df04ad045e1968a34822b012c05f8018821b012c05f813881f707bc01940eb908a0dc43664089819603fa020c1e30082025402a805280d701ac32c405381d20394038402b800a014c0d6802b022e04341c180ea80d7089c42640498c76184418f80490e5900be05c80df0201003622b80310196049c06980ff04aa011c00e80e901ca01c400680df0472006426f8a6109ca123c24d8081054a0e3c071828d069a062c2d781b7000a05d4017802b01f6233c04481150e5a1c9c39086910e461ccc18f806b0e5d04561138a0b0e4a2012044c7410e3e1d1c3a680890d89044e24b83b100ba09b42d1400d866e127c00687b8822305f405b888f11e1043e181837f00961a8a085c4a901f9042600c82190201041606d80708083154c02040198aba0062080c561003103fe2af801881fb158c00c40f988f60062074c24d00310396125801881c70f8c00c40e188fe006206fc2490031036e261801881af12ec00c40d383620062068c55b0031032e23b80188193152400c40c78a8e006205fc529003102e62958018814f119c117409d8a42064a019c3690065024e0018aea80c30ebc030408f882206f2046c51909a9022e28b84e0811308ac45540878a4a0cfa004c37d001101f614a81d300f60da4115881a80ef000400a40758e6602ac13e406d85aa006202dc12d0266016c3684061815a0534099405780ee0ba2028c0c313c9012e169801880871424449403f80a601542b48019024e1e341898257050e1f6c08589dd143500de001874c806315a4000402d858a16742bb81c103ea25f2013c3b90d79009611381c280130dec42280ed0d960d5c00480ef0a460264181802d03ca009432e808d0d460f5c03686aa804b026407780270f3203b420d803100a2159c00c4009804a00641bd82a900120e9a018c30303ca00b404787e4804b0df41bd835700620b4c422834b007a009401b83b5055e220201bc4c707be1e34367847f0ac500962a3847b004900c607686ca80470f5c1534001806e009c00080230712012c03382ef02ba00c201bc023051a009c02580190002053c42280470a2a00241db801d0d7a0e3c01f82550f461e2c52082d7006e01c403d81e303be1fac334853708c225dc1a6403f81ae008c0008009076e1af4247825702921b3c06d8023004e012c00c8001029e211400483b7008e00d428a801d0d7a0e3c520803700c201ec56887eb120619a4021853708c21caa011c04b000200242a283b707ae0c241d4802305de035c26d803f104a1a8c1de805704ad01860a788450a2a25dc29b80ff0cd21ccc396870f0e4d015e0a088b104a6077c0028057036900fe0118009076e151435680e0804700241db8545113e008c0308009076e009c000809d0d9e0524184854507ae0ea4023804b003214540a786bd08ae00f401f80bf148100fe42280350a6e19cc33488310b1e200442d80f10186218401f807b0091008e0308009076e009c000809d0d9e012c00c814f108a011c01a8515003a1af42738405091e008c52085370ce619a4418880110b600fc07f804880c300241db80270002027435e846112ee1012024c7330ebe1c9a01fc72d100a1d1a01ac0ad01561cb2000c047006a0d5c0138009076e007435e804b0032)) (q (ReplayFast.packedGroup 6 0x2024c0650001011638c80008087290c000403f923e000201dca7b000100e64ce8000806b1af4000403192ea0002016c49d000100ae21c8000804b06140004023894a000200fc43d0001007620c8000803711f40004013893e0002008c0a100010016064806d076a0c1404840018002159c0024001802a00042b48005800a0072006c2390322014a005c00d013d001e0018746800b0014006802300290016003809f0062001c002804700161b0c09380111482037c099802f04ae035c009872d0626057c426839b01c6006a009c0050062001c023800b0d8611940288726802300c40038005008e002c361814d0342049c28b846515f6199c33988170b1e004405c80df026600bc12b84a901ae04f410f80e10436038c061884d01e20c4c01a4011800e0014018804700161b0c0d0871f00221c8424b848f0a2e119457d86710c6219a440086730b1e199c2f0814d0e46049c2058993004a1cb41898727003e004c0bc803e804b05341d78a3f06c602b442980c501ee09e4031803a802300c40038005008e002c39081270062001c002804700161a4439181a10d86145c2328afb081619a442d8427116605e40bf86670bc21c7c4c980110e5a0c4c337814d0e4e044c009854f062e0c14015401383de19cc2e086670ae21c8c34886970aa221341d5848109321b44095812f00b2048a008c669100219cc2e086670ae219ac0a683af00c202b413980c500b6196c02c808f0059002e28b846500160dec11580ab016214da005c46502321b1435289f6800b001c2b68127006211942058007002a011c005837700221a44391872100061c7c009872d062600e43978289023e00940218501000a208c46882f300e2036c07e84e3066609a414380170152062c067848f153500160018004804b049c1898007017a017c14380451046234412b802505e601c408388f701b612d2022c003024e014c072825500aa01bc178809506561dba01cc127062600f405f838110f2148c0128043034e03442a7805300e62132009c1ef06ee145c232840b075e09bc01c804d0c8a17ec0248497092604c405280b50026179c02788ed031e059c32040118062001c00a8465008e002c008837713ee049c00187470626011424786970aa2196406b84e305e60204033815711a201cc02e804280e702ec05e832b064a0acc02b8421017e2a042884045800600545688031000e119402380c7001600441bb89f70e8e1cf4076807f02fa145c20584290c6e19042b888d3102e20c42ea8203013602cc0518043017e025c144809d023e013c0e7804500b213c429e80a70119010e0018025000b03a402980e504aa015433c8005001e06240d281ac804b049c41188d1020a03fa005c1270a2e119401e87270386000c0be802513ee07a4583800b06ae0db41b085d7091e1e3c3c885e10d2e0c4c05f883d1102030c06b8042802305f41d7811109f2004202ec4ff0cf2123400781dc80af000c0ab806e80a3102c51f826f0c2e184c2e0881111da109c0e58060809b0bec108853f0b89012613783af081617644e086370c8218fc31d84f105f60bf42b885d5101223c405a8049009e08dc11880450252046c0ed8179039a015c016404980ba0b8c15e4045839e04a411b403b8b2a189402683d500f20fc201bc8a3012900ae003803d003602fc071816d0be1008e2b6800680370e2c4d8401186d6252a003c031024e000400a8047000e007406380ed092a00440a486cf006e095406980890f5a118c5208b050e3e068439781ef0a6e040c06681410ce605d40c5858f01a9004612b8011000e03b4077811d008a29040188047018e00740008015047226e400480e68023047400380310002005400e8495008e03cc520800907f61c8c348872d00361c9a003c001024e0084001815b000e096435580ef07b60b0c1ef804b00de0bd2003c02102b6095c0008031137200840ad8003024e03a4072803b0092008c05f804b0706253400881150dde030442680070056069407c4049806200044dc803b0e5a014c07482390042000c0798047018e005400e8495024e01f43938073019603d4024805100320bb407c8a2c809300c439684950d221c9c03a861b0006056c03783570e3e07bc3918055078a0f6404388af010a030c049896100be026c15c80490fea21442f4817902fe103409540f58006056c03783bf04ea014201dc0e500a6008402380c702b600740018001002a049c01d8023017e012c1c18011022a1bbc04d80f5054900ee24a815b000601bc03e835713ee1d1c01d874081c30874515821a8113038404440f582c203e2073c3fb0e3e03ec39740d58fd203d2028c15d02860f8404982cd00bd00a61c1801100a200a2069c0bf0241031e34c8720816f159404982cf00bd02be0ae825900dd01f60ae86d5012e1cbc037822702fa1e441ab862680f7032c06380f901fd01161bf804b021e01141ef407586b609bc17c880110b627c41088aa30b4901ce1b8846a807705f422f401b807619a4400885b0035010e58d80fe8083047401bc0df000602e40aa86cf0336218410e804303f200bc02580e6806303540398733052a00c436c822b008e01ec2b687eb0fae19a4006897715f500c603980310e660a543588003006e1d34568801d0a9e01043dd814709a600342518acd060a1e540d3897706ee) (q (ReplayFast.packedGroup 4 0x2403b84d30a5e0014028813702b603a402980e5001600dc07a855100621cd4015806d001b00640d68501034a0ea40078124801700140118051007a043402580bf07060374263810901b2251c08b803a801304ec0008041000a0004010813b0012145c0c18047001611a400680ab0a6e19cc41881f1100a1cea006c00b03060004010813b000a1c7c39081ef00460144393872308d2134c0048517007a022c33385e1002208e4006820d0066005c061872f021e012c05f828506aa0424185804f04c90046002871f01a61cbc14480cd027e042c5264009800a00f4365810d001203ac369400b80ee00062b6856900a2005401a8011005e0e6c01a80130002016416083c28003014400a801b002600d401383130016139c00082f3010627fc10b82568023001400a801b002600d427382c100d1002e02880130626007c34b84ff0a0a143400e895a800b0044005805b0009008e02880230dad00160658051000a012402680450072014c012803f005a0a941db806d00860ac418687ef00a900e60658051020201ec03682a4804b009401c405b801604e2002c0110276032c024805100161aac011802d054a01b4002810114f217c200dc01b002900060968000804f009c000405992be000202ac3210001014604c8000809f238c000404d883a) (ReplayFast.packedGroup 2 0x240018005000204ec004807709a6056c09b800f0a5e03a402980e5006e001c02880230016015c07a8551005a02dc39a802b00d60f640064007800a14bc0298ad101ca08e409b807708d2134c0ad804700221d0400580af0e92001c2e883f68023001428b802900ae0d5c46b853702ea218a007c0010276))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425679 : (runProg 6 (evenMask 217) (s2425679,get4 s2425679 0) p2425679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h60 h64 h84 h88 h92 h94 h96 h100 h122 h126
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425679 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1312 u58 58),(R Z2484 u128 128),Z3663⟩,⟨(R u71 Z367 71),Z1757,Z2700,Z3884⟩,⟨Z579,(R u57 Z2080 57),(R u121 Z2937 121),(R (R Z3999 u86 86) u90 90)⟩,⟨Z884,Z2253,Z3328,Z4094⟩⟩,⟨⟨(R u65 Z63 65),(R Z1391 u92 92),(R u121 Z2532 121),Z3724⟩,⟨Z444,(R u37 Z1885 37),Z2791,Z3917⟩,⟨(R Z621 u5 5),Z2147,(R u57 Z3013 57),(R (R Z4018 u90 90) u93 93)⟩,⟨Z958,(R u101 Z2313 101),Z3386,Z4116⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1568,(R Z2591 u122 122),Z3783⟩,⟨(R (R Z491 u78 78) u90 90),(R u101 Z1933 101),Z2839,(R Z3941 u86 86)⟩,⟨(R u71 Z745 71),Z2194,(R u126 (R u121 Z3132 121) 126),(R Z4038 u100 100)⟩,⟨Z1032,(R u126 Z2372 126),Z3458,Z4139⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R u65 Z1692 65) 101),Z2647,Z3839⟩,⟨Z535,Z2011,(R Z2908 u88 88),(R (R Z3961 u78 78) u86 86)⟩,⟨Z811,(R u60 Z2229 60),(R Z3260 u128 128),(R Z4058 u93 93)⟩,⟨(R u71 Z1174 71),Z2418,Z3572,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1349,Z2488,Z3674⟩,⟨(R u1 Z398 1),Z1773,(R u101 Z2738 101),(R Z3897 u78 78)⟩,⟨Z587,(R u121 Z2102 121),(R u121 Z2941 121),(R Z4004 u86 86)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z2273 u100 100) u124 124),Z3336,Z4102⟩⟩,⟨⟨(R u65 Z67 65),(R u60 Z1404 60),(R Z2563 u58 58),Z3754⟩,⟨Z451,(R u101 Z1891 101),Z2806,Z3922⟩,⟨Z657,Z2154,(R u121 Z3037 121),(R Z4023 u90 90)⟩,⟨(R u84 Z1000 84),Z2325,Z3410,Z4120⟩⟩,⟨⟨Z159,(R u96 Z1586 96),Z2601,Z3789⟩,⟨Z499,(R u101 Z1938 101),Z2850,Z3946⟩,⟨Z758,Z2207,(R u121 Z3143 121),Z4042⟩,⟨Z1083,Z2385,Z3488,Z4143⟩⟩,⟨⟨(R u71 Z321 71),Z1712,(R u60 Z2652 60),Z3859⟩,⟨Z544,Z2029,(R u57 Z2920 57),(R Z3966 u78 78)⟩,⟨(R u65 Z840 65),(R u60 Z2233 60),(R u64 (R u60 Z3270 60) 64),(R Z4064 u93 93)⟩,⟨(R u57 Z1239 57),Z2430,Z3593,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,(R u57 Z2499 57),Z3710⟩,⟨(R u65 Z422 65),Z1820,Z2757,(R Z3903 u90 90)⟩,⟨(R Z595 u92 92),Z2117,(R (R u121 Z2945 121) u122 122),(R Z4008 u86 86)⟩,⟨Z935,(R u37 Z2278 37),Z3341,(R Z4106 u100 100)⟩⟩,⟨⟨Z87,(R Z1469 u30 30),Z2573,Z3762⟩,⟨Z456,(R u101 Z1898 101),Z2819,Z3927⟩,⟨(R Z677 u30 30),(R Z2166 u122 122),(R u121 Z3041 121),(R Z4027 u90 90)⟩,⟨(R (R u84 Z1019 84) u88 88),Z2344,Z3430,Z4125⟩⟩,⟨⟨(R u84 Z179 84),Z1598,Z2618,Z3821⟩,⟨Z512,(R u37 (R u7 Z1962 7) 37),Z2858,Z3950⟩,⟨(R u96 Z790 96),Z2220,(R (R u126 (R Z3205 u122 122) 126) u128 128),Z4046⟩,⟨(R Z1102 u30 30),Z2404,Z3506,Z4149⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1728,Z2659,Z3863⟩,⟨Z569,(R Z2058 u100 100),(R u57 Z2924 57),(R Z3970 u78 78)⟩,⟨(R u65 Z854 65),(R u60 Z2237 60),Z3317,Z4083⟩,⟨(R u57 Z1251 57),Z2457,Z3613,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1386,(R u121 Z2519 121),Z3716⟩,⟨Z436,Z1839,Z2780,(R Z3908 u93 93)⟩,⟨Z599,(R Z2141 u58 58),(R u60 (R u57 Z3002 57) 60),(R Z4012 u86 86)⟩,⟨(R u84 Z947 84),Z2299,Z3359,(R Z4110 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,Z2580,Z3776⟩,⟨Z460,Z1905,Z2833,Z3932⟩,⟨(R u7 Z723 7),Z2170,Z3105,(R Z4033 u90 90)⟩,⟨Z1023,(R u126 Z2361 126),Z3443,Z4133⟩⟩,⟨⟨Z261,(R u37 (R u1 Z1666 1) 37),Z2643,Z3830⟩,⟨Z523,(R u101 (R u71 Z1988 71) 101),Z2888,Z3954⟩,⟨Z802,Z2224,Z3256,(R Z4054 u93 93)⟩,⟨(R u7 Z1148 7),Z2411,Z3564,Z4157⟩⟩,⟨⟨(R u7 Z341 7),Z1732,(R u84 Z2677 84),Z3875⟩,⟨Z573,(R u57 Z2067 57),(R u57 Z2928 57),(R Z3974 u78 78)⟩,⟨Z871,Z2241,Z3324,Z4089⟩,⟨(R u121 Z1277 121),Z2470,Z3652,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1313 u30 30) u58 58),(R Z2485 u128 128),Z3665⟩,⟨(R u71 Z369 71),Z1758,(R u37 Z2719 37),Z3890⟩,⟨Z581,(R u121 Z2093 121),(R u121 Z2938 121),(R Z4000 u86 86)⟩,⟨(R Z887 u20 20),Z2256,Z3331,Z4095⟩⟩,⟨⟨(R u65 Z64 65),(R Z1392 u92 92),Z2541,Z3733⟩,⟨Z446,(R u37 (R Z1888 u5 5) 37),(R u126 Z2793 126),Z3919⟩,⟨(R Z625 u5 5),Z2148,(R u57 Z3014 57),(R Z4020 u90 90)⟩,⟨Z961,(R u101 Z2316 101),Z3388,Z4117⟩⟩,⟨⟨Z141,(R Z1578 u32 32),(R Z2592 u122 122),Z3784⟩,⟨Z493,(R u101 Z1934 101),Z2841,(R Z3942 u90 90)⟩,⟨(R u71 Z748 71),Z2195,(R u126 (R u121 Z3136 121) 126),Z4039⟩,⟨(R Z1046 u5 5),(R Z2377 u78 78),Z3469,Z4140⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1698 65) 101),Z2648,Z3840⟩,⟨Z538,Z2022,(R (R Z2909 u88 88) u128 128),(R (R Z3962 u78 78) u90 90)⟩,⟨(R u1 Z814 1),Z2230,(R Z3261 u128 128),(R Z4059 u93 93)⟩,⟨(R u71 Z1175 71),Z2420,Z3574,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1363,(R u57 Z2490 57),Z3675⟩,⟨Z410,Z1788,(R u101 Z2740 101),(R Z3898 u78 78)⟩,⟨Z590,(R u121 Z2106 121),(R u121 Z2942 121),(R (R Z4005 u86 86) u100 100)⟩,⟨Z917,(R (R Z2274 u100 100) u124 124),Z3337,(R Z4103 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),(R u60 Z1410 60),(R Z2565 u58 58),Z3755⟩,⟨Z452,(R u101 Z1892 101),Z2807,Z3924⟩,⟨Z670,Z2156,(R u121 Z3038 121),(R Z4024 u90 90)⟩,⟨(R u84 Z1012 84),Z2329,Z3422,Z4121⟩⟩,⟨⟨(R Z162 u20 20),(R u96 Z1588 96),Z2604,Z3792⟩,⟨Z500,(R u101 Z1939 101),Z2855,Z3947⟩,⟨Z769,Z2217,(R u126 Z3192 126),Z4043⟩,⟨Z1095,Z2386,Z3500,Z4146⟩⟩,⟨⟨(R u71 Z327 71),Z1723,Z2653,Z3860⟩,⟨Z545,Z2051,(R u57 Z2921 57),(R Z3967 u78 78)⟩,⟨(R u65 Z845 65),Z2234,(R u64 Z3272 64),(R Z4079 u100 100)⟩,⟨(R u57 Z1242 57),Z2432,Z3594,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1379,(R u57 Z2503 57),Z3712⟩,⟨(R u65 Z424 65),Z1828,Z2760,(R Z3904 u90 90)⟩,⟨(R Z596 u92 92),Z2126,Z2999,(R Z4009 u86 86)⟩,⟨(R Z938 u20 20),(R u37 Z2290 37),Z3351,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1470 u30 30),Z2574,Z3763⟩,⟨Z457,(R u101 Z1899 101),Z2824,Z3928⟩,⟨(R Z678 u30 30),(R Z2167 u122 122),(R u64 (R u60 Z3070 60) 64),(R Z4028 u90 90)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2347,Z3433,Z4130⟩⟩,⟨⟨(R u84 Z181 84),(R Z1605 u93 93),Z2619,Z3823⟩,⟨Z515,(R u37 (R u7 Z1971 7) 37),Z2859,Z3951⟩,⟨Z791,Z2221,Z3211,Z4049⟩,⟨Z1129,Z2406,Z3519,Z4152⟩⟩,⟨⟨Z334,Z1729,(R u60 Z2661 60),Z3864⟩,⟨Z570,(R Z2059 u100 100),(R u57 Z2925 57),(R Z3971 u78 78)⟩,⟨Z859,Z2238,Z3319,Z4085⟩,⟨(R u57 Z1253 57),Z2462,Z3620,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1388 u92 92),(R u121 Z2523 121),Z3718⟩,⟨Z440,Z1842,(R u126 Z2781 126),Z3914⟩,⟨Z602,(R Z2143 u58 58),(R u60 (R u57 Z3003 57) 60),(R Z4013 u86 86)⟩,⟨(R u84 Z948 84),(R u101 Z2304 101),Z3382,(R Z4113 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1564,Z2583,Z3778⟩,⟨Z470,(R u37 Z1910 37),Z2834,Z3937⟩,⟨(R u71 Z736 71),Z2183,(R u57 Z3118 57),(R Z4034 u93 93)⟩,⟨Z1025,Z2366,Z3445,Z4134⟩⟩,⟨⟨Z264,(R u37 (R u1 Z1672 1) 37),Z2644,Z3833⟩,⟨Z525,(R u101 (R u71 Z1997 71) 101),Z2897,Z3955⟩,⟨(R u96 Z803 96),Z2225,Z3257,(R Z4055 u93 93)⟩,⟨(R u7 Z1149 7),Z2412,Z3568,Z4158⟩⟩,⟨⟨(R u7 Z343 7),Z1737,(R u84 Z2680 84),Z3880⟩,⟨Z574,(R u57 Z2070 57),(R (R u57 Z2929 57) u58 58),(R Z3975 u78 78)⟩,⟨Z881,(R u60 Z2242 60),Z3325,Z4090⟩,⟨(R (R Z1282 u90 90) u93 93),Z2472,Z3653,(R (R Z1282 u90 90) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1314 u30 30) u58 58),(R Z2486 u128 128),Z3666⟩,⟨(R Z386 u88 88),(R Z1760 u100 100),Z2722,Z3895⟩,⟨Z583,(R u121 Z2096 121),(R u121 Z2939 121),(R (R Z4001 u86 86) u93 93)⟩,⟨(R u84 Z894 84),Z2262,Z3334,Z4096⟩⟩,⟨⟨(R u65 Z65 65),Z1397,Z2544,Z3752⟩,⟨Z447,(R u101 Z1889 101),(R u126 Z2796 126),Z3920⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z2150,(R u57 Z3015 57),(R Z4021 u90 90)⟩,⟨Z969,(R u101 Z2320 101),Z3390,Z4118⟩⟩,⟨⟨Z154,(R u96 Z1584 96),(R Z2593 u122 122),Z3786⟩,⟨Z496,(R u101 Z1936 101),Z2843,Z3943⟩,⟨(R u71 Z749 71),Z2201,(R u126 (R u121 Z3137 121) 126),Z4040⟩,⟨Z1062,Z2382,Z3477,Z4141⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u65 Z1703 65) 101),(R u60 Z2649 60),Z3854⟩,⟨Z540,Z2023,(R (R Z2910 u88 88) u128 128),(R Z3963 u78 78)⟩,⟨(R u1 Z823 1),(R u60 Z2231 60),(R Z3262 u128 128),(R Z4060 u93 93)⟩,⟨(R Z1177 u88 88),Z2424,Z3586,(R Z1177 u88 88)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1364,(R u57 Z2493 57),Z3707⟩,⟨(R u65 Z415 65),(R Z1813 u100 100),Z2748,(R Z3901 u86 86)⟩,⟨(R Z593 u92 92),(R u121 Z2109 121),(R u121 Z2943 121),(R Z4006 u86 86)⟩,⟨Z928,(R (R Z2275 u100 100) u124 124),Z3338,(R Z4104 u100 100)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1415 u20 20) u32 32),(R Z2567 u58 58),Z3756⟩,⟨Z453,(R u101 Z1895 101),Z2813,Z3925⟩,⟨(R Z675 u30 30),Z2161,(R u121 Z3039 121),(R Z4025 u90 90)⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),Z2336,Z3424,Z4123⟩⟩,⟨⟨(R Z164 u20 20),(R u96 Z1589 96),Z2615,Z3805⟩,⟨Z503,(R u101 Z1940 101),Z2856,(R Z3948 u100 100)⟩,⟨Z771,Z2218,(R u126 (R u94 Z3193 94) 126),Z4044⟩,⟨(R Z1100 u30 30),Z2388,Z3501,Z4147⟩⟩,⟨⟨(R u71 Z328 71),Z1724,(R u60 Z2655 60),Z3861⟩,⟨Z546,Z2052,(R u57 Z2922 57),(R (R Z3968 u78 78) u100 100)⟩,⟨(R u65 Z849 65),(R u60 Z2235 60),(R u64 (R u60 Z3281 60) 64),(R Z4080 u100 100)⟩,⟨(R u57 Z1245 57),Z2434,Z3596,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1384,Z2511,Z3713⟩,⟨(R u65 Z427 65),Z1831,Z2766,Z3905⟩,⟨(R Z597 u92 92),(R Z2138 u58 58),(R u60 (R u57 Z3000 57) 60),(R Z4010 u86 86)⟩,⟨(R Z940 u20 20),(R u37 Z2291 37),Z3352,(R Z4108 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1471 u30 30),Z2577,Z3769⟩,⟨Z458,(R u101 Z1901 101),Z2829,Z3930⟩,⟨(R u7 Z716 7),(R Z2168 u122 122),(R u64 (R u60 Z3071 60) 64),(R Z4029 u90 90)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z2356,Z3437,Z4131⟩⟩,⟨⟨(R u84 Z184 84),(R u96 (R u94 Z1635 94) 96),Z2641,Z3824⟩,⟨Z519,(R u37 (R u7 Z1973 7) 37),(R u64 Z2867 64),Z3952⟩,⟨(R u96 Z794 96),Z2222,(R u64 Z3219 64),(R Z4052 u93 93)⟩,⟨(R u7 Z1141 7),Z2408,Z3534,Z4153⟩⟩,⟨⟨(R u7 Z335 7),Z1730,(R u60 Z2664 60),Z3866⟩,⟨Z571,(R Z2060 u100 100),(R u57 Z2926 57),(R Z3972 u78 78)⟩,⟨Z864,(R u60 Z2239 60),Z3321,Z4086⟩,⟨(R u57 Z1254 57),Z2463,Z3641,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1389 u92 92),(R u121 Z2525 121),Z3719⟩,⟨Z441,Z1843,(R u126 Z2784 126),(R Z3915 u100 100)⟩,⟨Z605,Z2144,(R u57 Z3011 57),(R Z4016 u86 86)⟩,⟨(R u84 Z950 84),(R u101 Z2307 101),Z3384,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1565,(R Z2588 u122 122),Z3780⟩,⟨Z481,Z1931,Z2836,Z3938⟩,⟨(R u71 Z740 71),Z2191,(R u57 Z3123 57),Z4036⟩,⟨Z1027,(R u126 Z2367 126),Z3454,Z4135⟩⟩,⟨⟨Z267,(R u37 (R u1 Z1677 1) 37),Z2645,Z3835⟩,⟨Z526,(R u101 (R u71 Z1999 71) 101),(R Z2906 u128 128),Z3956⟩,⟨(R u96 Z804 96),(R u60 Z2226 60),(R Z3258 u128 128),(R Z4056 u93 93)⟩,⟨(R u71 Z1169 71),Z2414,Z3569,Z4161⟩⟩,⟨⟨(R u7 Z344 7),Z1755,(R u84 Z2686 84),Z3881⟩,⟨Z576,(R u57 Z2074 57),(R u121 Z2935 121),(R Z3976 u78 78)⟩,⟨Z882,(R u60 Z2243 60),Z3326,Z4091⟩,⟨(R (R Z1310 u30 30) u58 58),Z2479,Z3656,(R (R Z1310 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1341,(R Z2487 u128 128),Z3670⟩,⟨(R u1 Z389 1),(R Z1761 u100 100),(R u101 Z2729 101),Z3896⟩,⟨Z585,(R u121 Z2100 121),(R u121 Z2940 121),(R Z4003 u86 86)⟩,⟨(R u84 Z906 84),(R (R Z2270 u100 100) u124 124),Z3335,Z4101⟩⟩,⟨⟨(R u65 Z66 65),(R u60 Z1398 60),(R Z2562 u58 58),Z3753⟩,⟨Z450,(R u101 Z1890 101),(R Z2802 u86 86),Z3921⟩,⟨Z653,Z2152,(R u121 Z3036 121),(R (R Z4022 u90 90) u100 100)⟩,⟨(R u84 Z999 84),(R u101 Z2322 101),Z3401,Z4119⟩⟩,⟨⟨Z156,(R u96 Z1585 96),Z2594,Z3787⟩,⟨Z497,(R u101 Z1937 101),Z2847,(R Z3944 u93 93)⟩,⟨(R u71 Z751 71),Z2203,(R u121 Z3142 121),Z4041⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2383,Z3486,Z4142⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1704 65) 101),Z2650,Z3858⟩,⟨Z541,Z2024,(R (R Z2911 u88 88) u128 128),(R (R Z3964 u78 78) u93 93)⟩,⟨Z833,Z2232,(R u64 (R u60 Z3269 60) 64),(R Z4061 u93 93)⟩,⟨Z1235,Z2427,Z3589,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1365,(R u57 Z2497 57),Z3708⟩,⟨(R u65 Z421 65),(R Z1814 u100 100),Z2753,(R Z3902 u86 86)⟩,⟨Z594,Z2112,(R u121 Z2944 121),(R Z4007 u86 86)⟩,⟨Z932,Z2276,Z3339,(R Z4105 u100 100)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1468 u30 30),Z2568,Z3757⟩,⟨Z455,(R u101 Z1896 101),Z2817,Z3926⟩,⟨(R Z676 u30 30),(R Z2164 u122 122),(R u121 Z3040 121),(R Z4026 u90 90)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u92 92),Z2342,Z3428,Z4124⟩⟩,⟨⟨Z178,Z1597,Z2616,Z3820⟩,⟨Z509,(R u101 Z1941 101),Z2857,Z3949⟩,⟨(R Z783 u32 32),Z2219,(R u126 (R u94 Z3204 94) 126),Z4045⟩,⟨(R Z1101 u30 30),Z2392,Z3505,Z4148⟩⟩,⟨⟨(R u71 Z330 71),Z1726,(R u60 Z2658 60),Z3862⟩,⟨Z548,Z2057,(R u57 Z2923 57),(R Z3969 u78 78)⟩,⟨(R u65 Z851 65),Z2236,(R u64 (R (R Z3288 u32 32) u62 62) 64),Z4081⟩,⟨(R u57 Z1248 57),Z2435,Z3609,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨Z35,Z1385,(R u121 Z2516 121),Z3715⟩,⟨(R u65 Z430 65),Z1834,Z2772,Z3906⟩,⟨(R Z598 u92 92),(R Z2140 u58 58),(R u60 (R u57 Z3001 57) 60),(R Z4011 u86 86)⟩,⟨(R u84 Z945 84),(R u37 Z2294 37),Z3353,(R Z4109 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1472 u30 30),Z2579,Z3775⟩,⟨Z459,(R u101 (R Z1904 u69 69) 101),Z2830,Z3931⟩,⟨(R u7 Z719 7),(R Z2169 u122 122),(R u60 (R Z3076 u58 58) 60),(R Z4030 u90 90)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u92 92),(R u126 Z2358 126),Z3439,Z4132⟩⟩,⟨⟨(R Z189 u100 100),(R (R u96 (R (R Z1657 u88 88) u92 92) 96) u128 128),Z2642,Z3825⟩,⟨Z522,(R u37 (R u7 Z1974 7) 37),Z2886,Z3953⟩,⟨(R u96 Z801 96),Z2223,Z3237,(R (R Z4053 u93 93) u100 100)⟩,⟨(R u7 Z1146 7),Z2409,Z3563,Z4154⟩⟩,⟨⟨(R u7 Z340 7),Z1731,Z2674,Z3868⟩,⟨Z572,Z2064,(R u57 Z2927 57),(R Z3973 u78 78)⟩,⟨Z869,(R u60 Z2240 60),Z3322,Z4088⟩,⟨(R u121 Z1276 121),Z2466,Z3651,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z61,(R Z1390 u92 92),(R u121 Z2529 121),Z3722⟩,⟨Z443,Z1844,(R u126 Z2790 126),(R Z3916 u100 100)⟩,⟨Z609,Z2145,(R u57 Z3012 57),(R Z4017 u90 90)⟩,⟨(R u84 Z952 84),(R u101 Z2310 101),Z3385,Z4115⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,(R Z2589 u122 122),Z3782⟩,⟨(R (R Z487 u78 78) u90 90),(R u101 Z1932 101),Z2837,(R Z3939 u78 78)⟩,⟨(R u71 Z742 71),Z2193,(R u57 Z3124 57),Z4037⟩,⟨Z1028,(R u126 Z2369 126),Z3456,Z4136⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u37 (R u1 Z1678 1) 37),Z2646,Z3837⟩,⟨Z529,(R u101 (R u71 Z2000 71) 101),(R (R Z2907 u88 88) u128 128),Z3959⟩,⟨(R Z806 u78 78),Z2227,(R Z3259 u128 128),(R Z4057 u93 93)⟩,⟨(R u71 Z1172 71),Z2415,Z3570,Z4164⟩⟩,⟨⟨(R u71 Z365 71),Z1756,(R (R Z2694 u100 100) u124 124),Z3883⟩,⟨Z577,(R u57 Z2076 57),(R u121 Z2936 121),(R Z3979 u78 78)⟩,⟨Z883,Z2250,Z3327,Z4092⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z2482 u128 128),Z3658,(R (R Z1311 u30 30) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425679 ok2425679)
