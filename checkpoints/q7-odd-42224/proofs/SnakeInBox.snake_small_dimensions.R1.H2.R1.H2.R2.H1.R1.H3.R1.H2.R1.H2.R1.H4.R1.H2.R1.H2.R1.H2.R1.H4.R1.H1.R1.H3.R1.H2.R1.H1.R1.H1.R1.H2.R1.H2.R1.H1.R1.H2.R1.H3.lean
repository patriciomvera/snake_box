import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550948364346) (lf 57349) (lf 57349)) (lf 22542538801160) (lf 14832771277) (lf 8389615723)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 712729) (lf 3277079)) (node (lf 1286173) (lf 549473243359494170) (lf 140202699612375) (lf 10200743943)) (node (lf 106113677893777) (lf 4362469408) (lf 68727060930661) (lf 116558702215196))) (node (node (node (lf 1237127) (lf 14227767363) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 1958095) (lf 139104060407996)) (node (lf 5704425477) (lf 132504104607919) (lf 14967070875) (lf 3244331)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 1925351) (lf 13422362631)) (node (lf 11476983971) (lf 55531042021381) (lf 130307900350637) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 95119232770189) (lf 5839167571) (lf 17114603713)) (node (lf 118208171548823) (lf 3959873587) (lf 139103322218715) (lf 3162443)) (node (lf 10805829783) (lf 69823216705591) (lf 6912786470) (lf 16107233392)) (node (lf 95119098552483) (lf 1035945575865442438) (lf 69826572574827) (lf 117659287601196))) (node (node (node (lf 1695919) (lf 17046683727) (lf 1695919) (lf 1695919)) (lf 4228243495) (lf 120960574849172) (lf 3285391)) (node (lf 720660063086346376) (lf 855785096552431766) (lf 8265136760400524181660) (lf 3277151)) (node (lf 35736342732817) (lf 105015911309487) (lf 1925227) (lf 117657945423896)) (node (lf 88859811084653856798556166) (lf 876635) (lf 62129789829200) (lf 125356540198966)))) (node (node (node (node (lf 1327238) (lf 12885549120) (lf 1327238) (lf 1327238)) (lf 101716168335497) (lf 13758931085) (lf 8523833435)) (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 696345) (lf 3178785)) (node (lf 18143888187405) (lf 855787295844155546) (lf 1843297) (lf 11274616839)) (node (lf 123705863905425) (lf 12953559217) (lf 68727060930605) (lf 126454307012636))) (node (node (node (lf 22541129293829) (lf 15435874371) (lf 22541129293829) (lf 22541129293829)) (lf 129205167038635) (lf 62128917192777) (lf 69826438225983)) (node (lf 14228324501) (lf 106114751766673) (lf 53332555816989) (lf 3244337)) (node (lf 2214846491) (lf 1135012671898615964) (lf 1876069) (lf 1695879)) (node (lf 2751766563) (lf 125908377215173) (lf 139104396091597) (lf 126455112319016))) (node (node (node (lf 253969) (lf 14362001487) (lf 253969) (lf 253969)) (lf 8707655931444491223180) (lf 1744981) (lf 16175079617)) (node (lf 1253401) (lf 409636) (lf 139103053766813) (lf 3293515)) (node (lf 12819095707) (lf 69823216672799) (lf 132506789404901) (lf 17046757502)) (node (lf 94569275629730) (lf 360328107062231048) (lf 69826438291503) (lf 131952938975276))) (node (node (node (lf 2214731785) (lf 125358553464916) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 52232641470487) (lf 3211529)) (node (lf 828750302635262088) (lf 855785096552431766) (lf 9298167940976408625308) (lf 3195245)) (node (lf 53330676293657) (lf 140200551866527) (lf 7449960491) (lf 131951596797976)) (node (lf 127004935774371) (lf 1925325) (lf 16175194349) (lf 139650191573046)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 1695823) (lf 114248139091603012690067514)) (node (node (lf 1677893651) (lf 131956831289446) (lf 1677893651) (lf 1677893651)) (lf 62126769446929) (lf 1794139) (lf 3178789)) (node (lf 86322065875085) (lf 103366643761306) (lf 53332555735073) (lf 12214255623)) (node (lf 1335331) (lf 565315) (lf 68726792233005) (lf 94569274638376))) (node (node (node (lf 40134926016521) (lf 13422420040) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064422562) (lf 123709085556881) (lf 69826371108926)) (node (lf 30238650343447) (lf 132504104607913) (lf 68725987057741) (lf 3309887)) (node (lf 2080595991) (lf 35738356244511) (lf 59380406452260) (lf 14362402902)) (node (lf 55528357437477) (lf 125358554316997) (lf 139104127590573) (lf 100067101294636))) (node (node (node (lf 1187975) (lf 15301640271) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 6241820693) (lf 139654084690112)) (node (lf 144128933447761928) (lf 294932) (lf 139103322218701) (lf 3260753)) (node (lf 14966841503) (lf 106115691405487) (lf 128108608430249) (lf 100065759117336)) (node (lf 30239321546787) (lf 1044949476249747652) (lf 140203907735727) (lf 105565330604086))) (node (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 122060220711062) (lf 3244303)) (node (lf 10404368998033204142098) (lf 101717107875993) (lf 69825498701855) (lf 3244399)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 16040943787) (lf 94568469331996)) (node (lf 127005875298467) (lf 128657491869900) (lf 16175177905) (lf 12482895930)))) (node (node (node (node (lf 188423) (lf 138551351017536) (lf 188423) (lf 188423)) (lf 1400875) (lf 909391) (lf 8389607532)) (node (node (lf 1677893637) (lf 139654083887216) (lf 1677893637) (lf 1677893637)) (lf 106114751783085) (lf 6376087635) (lf 3227943)) (node (lf 121506840682637) (lf 139101174472891) (lf 1013431976714698912) (lf 12885426183)) (node (lf 2886000675) (lf 55530505183301) (lf 132507057873125) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 216197523944275980) (lf 132506252353681) (lf 17114833121)) (node (lf 47832447049751) (lf 450611) (lf 68725718556701) (lf 3342661)) (node (lf 6375596055) (lf 69823350956087) (lf 1062977070777794724) (lf 15301927012)) (node (lf 3020201989) (lf 98531217821735768159698950) (lf 8855504637150434525356) (lf 109962706092076))) (node (node (node (lf 1302663) (lf 16107044943) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 14765695172) (lf 3195139)) (node (lf 101715631349911) (lf 30239925518358) (lf 121510330736797) (lf 3178845)) (node (lf 35736342749209) (lf 106115691372703) (lf 132506789159081) (lf 109961363914776)) (node (lf 30239724199971) (lf 630851) (lf 9372022478413690945710) (lf 13893025846))) (node (node (node (lf 14026940553) (lf 131955757547606) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 122060220711062) (lf 3178773)) (node (lf 120409073885339) (lf 105565532782744) (lf 123710025195735) (lf 3252619)) (node (lf 123708011454623) (lf 35738356162593) (lf 68727060930667) (lf 10469531676)) (node (lf 1384489) (lf 7315529805) (lf 1007667) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 26391030841352) (lf 15906513101) (lf 8389615707)) (node (node (lf 1543675923) (lf 131956428636256) (lf 1543675923) (lf 1543675923)) (lf 35737416605737) (lf 794709) (lf 3195163)) (node (lf 18143888236565) (lf 549471593488007194) (lf 140202699579551) (lf 10201653272)) (node (lf 123705863938193) (lf 12953575609) (lf 62129722662989) (lf 117658213859356))) (node (node (node (lf 1368199) (lf 14362001475) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 1712209) (lf 2089087)) (node (lf 83418980732527781374738436) (lf 106114751766697) (lf 122060556427418) (lf 3309867)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1892515) (lf 13422878792)) (node (lf 1368227) (lf 97926090784102505085681668) (lf 139104127639725) (lf 117659019165736))) (node (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 6107619411) (lf 16980517089)) (node (lf 118209782161559) (lf 3691405347) (lf 123709890977949) (lf 3195211)) (node (lf 12819112095) (lf 69823216705583) (lf 60480052314150) (lf 16912449543)) (node (lf 125905424130211) (lf 1646665) (lf 69826572574823) (lf 123156845821996))) (node (node (node (lf 927837191354318982) (lf 17047347326) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468967) (lf 120960574849172) (lf 3293443)) (node (lf 828750302635278484) (lf 104465954168998) (lf 9298167940976811344028) (lf 3318163)) (node (lf 53328528777233) (lf 105015911309471) (lf 7449976939) (lf 123155503644696)) (node (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 62129789829168) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 13893107776) (lf 1409359877) (lf 1409359877)) (lf 128104447385737) (lf 15906611405) (lf 8523833403)) (node (node (lf 1812127763) (lf 131956697071716) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 794697) (lf 3211553)) (node (lf 51129505521685) (lf 104466222637226) (lf 53332690051105) (lf 11275395112)) (node (lf 123708011454617) (lf 12953526449) (lf 62129722466349) (lf 131951865233436))) (node (node (node (lf 22541666164741) (lf 16107044931) (lf 22541666164741) (lf 22541666164741)) (lf 129205167055019) (lf 62128917192721) (lf 69827176546398)) (node (lf 14228357269) (lf 132504104607917) (lf 68725718605909) (lf 3260721)) (node (lf 2214846487) (lf 1564735) (lf 59930162274341) (lf 14227767303)) (node (lf 3020202019) (lf 125908377247941) (lf 139104396091565) (lf 131952670539816))) (node (node (node (lf 385041) (lf 14362992726) (lf 385041) (lf 385041)) (lf 8707709976289488486540) (lf 6241820755) (lf 139654890127584)) (node (lf 2214797335) (lf 409620) (lf 123709890928845) (lf 3342667)) (node (lf 14966579355) (lf 96111964126363120197550110) (lf 128108608659657) (lf 85772107743256)) (node (lf 125355601207458) (lf 114912455614661) (lf 110620845065368920025317422) (lf 138550008840236))) (node (node (node (lf 3288473609) (lf 126458065109076) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 47834326425623) (lf 3227913)) (node (lf 1269787) (lf 104465886920854) (lf 1826911) (lf 3244397)) (node (lf 53330676293649) (lf 140200551833775) (lf 549499634927362090) (lf 138548666662936)) (node (lf 100617059377319) (lf 1794255) (lf 16175194345) (lf 105565599039546)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 663631) (lf 2072701)) (node (node (lf 1946329107) (lf 138553901154406) (lf 1946329107) (lf 1946329107)) (lf 91880723694654925561987088) (lf 6376104027) (lf 3227941)) (node (lf 121506572230805) (lf 104466155389082) (lf 436900847076114464) (lf 12214919222)) (node (lf 2617548835) (lf 581699) (lf 110016382146554406048989228) (lf 100066832859176))) (node (node (node (lf 79791760533807327459983364) (lf 13893173320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1417261) (lf 132506252353737) (lf 17114587327)) (node (lf 47832447000599) (lf 132503030800529) (lf 53332555702301) (lf 3350935)) (node (lf 4228112411) (lf 69823350956091) (lf 6778552356) (lf 15033171975)) (node (lf 2751766533) (lf 1630279) (lf 130307497500845) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 15302516836) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 5704818709) (lf 138554573062336)) (node (lf 88520954929301) (lf 1499191) (lf 123709890863261) (lf 3162451)) (node (lf 8191210140627843104918) (lf 106115691405471) (lf 132506789388489) (lf 102264782405656)) (node (lf 30239724216359) (lf 1044945627757707400) (lf 140203773452463) (lf 12214362166))) (node (node (node (lf 9731940489) (lf 123159664394326) (lf 9731940489) (lf 9731940489)) (lf 12819226791) (lf 14899929238) (lf 3260687)) (node (lf 10404369013426501148690) (lf 106115288604825) (lf 69825364451415) (lf 3285391)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 1925291) (lf 100066027552796)) (node (lf 127005875364007) (lf 1679437) (lf 16175145137) (lf 13893058618)))) (node (node (node (node (lf 319495) (lf 139650862661696) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 1712335) (lf 8389607516)) (node (node (lf 5704458261) (lf 139654889193596) (lf 5704458261) (lf 5704458261)) (lf 132503030849709) (lf 6376087579) (lf 3309863)) (node (lf 121506572181645) (lf 103916399599773) (lf 1892581) (lf 12886007872)) (node (lf 11208532131) (lf 55531042054213) (lf 139104396091627) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 486415151055323172) (lf 8855446076609906966728) (lf 17114833089)) (node (lf 84023517438318590189256710) (lf 483379) (lf 68725718491165) (lf 3211591)) (node (lf 6375858207) (lf 69823350956079) (lf 1892455) (lf 15435874311)) (node (lf 6778363941) (lf 127008023060679) (lf 9298226494919463764140) (lf 11543371820))) (node (node (node (lf 1433735) (lf 16107823216) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 120960574849172) (lf 3227907)) (node (lf 101715094462601) (lf 34088551759894) (lf 139103053717661) (lf 3277149)) (node (lf 53328528793625) (lf 140200686117047) (lf 1080992019110461640) (lf 10201194520)) (node (lf 56628540137507) (lf 745549) (lf 1974385) (lf 116560447045686))) (node (node (node (lf 11879587985) (lf 138552827412566) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 712789) (lf 3227925)) (node (lf 120409073901723) (lf 1531963) (lf 123710025195679) (lf 3187075)) (node (lf 88521223381137) (lf 4362584112) (lf 62129722712109) (lf 109961632350236)) (node (lf 26940786663461) (lf 6241755205) (lf 679987) (lf 125356808634426))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885450816) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26391030824968) (lf 14832738501) (lf 8389615675)) (node (node (lf 1812111379) (lf 138553498501216) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 6510256153) (lf 3244315)) (node (lf 51129505521691) (lf 4501284809600976371738) (lf 8265145767599913156766) (lf 10469212167)) (node (lf 123708011454621) (lf 12953575601) (lf 62129722662957) (lf 123155772080156))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 62127843418185) (lf 69827243663455)) (node (lf 117108525703317) (lf 97318390276241) (lf 1810525) (lf 3326251)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1925283) (lf 1695751)) (node (lf 1400995) (lf 117111747322053) (lf 139104396091621) (lf 123156577386536))) (node (node (node (lf 112160656195725) (lf 14227767375) (lf 112160656195725) (lf 112160656195725)) (lf 6936768500368374268044) (lf 5839151123) (lf 16980517057)) (node (lf 118209782210711) (lf 3691405331) (lf 139103053766869) (lf 3244363)) (node (lf 14966595743) (lf 69823216705567) (lf 15503777959) (lf 16912539772)) (node (lf 125905692565667) (lf 4899528773) (lf 62129856897071) (lf 125355869110316))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 7449600047) (lf 1761367) (lf 3326211)) (node (lf 828746454143238280) (lf 104465954168982) (lf 9298167940976811278492) (lf 3342687)) (node (lf 53330676293661) (lf 140200551866551) (lf 7315742763) (lf 125354526933016)) (node (lf 96218610196643) (lf 1695949) (lf 62129789599792) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 6789194545579406164104) (lf 14832738445) (lf 8255266875)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 794649) (lf 3277089)) (node (lf 144131132739452940) (lf 104466222637210) (lf 6510338081) (lf 11543085063)) (node (lf 123708011454609) (lf 12953460897) (lf 68726792429645) (lf 138548935098396))) (node (node (node (lf 40134925950981) (lf 16912449603) (lf 40134925950981) (lf 40134925950981)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 69827176546366)) (node (lf 1237015) (lf 132503030833297) (lf 68725718605853) (lf 3326257)) (node (lf 4228128799) (lf 35738356244535) (lf 7248584772) (lf 14228185172)) (node (lf 6778298403) (lf 116561924391109) (lf 132507057627309) (lf 138549740404776))) (node (node (node (lf 385055) (lf 15033172047) (lf 385055) (lf 385055)) (lf 8707709974640019669132) (lf 46734814781461) (lf 139654890127552)) (node (lf 18143619751945) (lf 3355738132) (lf 139103322218709) (lf 3178833)) (node (lf 12819095703) (lf 96114251522628260181950494) (lf 132506789404873) (lf 92369177608216)) (node (lf 125355869642914) (lf 110514274869385) (lf 110621361578709332567638062) (lf 139649520484396))) (node (node (node (lf 3288604689) (lf 131955623329876) (lf 3288604689) (lf 3288604689)) (lf 11745452199) (lf 52232641372183) (lf 3162383)) (node (lf 32437539397651) (lf 106115288719529) (lf 69825498701915) (lf 3309933)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 1941739) (lf 139648178307096)) (node (lf 127005338443943) (lf 1925327) (lf 16175194321) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 647239) (lf 68727732019293)) (node (node (lf 5704425491) (lf 139653412798566) (lf 5704425491) (lf 5704425491)) (lf 91882494582086001678942224) (lf 6241869907) (lf 3309861)) (node (lf 121506572230797) (lf 106115557187757) (lf 15101321437) (lf 12482723847)) (node (lf 2885984291) (lf 680003) (lf 110016824881924623630434348) (lf 102265856147496))) (node (node (node (lf 79791760605864921497911300) (lf 116561655005256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 59926672416811) (lf 123709085524113) (lf 140203706269886)) (node (lf 30238650327059) (lf 132504104607889) (lf 68725987057693) (lf 3178821)) (node (lf 6375596059) (lf 35738356211759) (lf 59380406452260) (lf 15033491552)) (node (lf 6778331173) (lf 56630687899719) (lf 139104127393965) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 15435874383) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 51132995510293) (lf 3162371)) (node (lf 84122774184073) (lf 34088551858214) (lf 139103322218653) (lf 3227987)) (node (lf 1318945) (lf 140200686117051) (lf 132506789388457) (lf 105563317338136)) (node (lf 56628003282983) (lf 1044949476249747592) (lf 9372026984762366017742) (lf 109963377180726))) (node (node (node (lf 10805715085) (lf 125358687682646) (lf 10805715085) (lf 10805715085)) (lf 16040452263) (lf 14430027926) (lf 3293455)) (node (lf 102815008792731) (lf 105565532897448) (lf 69825364418591) (lf 3309935)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 1941613) (lf 102265050841116)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 16174948529) (lf 116560715481146)))) (node (node (node (node (lf 581639) (lf 13422362691) (lf 581639) (lf 581639)) (lf 10994736874783114616866) (lf 1695943) (lf 8389492828)) (node (lf 1946329093) (lf 106114751783081) (lf 14967087323) (lf 3326247)) (node (lf 121508719730837) (lf 139100906021037) (lf 1925349) (lf 548871)) (node (lf 11476967587) (lf 55530236715013) (lf 132507057873069) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 97318390292621) (lf 8265082710607389065360) (lf 17114734817)) (node (lf 84023517546408279781031942) (lf 417827) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 3468267126628559306774) (lf 69823350956063) (lf 7382818886) (lf 15436144742)) (node (lf 6778298373) (lf 963883583378350214) (lf 1957999) (lf 13892943916))) (node (node (node (lf 1433759) (lf 16912449615) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 14765695124) (lf 3252619)) (node (lf 101715094446217) (lf 105015777091735) (lf 139103053652125) (lf 3211615)) (node (lf 53330676293663) (lf 140200686117039) (lf 1080992019110461608) (lf 13892780056)) (node (lf 56628540203047) (lf 745539) (lf 62129856946225) (lf 117659958689846))) (node (node (node (lf 14027071633) (lf 139652339056726) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 794711) (lf 3326229)) (node (lf 119857371906203) (lf 279255615845777434) (lf 140202833862871) (lf 3195259)) (node (lf 106113677893785) (lf 4362584096) (lf 68726792478821) (lf 10469629980)) (node (lf 216195324652584968) (lf 7315497029) (lf 8187953202) (lf 126456320278586))))) (node (node (node (node (node (lf 1335431) (lf 109964048269376) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 15906480325) (lf 8523833451)) (node (node (lf 3422724115) (lf 139653010145376) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 696393) (lf 3326235)) (node (lf 51129237069845) (lf 105015911211163) (lf 9371954918371161129118) (lf 10470088732)) (node (lf 106113677861009) (lf 12953575585) (lf 68727060930637) (lf 125354795368476))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 62128917192781) (lf 69827243663423)) (node (lf 10470228117) (lf 132503030833321) (lf 68725987057755) (lf 3178801)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 128658297356450) (lf 1105999)) (node (lf 1351717) (lf 125907840344261) (lf 132507057823917) (lf 125355600674856))) (node (node (node (lf 139271) (lf 14228774996) (lf 139271) (lf 139271)) (lf 8707709976289488486564) (lf 102157552558725185994768402) (lf 16980385985)) (node (lf 819742003801809030) (lf 3422855189) (lf 121510733455517) (lf 3260747)) (node (lf 10671579287) (lf 69823216672815) (lf 1071984270166769830) (lf 17046683655)) (node (lf 125905692598437) (lf 40136939708425) (lf 69826572574767) (lf 126455380754476))) (node (node (node (lf 3288473613) (lf 123159530176596) (lf 3288473613) (lf 3288473613)) (lf 11879702699) (lf 6376054807) (lf 3350935)) (node (lf 828750302635278472) (lf 101167352037526) (lf 9298154428528259072156) (lf 3178861)) (node (lf 35736342700049) (lf 140200551866543) (lf 8255299691) (lf 126454038577176)) (node (lf 100616656707747) (lf 1794253) (lf 62129655382064) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 15906480269) (lf 8255135803)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 62125695639569) (lf 598041) (lf 3326241)) (node (lf 414348759850450956) (lf 855787295844155546) (lf 6510321697) (lf 11543830572)) (node (lf 8264866511433774596240) (lf 7121298999747529801888) (lf 68726792429613) (lf 139648446742556))) (node (node (node (lf 22541666230281) (lf 17046683715) (lf 22541666230281) (lf 22541666230281)) (lf 1053937981860438178) (lf 132505178579145) (lf 69827176415294)) (node (lf 30238247673875) (lf 106114751733905) (lf 68725987057749) (lf 3277119)) (node (lf 6375612447) (lf 35738356244527) (lf 7248584740) (lf 14362001415)) (node (lf 3020234789) (lf 125358017413317) (lf 139104127590605) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 15034081376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 6241820741) (lf 139654889996480)) (node (lf 2214797333) (lf 3355738132) (lf 123709890928797) (lf 3244369)) (node (lf 14966579351) (lf 106115691405495) (lf 132506789404841) (lf 94568200896536)) (node (lf 1368103) (lf 114912455598217) (lf 140203907735783) (lf 102266795671606))) (node (node (node (lf 5436088337) (lf 138552693194836) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 14899929286) (lf 3211535)) (node (lf 50031738724379) (lf 106115288719513) (lf 69825498701911) (lf 3211631)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 15906726059) (lf 92369446043676)) (node (lf 127005875314855) (lf 1925339) (lf 16175177961) (lf 109963645616186)))) (node (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (lf 8560118009301034107016) (lf 778319) (lf 68727664902236)) (node (node (lf 1946361877) (lf 138554572243056) (lf 1946361877) (lf 1946361877)) (lf 97318524526761) (lf 6241869851) (lf 3211559)) (node (lf 121508719730843) (lf 106115557187741) (lf 15101321425) (lf 12483354682)) (node (lf 3422855203) (lf 1613893) (lf 110016824868412175078228012) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 59926403964965) (lf 132505178546321) (lf 17114833137)) (node (lf 47832446984211) (lf 8855301943827497287824) (lf 68725718556749) (lf 3227973)) (node (lf 4228112407) (lf 35738356211743) (lf 15906676933) (lf 15301640199)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 9298240007368016167116) (lf 11543273516))) (node (node (node (lf 1695889) (lf 15436734566) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 414377900465750036) (lf 3187075)) (node (lf 101715094462613) (lf 34088551858198) (lf 139103053717709) (lf 3342675)) (node (lf 35736342749213) (lf 106115691372719) (lf 128108474212521) (lf 10201096216)) (node (lf 56628540153895) (lf 1044949476249731208) (lf 8855513644349823500462) (lf 12214460470))) (node (node (node (lf 10805715081) (lf 126458199326806) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 122060220711062) (lf 3326223)) (node (lf 120407194837147) (lf 101717040758936) (lf 105784551419033653416149022) (lf 3342703)) (node (lf 123705863954585) (lf 1581121) (lf 62129722712165) (lf 105563585773596)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 8892402629997261095088) (lf 117660227125306)))) (node (node (node (node (lf 1122439) (lf 1695811) (lf 1122439) (lf 1122439)) (lf 96218878664867) (lf 1827023) (lf 16980484317)) (node (lf 5704491029) (lf 132503030849705) (lf 14832853147) (lf 3195179)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 1876131) (lf 1105987)) (node (lf 1351843) (lf 55531042086981) (lf 139104127639781) (lf 13892911144))) (node (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (lf 130304007577771) (lf 8855378520966094717072) (lf 17114734785)) (node (lf 100615985504407) (lf 417811) (lf 123709890978005) (lf 3342663)) (node (lf 10805829787) (lf 34638576148511) (lf 7382818854) (lf 16107044871)) (node (lf 88255274378863047984037892) (lf 1035941177416278150) (lf 62129856929895) (lf 116559775957036))) (node (node (node (lf 1695903) (lf 16913129596) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 14295793812) (lf 3260675)) (node (lf 6789122479188201341064) (lf 105015642742935) (lf 9298167940976811344076) (lf 3244383)) (node (lf 35736342732825) (lf 140200686117023) (lf 1049465172316979368) (lf 116558433779736)) (node (lf 88858040197222780681601030) (lf 876611) (lf 62129856716849) (lf 123157516910646))) (node (node (node (lf 14027202705) (lf 125359358771296) (lf 14027202705) (lf 14027202705)) (lf 62125695688745) (lf 712777) (lf 3211543)) (node (lf 119859250970779) (lf 549473243359494186) (lf 123710025162911) (lf 3219847)) (node (lf 123705863938201) (lf 35738289045536) (lf 68726792478765) (lf 13892812828)) (node (lf 26391030841380) (lf 7315628109) (lf 8523849851) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xad615a848710850ad625289b70c3618742ff858f0e921db4447855311b60ad43d74a87842a008c4eb4a8582fa062c2714a83815603a253dca57094a29ec44c8a818bfe186a202c3bb080a137c24e846e94ff00f40734405880a10041e84a4b949618aa53ec22d062129ee2528a5494f30d641ab806294ef11ec43c4a75862e1dca539c1bb035e1e9a538c4fd08dd29be0d78a2a92870abc4a1436d86d60db40314a6d8186039a52bca57094a29b43208a55102d29b631e8a5694d700dc0404a69890e201a45bc3e9116d295e2418a5694cf0db452c4a65862e0c32531c58f0b12222a530c51b0fc1295e52b881094bf27e428d888089d311ec43944e389d20f9c2714a5d85c607ac52dc06314b302fc1724a578c7e12944418a558b121872529c8810a3621fa528c0ad08e5293e38b8062949b02b4525c4eb08e529260e082250489291e1598a458076085216fc2df0429290e2ff862e948301040bd8126947f1bec32a80048d6f1be435b4a3d86560b5251dc25505a928e612a85e28cd71be43354a37881a011251ac605146712d430d46cb8d960f8a518c48d110d28be0da8204945b0ae416c494d85ce0b94139894c944b009c5124a2b85720b22514c0b1015e230a513c1b512ad28960e78202816702cc16b4a2381ea0c22510c2a90532018a457c293115e013a50fc5810c3119be337804e943b0ed429e4a1b829603fa50cc0430499285e2da8a02942b07bc17146c58d8a0f8a509c15f06f928460618474941f16142974a0d851a0e02505c0c305c9282619582e28db7030c17882e48d8f079c17146618db60f8c33086c6940f02b44b14a05839e1502501c043049d280613681a1046127fe18e8229049927f615d88da91c705dc47149fb81860b9a4fcc1d705a927de2c488b493eb006400d82d893e7075c0ff49f183ae08024f7c09b05a127b61a7830c93d7102c2b783f093d3127c07e434d809e0d34357c6730de61aba33cc0050146195437d867893cf071400449e5875611624f1c15506f927860d382c893bf0ce41bd49dd853e018a4edc70713b3148c00449d7807a256a15ac00905620bcc01e897e85430ad4150806293ab16a41f849d3818611ca360c3bb08dd195e32b86c107c52746246874a939f030c4b149cd8dfe19624e5c30d094218d24e4c5ff0c310b3e15d82ce938f170c45449c58296128428349c38c160bfa4e0c5f90c5d26fe436864310cd26f60be817f1021268615189a093770d0416b49b9844a0c2a4dbc5f90c3526d64d48063136703d41b1830c935308844d449a38442268a4d8c4a508c126be2e185e0935b15d43104479877611e24d5c6c307c526a61b0830a934f090c091436786ce0da403149a5890620424d1c0f500c526860e0820c933f0894188499d814a25d24cdc17f01c1266607c83f0932f11d4398499586c60b92333c6670d950d4e1a883529327120c427499189de18ba4c7c8df061525be1868311028625ba4c6c29700c52386470806293170d9c185498983d60d841704987814a0382231c3a908c52616112830e93070cac172498186ba0d7c031497f842a066c10b497d869e0b924bdc31f061925e61b282e492ef0a9c0e3821692eb136c22e49738a4a0fc24b8c17f01cd25be137806292db070c109496b89061e824b4c5750bed24e649c876492cf07bc10949658a3e148c2ad4963877611d24b0c5ff0b1e18624afc6050c35240e10a82170046240a4aec35b05c9256e10a8903042d2566204804492af0ae4166495583ce00224a9c4830e69103e1228247081e01121a9c35300c525460f382e0929f09ac4a6c14300c5252e38d88c49293079c17349478156037a4a2c41b083a0f524a1c29d00c5073610b8215033607324a0c48310d124fe05580e0927b018c49dc21f001124e628d8766926f13f4239493581e624ce33f86838dfe1a0a498c741001124be252845c925b15641538210925724ac15182a7102d24ae3da82b10f911a7e10e869f0d2d24a638588c4924f071c2ab8210924b071c0e1870f8e1e0022491c7c50e7224860e080088d3f1bfc34f491f8eca247638188c4923716c4310491988660f5248bc72d108e018a48ac71b0011244e1d4855707a5244638b8008921f18e4408490d9026062c43f490b8316039a484c79b1076155441f4907829603f2482c405075d240e0cd800892030d0431748ff8a3e20ea47ec04f07c619bc37f86c291f70e5c22f48f9899e117247bc4cd08b923d60a380c691e714dc22c44a381f2128a478c5c30bc523be2d888ed89b61882475c4d309860fc2474c481106d239e25c861a91cb069c10b48e38312018a470c0f50619237e112800891bb01041274677809e199c33b48db835e0b2246cc0410101235e0dd82c891ab06840fb48d3857623460da82c8919f11042fe48cd85760b2a465c24f0496067411848c9836214ba463c723118b147c00448c3800a013c32c86ff0cdd1976002865b8cba196a460c2bb059122fe15c82ca917b11e445dc0ad05ad22e600283e30cb61be436248b787de139a45ac6050c31199600286670cc922ce04f82ca9163013c14a88af8cda1bec35348ad86360c1c12548ab8a9e07bc10a48a983ae14fa453c1dd0b8a14fa452c8a508fa122c41b48a590e611fc41c48a388fa12343b048a190ca11f4433489f8752116244ec28906f5) (ReplayFast.packedGroup 6 0x12944af49eb92a6036c25289eb06362aaa4f5c80b0e36130c2528ac70aea27ac56b881b06ca0db43f58041057627841224ad78bfe185a563c80b094a2b1c555c95f0fd5254e06d89a515ae254c15482990c261124555806314f22ad41778a5895b31d340da876495af254c06d89a50642184c2248aab15ab120c2748ab51526030c4de82ef071e039c01c8a7895a706d44454ad1817e0b9a560c31b136923862d3853881b70ad406d88e1090e1ee254ac51d0f8929a624387ee91c3036c47084870fa923865348ac101b6129424388e112be1fba470c48705722384459877a91c30c54243872310662384243883311d608a454a8ac7048a15d42d081a71076255c229853491c30a64154835311c12b361aa830a89eb13d427988fc958f23ac1148a95049529a606d8a68952b0c6c54a4ac181b62a4a55dc3b308e91a3e1f186670d1d2a960e78214880310040274aa1811e0382549c487090620e2344c009044a092a200c66d0df61a2208dc31b11be091a06dc2b51526100406d811b0a9712243a7411b9542046c24487508237046c15184050a961c0c38588eb0136255c0da851d0e71152e25284050a962a7615482990642018c1a980f5061e08a4475411b82361224381411b86420614252811b05ee0e3c32084050a960c842528353008212243b685ff11d608a412585750c2d046e25284490c26101408d854b8912257c3a9440589121d7208dc4c3030a046c19083531571046e21a803b1549036e20280db0f621f2415c811b11661dc208dc11b0bfe19043e6411b894a185c2c087c50f7a147447540db81b60aa408d84a5080a0a8c55d82990c822b3415c847b158e2b24459854b0e0e018a2a5c78309fe1dbc3c180c1153a11c208dc4a5080a036c1518abb05520a642a58ac50c8211ec2528ac112be1e5438b87f71006018c06084ff08e20ecc1dd811b0ff92aee42d87d90f3e0ae432088630bfe185c2c08853157611ec4254abb883a107c23880ad05b2075c28d88568a97036c14c82a9070a0c84064854b15752b2e06084ff08e1152e080854a9217008400f890a81b7036c56544d3862a19042694acf813e2332565c4a50c822b2c566ca810fd12b2e15c8a8f159322cc3c74ac791661e2a54ec3b307761e2408dc1d70b86150a06dc0db0235152e54e88eb022608a4187411b8c821014252811b11d6257c3f9411b894a2b044af88030bfe185c2c0851d0ff5036e3098449150a046c190838f05e614543208405094a11ec55c841d10b61f643cf886310960ae42ff86170b02214c23880db01ae152a4cdc5c30a7d152e4cd8945015a152c16c81d710ad2ae654b88ea8237184c2248a851506046c55c8021003e24fa55cc6130892139c4c0835309a52ace16588cd05721f3a269c4a512be2aa208dc0c90202134c261832115661ca43898a9d07e2023c08d8957034e093c2b782449567184c2248a8315722aca562c95f0f9d2ace20284a515820cac4af87f31302200c2ff86170b021fec562851b15652b16179855713ad2b06252895f0ffd2ae6190861315062a14252835506a6218c3ec85ff05722b0430b808f023615d455c82cc89cf0f941f584e695872adc3fe4ac186561f6415c82d7070602b40714a83950a10d401c808100820e0c5414401956a0ad42008ac0957f009c0704abd83ae146c3e34a5f8a361f12200c61308922a4c271832114be100455e8299157d2aee55d8062957f184c2248aab09c61294241873500c62aec4af87f8957703d455d4abd92a62af2357c6af009d19ce3798672957b184c2248a9314be10042718321150a2afa26fc46d0a81100652f86130892138c1908a85055200e40208081071e100426f849f093a047c06b847309d1297e1958a5f12a6184c2248aab094a0d4c55e4ab78a361fea52fc6130892138c1908a8500a2015415480390082020420084df093e047c0048ab7011e120c3ef87a50572255c0da8a5f10fd2ade17981c112fe2684122855111a910163248405156b120c2448762955f069c10844058c9210145604a87836a1f12202c649150e007c01c803d156e184c2248a8509c60aac1908aaf0c7e13a42028ab509061f7c44383410ff12a1e3248a871583120c3e14a878c922a1c4a9861308922a1415584e30642236455b8abf955e129455ec95f09061fe2557c4e3155e044c55dc98500112abe5568aaf0816137a55cc1a7049d2ade309844915560cac1a984e9156a10162a68404956b1294559c95f0f9e1e543fe8ab1857227e2274c48309d12abe55584e3155a137c206811f1347268c1254aad893e0c32555c3e507d6137a46cc43711b12a1e158855905e62a1a550caa1091222fc3a84aa98c3617fc4014aa78656290c3a4835310052a96040840d0082139a551c4a50c392a8604f809b0e952a7e23d87c0953b008400f870713361c0a549ca930fa20bd445f809b0eaa027c3bb808f056a1ed440584a5134a134c261817f07e2038c05682b905ae257c1958a9b8fd62a6618d8a9784520c2a549c7d1094a257c3f582b50f6a269445f809f01361ddc3aa84d3007a2a4a54ac11506212a4e15c880b011e027c3bb84c30636266c1f880ad04520b5c53dc32b06151136226853294af233c40742b594ae122453d82b515232a3c40d42b5856a2a3e2528a80951b108420e8546951725fc544c73d0011)) (q (ReplayFast.packedGroup 6 0xad210fc1a7036a280c12387fb0612048406b8009043e089c03184d307e10c26184893c86df15d41b789c90fd10dbe2ba847b09f6145445a836f08a22b5a1b7c2b90aea1fb438a87f10f2a1fdc4ab8ad7036a12ac25b87fb0712168427c85190846179c13f836e8a2b22d440144fb916a1ffa269c4fb02a50e261a482d70272290a1bac04114820e24127436f8bc2179c2e0828f11f909ae135848310121fe215ac1270242010c18482b500c50c2607b83f10012279c1138246856b24ec4f3824684d71aac121c0db018a2024121826b13020ad419580c90f9e200c3f687150f2a0ae42ff82d505ae27e455381d10ffa04e418489570142025400286590dfe19fc46780ba861306d455b42b584d62604121832b06420bcc184864906de0ad4047812101d605241ba826f048e069c0e38515087f200c3ff87fb0b022b5c22a8534856b0c84121826b13020bcc184864906de184c15a8043087e09bc12381a7119a255c3e7436f8c260ad4021832b0aea0dbc047812101d6134c28ac2bb0c0a0c02269c9c910050dbe1b7843f80c605440a680e7007a10fc28c436f83f20cac12888cd0f9e200c3f687150fe21ffc15c895705aa17fc3168ad7032617042e184ab096e07841f186670d390ad609182b502920dd407f826f07ce0fbc12289e70b6d0c2617986130c962a4c2ac89d6856b048c125814904de0dd2135c243064201540298a4106ea023c2418641119a1fe2121c32106a6010409188ad0aea010415a81a709a6279c29787e081b7090c06d826b09121d54405871b00f6120c23d8811101e238c061826905d501ee03d894e84d7036c13584890cb61d52135c9a30e361aac24188110612090c06d80c506de09ac062861306e2054428c85f50c990dbe38d880b126e0db2184c24301b61c6c405861306c60a6c28a424386de22da120c31b1532046c344804304820fc407c83088237046c12186c292a701043444655800a06fc32a86fb0d210dbe1b789a2926f01540298371090e201c31984e286df0dbc06d871b101624dc3bb84b9090611ec408880f11c6030c1b082eb04ea2a0452e881a926f1c6c405831b02f626d21b7c0db06de196e3bb84b9090611ec408880f01862a0449b881a86df1c6c355836f01b6184c28ac3650c990dbe06d871b101603141b7877709720314243848308f6201c408880f0a2a13f44a9436f86360dbc1b0836300c6010432d81230b5a16744cc40db8fa2036c3bb89a5813e22fa06dc0db116d090e18d82428d870c6c344c0a9024d036e06d86c285370ab414d806286df0dbc34446c38d86268e40487ea91b311444664809919a11444af46c38e361aae18d898e8d130c6c08d865b0d12090418546898636268c091465b8636010434444af8e36067c004424384860c2a1b7c31b0b5a16741f880f9134e0c3a183c03911b1036e06d826b0fa20314183836f02a2053423d8473101d0c1e135871b10160c6c2578063008201ec1528a4102461e5c04780f9060e255c0d381b5049a204c2d0c5b30b420fc2257c31b02860524091823d062111de07880050cb61a1206dc0db15561c6c405861308ee05fc0bd83670c9d11de18d87d10e36202c06289a5095e11dc1b344af86560314309881b0c9a17fc24388070a2a13ac31740db8fa20cac4048805046612ac25b84af0fd60ae406d44af895e1f42271c4350a3112be25789bd06560ae438d880b018a0b5c26980ad06ce206c2ff8a4309d6138a352c3e30b961b0c37f86ee8a2b10cc28c44e388e6295a06dc0db05a9134e18d84778082290415a8389811e069c4ab42b58636048c183824484b71aac379868c81b7181417f82c90c32065412d8565043a0f8c33386a4818b112430984a5056a036c06287b50712138c320838b95021f321c4c54b08ee0e2c1c4838d094a257c3d989ed0226134a23bc4770a95139e275846e88ef129423b84490c262a14177838f023a134e07180c3153d11de1a7895f0f65031606d851508ee134c52d861308920a64154838509ce0e2c57180c508f612243b040c5818a0b9252dc4490c26134c14c8a8505520e1427382ef128e296a548c40b081a092a269ca8f09a6184c22484e30c822a0e244876c89a7184c22484e3150a0bbc54184d3071d2a0e2248613150a0bbc4a384e709c612941a78a7915062a424a3c021003e251a548c95f14d1297627e863491d70bc452e447788ee22de244875488ef129406d851511d6184c22484e7116e138c540881b1522121c23d8807101e13f4061863508ee0bac1dd82750bad2a4628a8613089218f427149539502206a475c5150eee23ac56787ea91d7036c1b28a908a2b036c4a988eb158e145254ec4890ed1145628a8405083a107c23d884b13d7030c2384515864227ac1c2851505de2ae228ac18513d60a6415483850a2a2b8c02c8adf153a2a6a571c06315c3008401182e095bf02fc0a9811301c5293e3f98a4e93d70c840c284a513d60e3c177840512be2ae62448ab90ea527ae252895f069e27ac54dc4890ea527ae1a787f30e2e29e42248613150629a2475c953101623ac54d880b12a627ac13588eb01b6129456f82ad0082205c555871b063608a41b2881b15ae15d42c0824d13ce204a56fc71b1016036c252806306c62aaa56ec03d01d12b6e01e80c312e127ae4a9880b11d627ac54dca9b158f) (ReplayFast.packedGroup 6 0x2d961458b6382ce0e025b0c51f0d792d7e28f893096bb147c3744b5b911621fc31e888e96b3123c41a4b578b8218b2330c66109792d5625b85870c2d2d4e03785e696a3069c2974b4f8f761c343db88fc969b2144413873711f92d2e0b3865a96930edc2a0402b805606dc1024b478ed612244374b4582b20df25a1c2050326080a5a0c1e304052cfe2c18670967b14943714b3b90be0fc259cc333166f0a341bd4b35908e0fc24eacb3313a92cc62d585b516612cce2d285af1663216c1f849d59116214c4ea4b198b562c62597c7c90b4a1f12596c285051a1ed2595c1b50a5d2ca646a86c4958b179c562842b0cdd2c9e15d8300964b05941be4b2383fe003410140cd819a0812590c63b0c8e221a487c90f10352c7e58e88990c86221a58ec6390c6e220a58dc4130832179258cc5b111152c5e323864511052c560ac833106f92c4e13e832f06f52c46588881b0c6e205a588c63b0c8a2262587c6dd09ed0c2618480bc961b04b4097862e9617106420b862a96130e542fe4af58c1613c457a4ac58bce178c2138ac4960f182c1a185c70c592c163cf83f09607160c3624b01866618ba57fc33315bd2bf60de853295f7073c1714af98b8618aa57bc5c10aee178a57ac3450c5d2bce2cf862095e3202c1f84a87835e2a1a577c3270c412bb6193891a95d706bc1684ae986760cf432d4ae78c160ccc4c84ae58fb20fc2571c9ad0a5d2b7e3058ab895ab0e5c2994ac986660dea562c5c10ce12ae62e1862c956f075c2a04aab836a2aa61cd8532954f13b427888fc95431ef44ea87c8953f025c1654a9981360b2a121c301059603ac1214a859126299629186e294bb1d9c29186d694b7109c47e4a5989d60ecc2384a578ad21a8e00286a3043924ce04580f1126602ea523c28306f5126e24d8476946306c45074a298aea14ba511c79d0f32230a501c21101ba083a4ffc87f035a279e412884d0e66230a4ebc2810af223f2104c1cf05b202b4070820901c5237618d88dc939b17fc521837d06f6186c097849309ee01b433b86e4938b0ae437f82cb015a2a824ddc6330a3126d6152829715c526ae0e081e705ce0b8c05f836100c600dc152820c934f0d3c18a82ef071e296451049a385460bcc1c74999909e12343ae493b9276213a4c9c8330916213a4c0c6d709021b424bbc7df091a1d424a9ca310ed9253e374848d0dad24f6443847d10f924ee23e884a926f1db4247884291d324dc4748758926f11fc2478760924324843b1848f10712486246848b0eb123d61b28312886f00e421b80808baf03e42eb48d5857a0afc32e48cf81ea0d8c18748cb86ca0c2a14cc31505320aa445048b78f4e16043d548a186a6288c031472d8c3a186425684bb0c021b12383c76f036a1e1a37fc2b905ad1bf615c82d48df70884112869d00c51a4651f865d0d221b142c681be8df3092c2ce83f08de7089448a46e98e6a0022371c74500111b5e38180088dab1c4c00446d38e5a0022368c73100111b2638380088d871ce400446bd8e920022359c70b00111abe39180088d5b1ca41f846ab8e4e0022352c025001113ee01184fa878310741e043bd883a0ef21dfc41d077d1a763948008877310541dc43b7882a0eda1dcc39307710ede1c983b68d331acc35646878d661a1a33ec6b30cf90f8e37183e2809f1b8c02740058dc6001232cc6f30cb11a4e37986d0888f1be422346898df21a6233dc6f90d2519d637c867a8ce71be435e46118dfe1842338c6ff13550ad637f82b48cdb1bfc37446638df6198a32fc6fb0cbd184637e8610888f1b5422346678dae111a331c6d3088d0f8e36483e2809f19d4027465f8cda013a32dc671009d001633180048cb3197c00245f5803228a22ecc4190d49175e1a78a648bab156452345cd8b4627fa2e5c2c1137516de2aa897683c7006c0f141df8036077a0f0c01b03c1111e1ca84468a2b10642e645078832172a27bc41709ed0e8e1c883a2806b005c01a4033802e00ca1dcc01d07710ede00e83b6885b104c21640bd803202f205dc019017514161b28634887b106c21e443b883610ea063c021018d13ee13688d483eb008c0fa44d38842175a0fbc02303ed112e27488a0887f107c283442388421752202c41f0a090e2621085d884d7107c4e2421f804223d208dc41f083609aa06dc0db0236087c24183890972257c3fc864115510e264048774843f036c08d821f09122ad43a5864109722a043b6421f81b60c5410f82ef069e0e3a10fc11b043e17fc1c488e70ee50e262ff88bf08a2186a1bac673009d0c2600289cd0cfd087e06d811b0906087c3208785134a1f7a10fc7e905722b2208dc21f080a087c08d830886df0afc15e81b30cb90d5e31685e304fe18ac2f1813b051e0906357834a8237046c10f80db018a11241a782408237087c202811b043e0c2624488090ea50ad632c80048237087c06d8321018a112415a838f05ee1124490811a856b0c844a983528487023c090421f818a090c10f426b8a32213a121c41b083e14644c9421f81b60c840628613043e0bbc1c7834f06ae0d6453c8041024603fc1f383ef1196002412186490a3e16da121c0db043e0c8456a421f81b60c840628243071e0bcc13586410c921aac10f87cf11b22b1210fc36f0572087c302895f089617f210fc79506ea087c4ab843f011e))) (q (q (ReplayFast.packedGroup 6 0x122c3fc49b5836a30924b3c1b50d0a1fe41e187150fda120c16882c90a5e14cc049809d057a0ff435aca3f0d6a0e8a334c4b50cd11a1601a87eb0c92191c32087ff1002303c4014669936e0b222e7c5810a5d03ce56a845a806b00d43fa80f30ffa027c38a87ed0fe20b4416581b5035a06f415c8795177a1f3c195847b09121fdc36d875281e700d43fa809f01e61e54085c1b505a103ce01a87f51536042c01e8551006a1fd404f8101059602ac60f403582161c543f68c29034e06d40d681bd0f2a00d43fe855101e61d4c01e86690f9e0ae4165808f0126197434287f902ca19a43e787150fe22e7c1be838106560ce419a82791006196c1088065052207b41048a4f0ffe05142e74685985206b40de81a7036a1e5401a87fd021615440798753007a19a43e781bb0f6626d44f189c48cd30bc44b340f3812e0b2c61481b50f2a00d43fe815f06fa0e0413c832b012e042c2a881a705721f3c0f782eb042202b401380d0806b30a40dd87b3036a1e540de81ad034e042c1e187150fda1fc461a87f9177a26d43a9809702be0b2c1c082bf11aa094415a86850cd203cc01a8be3026e03425decc1506f526d601e87f30e2e0cac61b87cf05e22ef41068297136a238c6174c378e2a1fb43f882b9066e0ce419a82cb1006024c32e865b02c20e04148863d0ffd30d661481b50f2a06f40d681a702161c543f687f102ca0df41c0832b04ae09e42468753007a11f43fb8c310f9e0ae45cf82cb0126197432c865b0d020a4405d87ff05b230ce2ac81cf042130c617880c312a22442617c2f1017e039a616c2f11155173e2e78634828303a40a080e498570bc40f7821501d203940a089dc983f1fcc38b82b9183e1f3c17881ef042a01ec0744c2982160f0c38a87ed05920b4415e82bf013a28fc35a84490a6614bc613c3fd0745042e3f7810b090e122c3fa8c118ff20b24168808f0a660e5c6084c25899a308656a84589823116c25284cd136e2002085c7ef0e2e042c29d83bf1842122c3fc847f091e1fdc3a98a1114e230441bd4c2381261972610c1bd035a1c543f687f108fe122c24787f70ff21d4c5088a710f9e200c19c8c1481e701240b08067021a043c24b80f2982b0df40ab816104a2196c32e8bc191aa306a128c25904aa14fa085c1b50f2a06f40d681a70fde1c543f687f10ffa042c13c82510126025c16380050cb20ad43a9869b0d022f041be815702c219bc14082550ffe1bf42a787cf03de0bc41074bc18ffa1e5412b81e11781304660a880297830cac3a987ef07921f3c19b82d908fe02ea128c7150fda0b2c46a8c1105721f3c0f787150fe2307c178832b05ce08341be80bf006e055c0b08a4f04a2196a085c1b50f2a2f04400810b06f60e04165832b02be307c3a9410b836a06ec0de81ad0e2a1fb43f880930cba0e04396810b0afa2fdc3484bc189161fe40da8795037a06b438a87ed0fe20e040af81610ea60dec1958c1f0596024c32e8ae91781307e15c87cf079307bc17882e287730f2423f83b8983b06b40de88d5056a306e04982ca982f06d460b4c19835a197260bc1bb0529304e0c08c12982b0ce43e74c1382e2018a608c48f0ea5275e0c982c88d4f0cd419b86770cbe1a9c4eb84a709622f4c36582950aff18042bf861893af197c353861b0c3a180430189d711fa164414a4aa5954a0b62607c5811391275e2c389d6981b074c0e888c2981712945ea4be785962f9c30d4c09899e227a55dc2d90a8202b455d4c078b021872602c57508be0f2c2fb4c03851a277a600c5f90c312ffe19c86fc97e30ae45f8837a97fb029422d4bfb894e18725fcc4a717ef180c30d4bf58b0e18725f9c61b0c320ffc25386c497e30b540fd82c88a17142c5214bef86f60e045cf833517db05ac47e4beb851605ac1c04be9811e23e25f3c08f125d2f9616882c9013223525f1c66f0cb60ad446a809105952f862c08b2a97bf05041724bdd8afa1b1229ac1b50a692f6e0da81fe97b3069c1684bd786760cf447e4bd5872e11825e8c57917a12f4e14089d711fa2f46300861886df0b441b782ca979f10a44d74bcd88e60b9c139815106e12f2e2e18a1c9793023c22e4bc7961a0df25e2c0110cf1159e2b385fc97870e5c2964bc18c72200a0a7c5b50c41031e23a846f029e031a5dfc5c30a79150e1da8542977b079c4884bb98c0e2ee2581c33b05020dfa2bbc57716052eee2e18ab90c62181c5534bb98c1223f2528ca5105ad2ede0568470976b131422e4bb38c1218aa52dc42b14b52ec60b28512975f16142f14bad857223425d5c09705a12ea60da8532974f06ec1684ba5813e0b425d1c5a307e12e862b685b8920b241422e4b9f866e2e760ae837c97370b6416a8659026e1a0405d4b9584da2e525ccc1bd05992e5e4dc86e2972b068411749dd856627725c9c2b906720b5a5c8c3b70ce61b125c7c43307ad2e36052845c97170ebc22c4b898886111445c4b8785860b1415a4b858752117a343c2ff0602159407886870d952e0e160834113f12e0628d8b7f8a3e2a225bec51f0ff504a6198812906f92dee3308b79892a17f25bbc7e10a3e1b52094c12906012dd612c85d896e70aac06d4b7182d20e02227c27d06760dea1d0c44f0a5906de1d081b70a652dbe1998a4296db0d043164b6b8b260f8c3764b6996ba21fa5b3c94b1025) (ReplayFast.packedGroup 6 0xc6c126819b0aea092c13c837b102a206c6268816849b0c6c0d38ad3048a328c59b8cb48337184c653819b166e2cac44540a9869e02a20cdc8151952205a06ec97307d22d4418d8007115a089464d85a1049a0a64566824b048a2a442d681a7084602a41a98181024e023c4ab87e50b9e1f82054c2250636326c0038299048a066c4b9824b08062a4450c8c4104ee22846098081024e0374054424d92e60c6c00382251936325c64e807b0df207044c6824d01ea32ba37ccc9719361be43cb831b193a32c613c8cba993b089464e4ca38536328a37cc6f9197225cc5a88a19063622b41128c9b0b42092c12285750b5a069c658888a8df332e40fc8973063622b41128c9b0b4209e437c824d0b5a22443f28ad313e51be613c8cb9034e1be465b4cbb86560dea65cc31b115a089464d85a116a226e41958b37194925ce4568972996f22444f987e4996b0c6c0d38245053206d44094cb3836a2222658c61d0a6a2eb416884550fb532be2058122995b0cac4dc4c9f949a18ba5a8c8ad16a2327c5d18c2b112d327e1128c9b0636327a5a8cb51044a0c6c1858c9b06d226341958acd115a32b45d18c9e995b206459b87ac96a30c6c4568225193616845a88279033e0c6c4568225193609342ba8ba31136178c2e1852311252d461258ba316a22232655c58115ad26360038a49054a26325a8c24b048a15d45a84ad395a61eaa654cc4d166e206a653c7a70f5a173c3d54ca597c2204a651c7ab0f5e31343d445a1838a168412646f9844a0c6c18583110292326c00388ad05361be2650c7a5051a220a64fc19f049926462ff8990993b067c1224c9b915a326a5d1c5b51745326e02189728df3092c2d686f8943322b450c8c9312e5044e22c811308bd286628f82250636241450c845902260c4250cc22506360ebc203819f1431325e18d89b899270e9426c845899130d0416a4c87936e0b2a572c4c509ae2b924cfc38106fa0b44164828b130b2ba44bbc09d11a922b618d80f9133d0d461a8830e822325dc08842f78cba2fca088cc8706ee324c15586450fce325c456838f0e26036c3ed82f7008604446448120822304444c286d485ef049c05282f714921b52456cc9719260aac64387130fb20d4c0208123115a03e42d6859d15c9325e6438c9b192619143f382ab06ee1c4c06d8c96993732543e74c998a522e2a649c64919261f7c6438483192f11743ed4c8981f232245724c95811e2332649c7b116ee32460478ba6991f120c3ed4c8d8c5e0994315422b86a208aa645c48b0fa908ae115830a92ef05f40c2897699130c2c11686d4839314e40cf81c8990f32243ed8c870a4a1b52644c3770c8a03143f34c8789b2131c5724c8584420912641c0f9061932062b7830a98ff06d43484c7d911e0ce43f04c7b8b1a31e6258861c98ef17fc61289c90c36163425388fc98eb31544ec4c73836606a432e4401880205b2638c9c113f130ae2d6859d167530360dd87cc89df0e4c27749ab800e26aa1abcb0b06ad2f4e1488bd29713153c615439987220e6252dc41314b52cce00d8c0c89eb105c27a4aa7882e2a9a277c41709dd051e17681468d6b0e4435a4b31872a2e224d5c2f11355228618b88a094471c24511494d98aa253254fc2bb153d2a865508b2f8b462cc2590c59f1665243e590890e96332c645974c6f8f7a0fc2636c7f307e10f0601283c0877f00941df411581d604541828219049531ae1bd8381065e05ac32d4afd834207d2018c00b0cf100b6018802d11850e761ce8afc98d3218c1f84b91871e0c6432544ef89de13b45c84c67804231960128474877b00941de4c63869e0b8a630c1eb06c20b8a62fc31f0c4131761d7846098b731540044c59984a2fca2b5c6c70dad0e661cc839d11710536173814d05c5086e2df821b0ad513861f484e098af25541734905920a117a62ac02100460b9a629c1eb06d60b8a628c2e312ab008c4aa4c43835619720a3c34f062e0b9417181eb18860abc031814713d9313e19d85c90c5931362ff8ab889c30fbc2704c3b865630ec1714c4b901e0a243e04c49901a0a243df4c47902a0a243e34c4590260a243e24c43862e304c1c74c41871e09dc6094c3f8cee15f42c686ca987b079c3684c3b83ce1b8a1d8c3e5083610741d883d0987300f410b4c378076085a1bcc16b06f20bfc0ca8253118528ce2ff8a32986b1dfc1f84c318aa20eec2a346ad8d5a0022614c1b5057e02441664c258c0215f430c4c1f839e0832528c32b14a130462ba852c977b26b44b3cbc308b11c5e2998685811e2f5201ac6850ff200d45ee42e9817e0ba201ac0350fd6259c34287f905e62ef438b87ce977b259c01a87eb05e62ef440086850ff214a415c82c9034e06ec3d982a30c76191440187ff182214ec2e1853f039e083c106803d0ab530463fe8c1f007a304260fc2170aa2304260ac58517ef06ec29747178fe61c5c245847d0fde1fdc01e80c317ed2ef634287f9096a2ef460387fe977b00d43f58685177a1fe2608c48b0fdd30060d681bd01261a425fbcc3101ce061c53c4bbd896a2ef25eec48d0ea52ef630d85ff0c7e200a54dc4ad17ed28fe16882c9012602742fc82bd136e197430c84ad09762f724e2c1bb0b1e26d660082c892cf1e540da89670fde121c3fa89b5100219a460849b592ce1fbc24387f5136a)) (q (ReplayFast.packedGroup 6 0x162442987bd038a1bea0f8c3ed07d60f944568c6d0842107c2828863046232a41698027197a184c2ed881f0e4a10441bb817d05de0e3c32582790a120b94061884b03e2215c2e18ab915f20d5c2f2813b09e6161c2bc83e30cae1ac4366834b009609842a1842c83e307c417148ad87d6017c17d80fe90b718d44314833832a1a8a37cc231083e10840d789c910c614144b945f38b121862118c85f0462202c2ddc5bb0c8e213a126c2ef02fa0e3a118c85f049a0fb41f583e506560ec4431833318da17cc118830a8d3b25dc16845f387da0fac1f2833318da009c146881f0e4a104418f831d186a1ef40d7838105a2236c0b08984849b217c2f987d9143a009c146841b083e22b43ae8cb9109611ec42384cd049a14622f9c85f0b76213c2f9863910c517ce60180268b7714240d843b1883e108431a41f183e21a721b9ca9b012631cc362402d992e214a013ccbd005a1ca401388c50761009e013879f193a2282013c421083616ec42d85f704f2107420f846f109611fc419894507a20ea40138a2f10a506c620e841f0df100b6016885f0362190c42d41b1976e00b442f81b10be61f64427837307d60fb41f2831d064e1fcc61a8663865a2c921b9c3e507d60fb44278bb710b600b442f81b10be60ddc030805f0c6e218c1b98663127731b44dc869c8be7216c42f884f0b7610741f583ed083e0f9431b88630cc631b418e85f3034e24ec3108c4107d60fb41f28489108e136c5d58c34838b071434e45f387da0fac1f2885b109e18dc431866318da17cc18e85bb1985198e40f87250822152615d8af511822334199860b0602003c1bd837d010a0de20d8c85b0cc6216c5db87bd13261e7c0d88548932732ec42d46df806619ac32d4549932626642a68559196a215c3cf87d9050627ca016cbb710b615243de802d0dbd287665a89988dbf2714331c8530aa6264a016c85b103e1c942088cc9138a218c42985550aa61e7c419844f035e236c14182bd057e0dec102833d005915265db885b103e1c9420e84110466326c66685091992332c43187d913920ffc3318a1d0dbe33441688be501421d74508809d0cc215244254cd1837a06cc42985550f3d287625283eb07da106c20f83e5153630d428c817f1979198e664886313920ffc42d85f30a1216ec40f87290e4a0fac02f805707da0f9433188cd05960b4463688d5034e1b7c54d8c3506361bea36fc6df0bfe207c2088cd08cc712941f583ed0836107c1f28663108e027c04d8a1d1869198e664886313920ffc2ff8ccb0fb2129428482330cc60f8424a8cd3058e17f2669c08f103e1c9416488d50dd603cc2c9466387fe17fc42d881f0e4a104433182c911aa1b7c668c6c50ac61524316862b067a13da331c44907fe216c40f8725083a104416386630eba284442585490cc22dac0498ccf835a22e2331c3ff103e104404b8091097a198436c85490cc617f2666cbb70466326c2dd881f0e521c9420883eb00be015c1f683e5109e129c25884b5186a33342fc86050c0232a41648c6d0fb2069c18d8bef04f21bea666c85b199a32ec3cf4ccd90b6213c40f87250822264c2a98853198b31640da82c905a214cc00888d499373334427841f0842321c30e861b150226dc30186011952218c16487d91936003c40f872508221bf437f8cc50326020c3484ccd99922a044314ccb903e1c942088cc910c617fc19c89df0c5e18b44e48a8106fa158c12c83ff09262c3403688fc943b1d740bf85188a93158c2be88530aa615244198a1d10ad332631e885a998f218c20f8421193533165cf881f0e4a10441be837b13f205ac13e885711fa146c2c6885299871ca402f80570df71bec1234cbb8ab2264a653c1d705b52ede42d880b176e1e7c2ac864913252ede405885b176e19244274bb7994e32ec3ec847d1096107420f82b9176e0b62660c46b0a81329e65d87d903ae329a65fc1af03fd22f620e841f117932ee4058cbb197b1d74456c41d083e22b265dc85b0c9232d265cc41d083e27aa65ac41d083e32d265bc575139132d64f5893a995f068c0fa4c2b836a080253dc33306f916ee42d85bb0b4e214c1f58b2f185608c42ba8caf0fb229ec40f872508220fac1f683e50a5e18640d681bd0c0a180c3008c6d117e14b430e831b07f630d4611cc230d8929ee65787d90b4e214c2ba881f08220fac1f683e50a5e186430286030c0231b4296861d07f629ec3624a3d947a0c2a53dc013103e1c940d688bf0cba020c53d86fe995f15d430c8ca987d60fb420f83e5084218142ff8c6d0a0a218a1e2c3c50a812286419841d083e11fc4504ca790ae148c34e4ca381060b6264ec03d128931064f5875c8b771ef462085ba93230cac4c84c9b865618d22ddc3ed07ca16ec64bc51f0d3932261d483d098830fac1f6898d13a92a4615d88d6931b15d45fb497394561f62467c62306e508c603083ed0462069411742318462089434e48ad89022286237884a8763211c24383b110651be6237893a8b430fac1f683e5031605f442784b5186908c603083ed034a08c2211c2c11911100e0e78c628537147c447419b829a318403140dd8a4602a618d8007044a326c4b980dd119e066c65680a883370a6c2d6824a81530c6c64d822501ba233c4c688cb12e60fa45a88007115a168421180a9033509360aa837e8337) (ReplayFast.packedGroup 6 0x29e21bcc15d06f12a1e01c806294f305ec0744a59880a18d228bc5170bed28862b18b74943b2054291891494330efc50849df948210424eeca4118aa10424d5c7290dad269e2da84dd0c4126662448b589327122443249858d8e2a224bbc0ad14b1051e17681470046318a4b9cb7f111125be26b83f0929b0d9417549458892017c078494387a224ee1d283f091d7148c36148e3891620f22d9c3ab07e114e61d585b30a71230e24487a0917b21dc29186d0915b133444f48a18912219a431c84f0fd5217e06e8c5a90b71ea429186b290af148c633800890a7219c26a8780909f0f943da484b811e302a423c51b18f9207e26b8af09017029c22f47f394e62a1c3c847d981ba1b523dec0dd0d651e7e28e8c688337037435e4027804e066a06ec02701b902a601380a88eff009c4a1475d804e2e8a394c02716a11c960138a18828f009c0a346fb804e2e22366c02718251ac601389dc8d5b009c5104683804e26aa14cc02705310fc601383f08b77009c4d345a1804e29e203dc02700f50db6013836c86cf009c1b34543804e23aa210c02712990a8601382a0883f009c471441b804e25ba208c02715810d4e013835280c7009c03143eb804e037400443e5804e037448a43b1804e0374371434b8b4631a217bc11f024e127c07f42b789420c32118caad0d5906c629186d280f301e403f8214832f2c643e585a7112d05a622e886a82371efc48d886881e321bc3c684d9098e2cea02fc4db098a135c61a4057863a1882016c32d06f5009e2a1802d10be017c078832b004e13340b4402784621fcc2a1880b005a217c01380570c420c7c18e877f0f7a0a241c0815502ca046a02bc57500ae06c20b4c0270bb6107c210819680af2284078805f0a86202c013802d10be015c39284110836214c31c886306720cec3ec816910ae14bc2e181ad0a7e178c0ef82910d122ba2118c0f10656150c2dd880a832f18d432841698696154415b40f180be00b442f8543101603c43bf84db06fa05540cb875d02d2046a0cbc2310fb2009c2a1880b06fa055402f802d10be03c43bf84db113a1ef4193834b05e20294016885f06960f94074845b007a246c1d740f1805a217c1be815502ca213c266811a80bf150c4058027005a217c423805f01e222743de831d064e1fcc567877e81e30cac2d0802d10be009c40f872508220ccc19d833d0fe60c7418f87bd0efe0a2404f838105960b440b08197057e06e4461405f908e150c405834b07d6017c07887f30d9a212c17b832b0762218c19c833b067a1f6436d830d0eba03f404d8027103e1c942088a9913de17ec0cb86fb00262f8c1488b6285ef1b34425884701e21fcc2a1841f084208c43ec85050d62214c341809b05ed1a0e0138421083e08c43ec850510c6150c405837b05961a0c2fc862d0bba14b2358c863004e202c44e87bd0a36215c3588ab90efe17e44594231804e150c405837b05020a445158231117d1bee22b84890906129408d875d02fe213a37cc673076d1b3623d88468d6300b442f80270bb6246c26a86508d07150c4058027103e1c94208841f084222fc16582d106f60df43ec85f9032e0afc00982910502141432e865b161a218a32bc16b0be70a441c040f18a86202c46082bb119a003c047809f012a03c419585bb866616861d8886281e31dfc016885f06f60df40aa80f1109e1354090863901d6218c305830081e3009c1408291103e1c94208815d0cde0de434182b50c1e03c417ec19505f9150e01685bb10bd13ce0be89a2883b024404c8664805b13cc431802d101619040d8441b8696107420d8557191113ce64b8027181e214a1f6c2a301b50dce01e890485ef32e43ae402d805a1f6464b8853004e160440f8725082218642fc86010c0614b417b861d07f60cd419b8bd311fa2d4c1c0434b80ae1e7a17bc0270b0200b43ec881f0e4a104416b837b06fa14b430e812b05220a041fd88fc856f015c3cf81ef151900b601680271952287a118c00f103e1c94208837d0dfe1bf4041812b038b064c4614057804e07143ec805710160a3459b89df198d015e1188027038a1f641f583ed07ca0ae402b8bd1117e0b2446d81b303521ef41908315186a1fcc1a584bb12bd015e11880570fe6181417b4057838a1f6415c823100ae0cac1aa88bd0dfe218c15b884a80af015c18641c5804e071411886130bb60fac1f6841f07ca10841b98c6d0a0a19321b9c1c51016009c20f8421166e2ce4195885a838b08c46548057038a27b43f982f78576015c0138231103e1c9420883eb07da0f9430c85870af22334164895f011e06a40d984a5069630d409085a1030a1d74427809105ed0d2e118881f0e4a104454d8c22838b07143de80270462207c392841107d60fb41f2831506421fcc61a82bb0696161c2bc88cd06e60b221a5c6190461071601385f3046101862c384bb0c39015e1f5805f01fa015c1f683eb07ca22b4636831b038a1ef202bc3eb00be03f41f683eb07ca22b463680270462015c3ec82b900c20cac37f8b37117a202c425835510c60ade2ff862f03e311a42fe406187da0fac1f288ad18da071403087bc838b08c401385890df101861f683eb07ca22b449d405787da0fac1f288ad18da107c210850510c6015c1a781f080af08c401381f90bb61ca4030805f00ae0adc4e485750b02)))) (q (q (q (ReplayFast.packedGroup 6 0x1e040eac92f150106c60ea89cf036107562248521143211720d8c51b155501ce0188073036221243978823090621ec43289c9150232f422784a5094e0ffc5f689908363075453284831502129422e81b083ab030c39d882910aa224c63289c9150232f422787c7094e0ffc5f64073917a0c7c4d980c303aa11d464b802500c605ec0708073023e09ac2394031806220443d28733104a213406481f50ff2277e06b8cdc83eb1e943998825109a14ec06480d70f0a339c0fa450b86361cd454084a513bd035e06b83cd99960b9615f8c1a81af113c666837d19a20e02018c031133e035c4f140318062035c1e6808f05ca11f446687f685cb030c5e682e4879b00c457384490a1600c457384490a7605141e6403195ce00c405280d70a762b0457780c3195e0b9a560c031011e2b9c05280d713c611f43d187830da2059457587c1063a32b41be403181ae01dc5738ac100621c92577c47d10f628cc3c1403180ee2f0403b84490192040423e88a510f6208c53c85ff0a1a00c419587c115c21042560c0d700ee1c9406b807715ce11f445288490e5e208c5608ba30f052b0618f8ac109b633a4310839710ea15d429a4ae781ae112c4f1c0c308ea030c35281a305cd1ca639486d280ef030c07280e300ee108206bc0d70f2e278c48a808f0a3e042c4094abf89b62bba4f1c0d70906203429d8145133f11f4407443f87fa1ad206bc48301ae10fc0478379014a23344888775006a2df221fc0d7090610fc285414581860512285c37905ba030c4cf42dd996a2a0428582dc933f14ec0a2443f81ae120c21f80c3079b0de44ce83cc8e4b11f43d1443f81ae120c29d8379133a05141e6cae702ca29ec16ec47d0fed051623a83bf08e6117422f849d079a10fc0a280e081af120c16e87a10e4a035c052876f0d6605940d182eb06560df2392c48305ba1e8429d847d0f46030c23a8025077e1174239845f074a1274004852516090b76241853b05ba023c06b872513c6113c65e899f05960b443bc87050efa0af415f81b3056a2fac33749e38a761c9404782d1035e278c0b2837d0656340c16587bb07021edc38682bf19c5278e3c087070ee216c428e831d00be1882392c0c90202029441086d3015200c43df42dd89061c9406182dd13c62afc5e0c99f17812afe010847d19c20c744c749e3819204044f1847d089621ec4118a81006212944c8c7c106362642018c283035e236c10282d1057a0afc00b803093c70c7c4bd830b01f2112c4528ac109b60e94310856f07e11c9639289e3133e2afc5e0c47d0f05267e0b2837d07020a2c519885d105a1d0c4cf8ae903662f046654abf88ea0ecc23984eb157e0cac6834abf94860df40b2878c93c71c9455f848313c611f422588a50f0621243978823174705944cf81b5170a21d250cc05f0f01278e29d8a19063a26a4681832b06c611d41df8a8713c6038250cc7710f7e1c343dd87b702ca11d44cf83bf08be0ea43f94725957e11f450c844b0e4a1f0250cc53b14322e8c1758d0508e9319618d8a1919b62e8e6328ba2957f0a0c0d78cd9040a055455f41d5943211d40ea80251745343e145865a8a1b18bc286837c97470d8c1b08063150e2e8a686c8751a17147c3684d098a3a0fc2683ca0505d534160e783b30a81340e18e8cda9a031bbc28a4cff8382083414b82a500c513d627a8af899fb0df41bd806d04f6100267dc6830dd1175617889890e6a079c4a8868306560d8c3e18063113a17544414cf9856a1a5c0ef4cf780ca150a67ac97f0da533ce01b817b01bd2c660b78b188c4b189429f4c5781860bc462b4b018c162c02678c30b05c633be1368afc99db0dec1be828b08011c9639286d097db15fc5f68cd899d7182c15d85fc99d318842d2865083eb07d43e1429b85361af2673c283148e06bc66c844f067a0814672c0690801337630582bb14f62c4c0948401066601b41bd41f581521ba20eac31f19ba07d20b5c28313fa291c0d78cd903fe05740b581d506991e7e26484dd0f3d336e66d81f4876b0ed43bd4ce399963342670c7830f82059466c4cdf89b632761938c9c99bb0c7c66d4a87803e2a1a657c2e504e632ba66dc2eb03420c2a555c7810ef62aac3c341f585d60c2c13681f499b30a0c1c04cd794120df266ac0350ff5334e17881ef007a154410a827914120dea668c28b15d133360ab81610cb5332e639869c99930c7448d4cc78ff2330e06e86e8997b0cf45ce4cbb8e92200c1f587cc99731fd4654cca90f7d1a7634e82c895cf1e0c57387748a170ccc2858a7a996b21ec573880086f30de43d040018002028a4c8c0a50e4a2904208802100461d14368899105d532a606e86d286f32114410872b0fea0aec305833314f62304466830106f606cc1bc4c9d8c4216ac3284c8d814a1b4a2eccc8d0bb218aa1d8c3b10f95326e06e86d0992f07cc1b082ea99130bc40618949151131b6241886a98b7121c3ed4c41939e308e245879a86f302141bc4c138f960c843c64c0393721b5a5f1c48b10692ede29083f0974705ec0704b8980820bda5bac5010c692d8e0c3817500c525f6061897c96b300e40744b5381c603a4060803700c52d4619a828106f52c660bd806291571ac44554a8d85e22a32560c4db17f90c1e156817b060d1a3e347816c951b31541b6854292db079c4b64a798072) (ReplayFast.packedGroup 6 0x55449f450d863e33a424fc4c909ba342224cc0f11526219a1f2c2891591067604f840081e31ca407880310fa2067423e8c650572126419583410fd6122c403871b08be11741d483a5102614341f284e5093e237c189450d91ae1ed224ccc4118ca112422f83970752204c40c85ff0e32201429981bd035a12620cec0f1133e00c407887d118ca00c407887d10e52267422482c308be11741cb84c509ae2bc40ce83a9102614341a087eb0b9a06844f187b48b9b069c299450d88ca1c644028533034e06f40d681bb0f6a06843f5860b09330ae42fe86ff0c5e023424c86650ccd06862d1831d0452173412382a500890676078872908ba131426b8af10a3a2412078c729006206742f78b7d0672143406484490342029422e8b3d01e117be3f38bed14661dca286c5ff0a1906760ce8729089203245be899d03430ae4382877905922ffc5c988bf010626420cec729006206744ce877302ca2c9419e833b14320c743d887130fae1f4c3888381050e2bbc46287e0833b00c439482c3133a1dcc24587d5007a2c941958a190daa0c2c0d0822d033a2b9431086510be217bc1084aef8cde196c60e869c8e5300c424187db101a1ca45e2886e8e53120c4068aef16fa120c406884510421cac3c087290a921fd2394c483091620d45778729058531c605686fe8e5300f4406872918e21efa63ac51d166931c619c8aaf0ab2227443647298c261ca260dc0a11731105e20c84170c612abe19c8bff06f628ac0e78279155d2bf614b8c8488f3166c1f842c388f220443d2803115fa1f7a0a2c33905860512599cc9f0dfd11e623c803116661e5c3e88c1b18cb023c45f4c1b88be306c1d48c418916201a60dcbad10252fb605281d4979b20b42ff8b0896470c2c591831093b7276c3c44a4d85ae29345214ba388fa21ea599c03108f22ccc5d187930f5a2f162ff83390a192e8e57e8ba29783122c4204ba38e221f4c3eb87e70bfe28cc3b980a5174633143f04ba388be0ea46454b3388f200c44ce8b330f261dbc5bec33916492cce0188479133a2bf438887d30fae035c3b94b23829203f257ec33917e125ae3e486f981ba24c2273c0dd0d8511e623c86f8889b11342fe447992d62bbc06484830896119423c84e6927b182c64f85ca88f30ce449e84eb08f22f8a49ec9c105ae02b44b18be289cf24f44354479877611e405684e6940f0eec50384e785ae139c4e04aef8062323a573c9b90da92b0653c87ce92df13144b74aab851605841bf42db8032006c16d45c98f7a1e4226fc06f08010b0e0eb8c7109be329a0a2c33903ae27e46388ca711520b0c16281390b9202ec33f8681028a0ad205bc2d505ae02dc5994a798fb21ec2532c533143b1f141cd87b88c4f17f4313853e927b0ce449e4a1986720ccc3e7493d83ae27e465388a90a820b144e08019083217241c984f1017619fc3408b87028b0dd41458b22806300c449e814493c706ec299493d98ae24f24c8c00f032619e20a2c0311322051221fc2d1087e0b224c8c887127a273c4adc48b108510fe299852f057a0afc008843e92270b441ce826b857a0afc33c41458062206c4898145127905ae15e82bf1789051616987af110e1d1c430889502d61f3441780c308e609ac0a2878f02ca0e041be83cd051609f4195865b0662200c18982eb04422bf20a2c0a50289244e01888710062229624188868df3120c40645d585ce035448240318df2204439a803105e2315c45285d5017e256c32845d5807a0bc4072808f0dd223342ea87f88df3286401882f10df2315462b891308fa2642489c44b05e2029450e80bf08fa229401e8a7901d2018c0aa8c6114f61fda37cc6f913c62bbc37c89e3078200c4178847d0896229443d80a5007a244c2ff80e5028221d4010895b143e21e250ec0a505e2038c67984208df31be450cc03118ae267a4c8c1ef05e21e0c0b28cd68df300c437c82f118e9256e01e895a925f00f44894849803e039237cc03105e224bc4c889e318aa07d41e182f108fa2124397878302ca0df419582e30a86073c03285410df22ba24adc5590d62256a4f1cc57006126460188c57132124be1df8a111149216e23e8874903f2524352454585e200f42ab896d0011142e26284d71a1113a64e082c880e70cac523403180e6204401888810a8a221427488670f4a1ccc412884d0192035c3c28cdd014a1fe4285881e8a8b01cc2a288110f4a1ccc412884d0192035c3c28cdf103f339c3e1454580e600c4440886709d32a4c4e784e886f3131440f42dd8c422a5c4dc84d7046101ce0398031143901ce039803110b507d623e887680e70b74039803106f2029423e81f50f050de622582dd80e600c423280c305ba029423a86a50a4607d43c442dd8062120c43589cf17c501ce039872500e600c462087a880e701cc16e8165164a0e0465e844f06660a2c3f887150fda0f3432d42dd80e61514497837905b926464ce844a925f01cc0188379018611cc275892f139e122c3f78721106220742a4492f91262dbc3fe4379933a0de22a2c7750ef21c143be854886f301cc241837880e700c4039847d03eb05941be832b03ea1514424872f1046035a2a2c0c305d6151423a48bd908a1cac41080d683eb1cec414885501ad01ce23e807283631f1c054c0a9151101ce01880730f121e0c0d884830f1a)) (q (ReplayFast.packedGroup 6 0x288c199896b17da142410187f10e2a1dd43ca84d519ce1ecc19383330f2a246c33687fa8d671e1c48d87708cdb26b4595420397da25ac1958a23169a0cf419d83391a3a184c28482030ede135418f866d05121e444dc86b28cdb1dbc18f879d18f9080e1468b1b0702339c26f8ce50bca179c5a18a2f040608142e185c103c606cc34b82b50cda0f642cb4d1d812a332e15f82ca98fb18842ba838109be179a511c96b1446345c04f82cb0bf60ce419987cf0e221f4c3eb833d0676188c5748aef198a1a7463e88d508ae06e42528cc90f61288e199832b1a3a288c3f887ed0e2a035c3ca82f11a31288e68e832b14461b6c68f8d171995347e23d872e99970cac68e82f1142a027c16585f916160af40fc833b06722ba434481df08f6266c43b4a23813e25ac16585f916162d3468b8a22969b005c00d8709051a080a511c09f05960afc15e85fb05a20cf419d8ae9169a1e645118aef198a06e43d3845719961e425a6c09f01ae06bc0da839107b20f741ef87b7169a332c22b4d1d9a2e1c043ab875b01ae0cf419d833915d2346e380875b0d121d5c04f82cb15de0af40ef899b12713466505847b0fed345e14889e982c20e02271c03d063a26a4186841f185e03f403189e90942138a665c4a51991331634e8ccb059525ae2448847908e225c662896a9a2b02b40704cc59a2a217441687431a2e1f9c5c9cb9306fa22fc6628a2a9a2f1d0c42e8d15033a224c3b58cd31a1d06765f685090b8618b4318837b06fa17e4097829105020674165446d8c622efc2fc860905ae11b427b4d158ed60cac19c8d118fce2d5636d8c8a908f122442388590e7e2734423876912d629dc19583390db61f924e6c5ff0c5a2fb4284847b06f609644e6484799ba122419e833912d6188c68889c916aa160442387e29a230cf41958b551392160468843c98eae0f244144b55950212ac5e885ff16aa2fb428485c3190a2c2c57c86710dba344e23d84f699bb17fc3168cdd0c31150e1788ae10a85344623d893905e21b6c17181ef10ed25ae4b588970f5a2ce44008bed16831d0c42e882d01ae12243c6885d0e86142467383b092d712244b58b41105621643d5873f01ae17fc5f685091a0d25ae5a083330ffe12245a0885910561eac39f80d717da14243c588590e7e339c4b54b4196822cdc38487990f3a17fc5408b5509560dec1be8b0d17a52d065a083330f2a17fc30c85890f22239c6824b4189120a3419e833b06720ccc2ff8bed0a12272458585790b0e16241c088e71502339425582030036137c20085e500ca170c5a086970ce21c7c3e987790f6e10443f64d0f890e2102683ccb50c5d34163de876e99cb005c6724b7d96fa1e52679c6f90ffd33a625b858d0c2d260e061898299c71e0c4b0831b0f8114361bd837d05220a042864ce18d12077a475c8eb111117c62f882d099bf04bc2004b4b82b22d2a5a0cb431681281e503887a93bb0c6c4ee4cdd8bba0dea66bc19903c133461c8852c9997004c46a4cc58256071265ac44f06fa04bc6764caf99361e0a656c45505a1329e2ac86b1186e07ac1074c378ab21ac461b8062993f0f0448c4c978182039a647c03701d12ebe1448bae991711ec43d49198ab22462642c3930a793106255861a97db188c1bb8bec8d8f1b1c3874c1d8f0e139e27387c4981b25ac3c54c018f8a2fc628f870e955f037436b49698b7a25a226ec4dd155d2fb60188ab4978b0534358820c8fb31ec43ec877296fb17243b74b3d84c214fa594c5b515e12abe2d78620949b06d40d78b6a91bb15fc52642ad88220ab446e4a4d990e0b2c2558b2893571adc1d1499f8b4608a4123493f99861e12452c8a50e9d237e46a82c8914b184c4d548618c1213b431742c3891a2ad43af40f199761e3a018c2c301e2206c01887e9110e229444d82b911be218425a878f0a1e2d84447837d065a200c18d88d70f99218646f82b9110e218441787470916210c5b0888f175a235c3d787cd007a24fc196880306361e3c15c88d7175a321c515861d184a2a6c600493f927e267a46fcb61111e26443d788870916210c01e8a4d065a200c19582b911ae237c3e64a4d964a267e1be878f02aa029463880e08337066c3e641c5801e1bfc04181c493232d845d6888e920b02242fe48df93721af2452c03101e21fa440d888711be229443889050f1e24fc19688030916210c51588bf034e023c5da845f074a0ea4634888f0342303249fcb25110d241607888a5133a21c2452c0f1114907161bd837d0dfa01b412a81c491bf03c440d888700620b0c3d787e910c220bc3a3899d0f1e05945f88337066a22ce1c083cd1a1d0b0e0788887090621c2078c0f105862214408803111661f7a234c5ff06721ca437f8469148522ce15c85ff06721bfc5218a4d03e221ca394c2b90bf9199e25c8a808be3114454045a986fa01b412c8b0d080114360ab8aee83d307040f482108933142c44f42c381e200c43ef88110932267416144998f0a0ae419c8a2b0dfe2ffc1bd837d0596020c0c9825502ae01b404e89e688f316a423c42c381e2204401887df058614343fc8499007a2abc2a8855911022bfc44145ef893e1882286c0f1093200c43ef82b910ce0b0c286887f0bde22cc3c245ef81e200c43ef8cc30f8617360dd8a2a8a1b00f43ef8811067214345c9837d015a) (ReplayFast.packedGroup 6 0x2a044738b0b19d215d42558a5f0ce21b741348d130bb109a62ff8b0b14be19c436e823b17ae019423d853b077e17fc284833d0656338c27b86db1596030c4f5862b0abe0bac2de80230a2e09a40314c1b96362f164b088410736278a5a1cc5b0fa92cfe24387589637258443745f585aa0b5c0ee81db0be92bde2b18b6a95cf12ac25b8b6a958724ec22c4a7985121eaa530c51b0781297e3bc831b0f6d28862b78310943b20d40ce883e81670b0405949db93922a041ff8493144123e655c8c4f1161217e21c851890af2f943ebcc7301220dba3ddc1cf13351e762378857077d1df60d681bd03760b2c4e48c2515360afc348475d995e1f0237dc0a708b91b962c68bd68d670a045a54693920a19e2347c177185d1a3614589e885bf0bc41b183610d62107c031803705be039a121c33b067a035c12183808d170bc401e86db142a327a306c60d0ee51a1e0478bb48cdb029447c42cf8e2e0b3a2e4caaf0ea5149e3ae862087730ffc343439f83de1bec01b802684873394102423b803a006c2a042038b1a14b20cec489000504be2b981a50a4d02e664184dd15e60fc2026c5850475000e2ed896b04062fb4284819d000604bc44e839f0172135420b824312360ee4025804d05022c1c58185c702da1fb43fd862d0bc61a2c57b8a6087732fb42ed8203017214240ce841705b60dec1be829108da1002121c41705b61edc5c940b98bb6080c5f685090486067400187110fae02e43e7439f864e0dec140868e825f1df438287750173182c52f40038bb625ac097831f17da13543dd8203033a0ee4284837705b6105c1cf866d05220a0437f8bff039e172434680dd12361b0c0018139017218c436885bd0b8617742968a89073630c4357468d839e1bfc3468139017218c43e085bd0b8617743e38c310a3628742968c448d1b1bfc20b82db000519b62ed820317da14240ce87bb025e0dfc236866d0096171c0b685e30bca1a341fc8693090e10b2336c5db04062fb4284819d12d61eec16d831f09aa26b442f439f85b6276a097c7bb17da176c4b58203033a0ee43b7889d0f3a2ffc37f87710a1204bc13c829105020e7c359878709a213040e388a518690e7e0e7876f0e0a1df40018139017218c43c185bd0b8617743c4852d18620e6c3bd412f8f762fb42ed896b0406067444e879d0ef21df4284837f08da04bc3c4851b0f0e2bdc53c8509025e1e24382885f0aea19b2001c04f0cee0dd434d86e50d020e7c0f0800308f602ea53cc04b0b8e05b431685e30d1629863048b3e93b70a241bf86210aea178c2e3885f88da104c2f347bb8bb6080c121819d0ee6227453c466d8c4213442608521186911b60958b0d0bf20b5a1dcc5db04062cda098c1350262270416b419d8bb6080c20b809f0486176c101819d117e1f4c38887e30a1a29821cfc5c308da2ae2121c5db04062fb428483b910be0dec140837d02aa2274336839f12d6067434789db09aa0c9c3dd8cd314d2182c15d82428f77105c39d87bb0ff9276e20b87050f761dd2347c4170f661c343dd412f882e170c55c85e50bc6321431886070c120fe4037812f0d1d217e2ed83b904062274336839f05e206744ed885f06f60bc41bb87c703de0b9c0618b1a833b176c10184170b862ae40ce8631003618923cec31f063a1dc21cfc39f07722fb428485db04060dec59b82810f3a1c243ca87bb9446182c317439f8bb60e7a1dcc5db0772080c04f82cb119a17e401a8ab9158519b65f685090bb6080c3dd866d0ea6182c3ad870114bf2c1c3178a2386fa0dec0368cde8cdb176c101866c8f77176c4b583b904061eea4d3caaf0e9d267e557874a843715ec10d4115822e0452306c31b15cd137e62a8bc48827104c26f41a187d20682013cc55004d086e306821a92fb001c67f4939864e269a452c31d133d1fc6177897c8813132457642c38a120b0a0cbc529032d0ebe20483ae8f771d2c44e88a4873f0ee44b58203073d17ee1c88532873f2fb45a684170a120dec1be828d05120a4414087990ede1e4420084d5063e246c586812f0f4e17e430386090c6234741648c1b0bba06b432e852d073e1b121dcc96b040619b43dd82f1020211241bb841706f60df413c828905220a040aa8157013e251c16882cb034e17e455c862d0bba177c49c831d13520ee43f8873b06c607bc0318457806e08321dcc09f05960af42fd82d106fa055c1bd828105220a240fc804f0cee333434a86bf144606fc00683b90026115a1dcc8271112331466983b91075288e668850c92731c343db8c4715de297a3ddc96b0f76227420b837b06fa2d3414682810f321e44666809f0a1a331416587a70bf6115e48d84a508ad1eee18e889d0f221eec3db870d01ad19b6336875b0e020b4c1bd837d05220a040ab8d1b0cb519b63ad87570e02035a101c96b17da1424195833306720cec19e8a2304061f3c3eb87110ee6135418f8ae70f620a2463e4203840619b4199875305e20cac68c466d8406288c4b5832b0cda1fc638086db1a3d19b6195833d06762fb4284866d05e21b6c5708a15127209e43f88b4302fe1a0c208803700820204368843515122f2c3574b4386ee2c6e23d8c4a9273142433682f115c22c6c1c08cf708011fc623d87828cdb1d2c18f866d18061d3a336c75b05120e0426f85e50bce170c2c289388407))) (q (q (ReplayFast.packedGroup 6 0x7e40ce82690a12096a026c04d0e8a2314002404d84d2045c423804d0cce05b2026c04d03a6090a026c0b7000a09a412a804d090e20c2026c4870e422074026425585e2155401e891912da1a92121c7110fa601320e9c5ff1615073629283f0822f02dc19c81170656344208bc8470cce0ce4199832b016e0014134847b090e073408b87730db61e0a0e6c7cf0db61fda08bc1170faa1b6c41b411782fe17fc2aa8433007a2e3c48c83a7004a1a2c3ee86d5022e073428c411789860fc4116830b022e0c4a0e6c55509d613e427f862b07e21ac42de85990bed02de14580b682d7190c13440b78eb61c043b580b71399051605a80a103720b4205bc7010eae1d6c3b583330abe1d2c3a98aaf009a1d3a05ac65d11aa06ac164404d93922a042c8845105a206e446e403f835e090a002c00504d202d428489bf000a05143df875f009a1e0405b87a1016a09a426a88210e56211401f850917261f6c1bd82f10502288c31789c10c160b2c3fa808f13b90516002804d10d21cac422803f04d214240b540b5800a21bc2ff80b7009a00fc1348509016a337412d40b5800a02d205bc0b7000a00fc134850906f60a344df40b7800a09a4026872b108a00fc284886f0bfe341a026c0050ebe00fc026886910421cac42280b7028a2e4c3ed41458f420bc4422872b10421434436810106f60df40aa816102ae251c458825504b218b431885f90c161894165803510d6023c1cf40b790d22084395884503760dec1be869d04f6333205acb1b10d1013645e8005800a01343f0803f10a2209c39b8b92800b051405a803f009a00141348509039a067416d841706f60df403680b708da17e451d8400839b051405a803f04d205b628482db082e0df42368cfc828b269405a40b780da18b4586825902d902d601f804d033a09a43f2864308710016134850905be00142718834800b09a416f8613082e06742848a47155620d416d8145000a18b431885f90c0e182416b82d5036e04e40e98375009e1b8437684f7016e0f642ca8cd0800b142400281cd0c5d001616d8aab082e06742fc860705ae0b540db81d303a2141c37b86f50cee055c05a837f000a07ec2fd41cd85b62aac20b819d089e0df40ab8375009e19bc37086f50a0e0f7c1f084f7036e073216fc2df087214242714145828a0e4c55b44e385b6105c227837d08da33b221cc4170e2227343f342df882e199c41687430fce05144498487108211ec50341cd970e02da026c269009a07340ce84e2839b01341348643007e06740e6841705be10e4134819d0f161eac178860d007a25c40618a76887306743d5873f082e027c1bd837d0c1a0b44165816102ae334c0dd85f911f2224216fc73f1056234c06b8a47181a1ffa0e6c28b009905ae0dd8cfd06fa0b242fc8b0c809b00fc026873710a22734446404d82d600fc1348509009a105c1bd81cd10ca1d0c400860b0b5218b20e6c8d305be2002026c16b009a00fc134850910b221943c6837b04f21eb4178817f0e8a211c28b836106c6018c21c803714d601043e581cd0ab22f12432c19d0bfe258412dc62d06f60df412c806d161a05b614a825b02d9216652382df07930ec43c642df92262a020b5c04d04d205ac333888c82d705ac567803482d7211c243866710821d1442e882d0e86035c3d6868b0ab20b7a026c76b0eb61c044e6803f84d214241bb832b06660ce40b5803f0ebe21a43fa87db0792214c3c0831f0616086442c87bf037626fc3df8c49009921664d989a91372245c6468a40879300fc19583390fb61d7c43488210e56211419d833d04d2139c43683c90d1622f43d044e79a2e2bba01fc16b067209a40ce803f09cd20d60ce84e78c861f9201fc19d02d60ccc134803f0c861ffa01fc26902d6067401f84e38c86222a01fc26902d6139c41a84e30c860674195878b10561cfc42c817f09aa0c7c1858c0d043206ec16482d11a3a0af404780a10cba049c574803f050e08e2271c19d0656027c321810110561cfc42c80d705a21eac0dd82f10f922b84271483584d2190c306c4871439139e0b5828b84d20674321876882d705ac134c62306ee00c45f6875e82d70ce4199832b04d205ac3b28737104e214443487e10ff6211c34587a701ae1e1c27387a710a2209c39b850914e621920b5c269106a0ce4195828b0e5620843ed886f0bfe18642c0886d0d161e840da88bd17520b440b582c885170ce4195828b14321f9c4b087b10cce1832145c84706660cac473828b10021a2c5a087ac85170ccc14580350eea2a04489847b0f2a1fdc1788ada8517199c195868b0bfe142430c858d0afa2c2c54084ab05163414489c1b5195a2ea2145c7b706760cf45a7870d0f221fcc145824291cf211c284832b12c22174416874303761a2c3d688658506090a41ac75f0ed60ccc3a989610e9e199c4cf455f8cce1daa134c2691076121c434426986722d0c195826907931d7c422872b104220d41e487a10db611fc43243c9836a035c48982c884d3306c1998b3f14d209a4687832b033a0cf42ff8c2513922a0467484ab1a3a11ec2ff8b0b0a12157c2ec83c90f321b761c88ba88bb32c2c3388b0f0bb1157e29d823b0abe20dc36d80c319b5157e554839d036a06b434887990db6208a134c32b108e09a45a0851796aa1eb2134c19d0a120cf42ff8c251392) (ReplayFast.packedGroup 6 0x9e42ed850910aa1cec4e089470f5222c42ac803d00ca084427d824912b20f5c22d842f09c9286e08287fd03622dfc2e688889413270444449018c1624024c7c73d131d281e25c8caa93d300f464b49df8cce2a224e6c03f10d526ce244803e930b188c4e645ed96fe251a2f5c7a91122220414686e50f1217ac46081ff0ffa073c1b2831f13660bac4658c83018609c452c45eb8f5232cc0d787c7081324e42048d088bd30594506436d86da261222bc2f103ce115c54645ad902a0a343d4829105022154414873d0e7632243f18b9f15de269a236c32b11222dd42f585ed0c6e224c636889106562dd42e8850109222154414873d0e7611b423780c301820efc3f18063150e0cdc19a8065060e0f5c3c483a9096a222461f861c892f16742d683f10bd22dd21dcc449091200fc094c63d1129041642a88290117181419682c105ae0c04094837d0c32186c0458497020a0ee24eec2c1025228ac0e282ca93b721ac4eac4890ecd273644080310be1272e607889086a30c6c1a881228a231884245883d0aea227c22c8bc311110fde2c48bd10c3218742f386030a220fda4e0c483091621ac5c2883c934f2314444497186f607fc102812d04c233924a3c889128e212c43549479536309442a88290e7612e430e858d127b0f34362484b911232cc16482d11752212c4db492981521ff2493c48910d612342478881115a20f2489c48910d6244c064848f107a202e1d4880a92271224435848f181220f2483c4c317c91ace574837d0d660dea3ecc7d916cd23e60d7884e91eb024466542db9a3a0b6a427c58913691f660da88190fb2271442748e7807a154410948dd85762a642bfc6050576257c612861907fe2dea222c61d0b1e186c3008a9b037a06b43488093190d09562bf8255032e1b12221c4a114350b5625a8a54840717f41ce844508862cc41cc820281770b6416a8137017515a612f800f13860c043168569032a0214351408384be003c1a085cb0846270c31680830326295a46cc4fd061618d431e82708ddb2d4403088bd066e1bb245ecbd11536018447e8bd313d12196145830e90931334424845c90bb073c37e4859913e223a41ac8350f69214622c83a50399212604784cd113e18e44478459072e2334610880303761f346088056908f0d0449e48458c162db241ac5a3165120c60d381bb1256085a3ecc8c10fd51ef642787768ebb18042be86168d9f1adc36745c98666078a274c057068b15d44b341e38bfe290c316837b139217744ed404f8eb61d5c00d874d01ae013a05bc0b70ebd013e3a6804f06ee0be43ad8757039e113c3ae81e314121d420fdc74f0b921d2a0f1c01b06f6288c0fd84e8809f1d3400d804f0ece078c1a28752809f0ddc3a6875b0eae14ec3de8beb0eba0cac1bd81fb009e0b223dec37705f21d6c3ab81cf0eba0b8c3a8475d80361a6e19c8b92868b0ddc17c874d039e075c3a882e30eae1d6c00d80d70e960cac52389a683c71d6c3ab854913bd013e3aa82bd0bf21d6c00d862d04c6078c34d8bc7009d04d61a28301026a18ba37bc5e30bce171420946f589b6317a376ca9b06f60df40ab8bd286a30c6c366822106a11b960b283808dc31d8c3ab8701138a1a4c3a787530dc226dc25a899e8dc31c043ab86930ea627143a78c250eb60b2416581b5037a06b437086030dca22e43488c788dcb024c4cf46e198b2241432e46938576181424188c1119a28d40de81ad0d251b5647a8cef1299097e1a182ff04be18b234ec5dd13e51a2e1f383ef0b71199e0f3897c8c4b17fc3468a9b0dca1862306c02110911826240880e8bf70a0c53c45f1891a1d9a2d4cbdd0ff108d630282ff02520dec30c8253046a22c219fc33f027304e437f459983122d8c0184595866e2d12065c37d01961bfa27bc4f703722f922c8c559038e0ea44704571851611ca2afcbc308bd145e0e1820e81730c7c1b280b88a0f1b143018bf289ef235427b43f787ee198227bc2cb012202d2271c1bb1841130e0de8c18824b049403a812089572cbc550859b0f9111b6280847288730ae415d87ce882f2c844ea859b11150e861d0861c88231ff439e84110f8d0f6625289b6874f0d94171439f8ff20cb43ef4375865a1f9a138c57104e2134a16fcb970f950b6e0cb88b8855b2a5c269428b8942241a12dc5051396241a12ac4b70b221872121c58d0c39074e2c0852c833b12dc5fa41978c0631020b6cc6f02d71494387411781f204940908041083501361958c82807f00140ce8b5f02d6013408b885d105a1d0c3d680d7022e00fc3e5819d000a065c3a2804d0f5a1d0c42e884704d214243c6816d09c632d468387e71382182c40089e1055905b63c6874506660fac400403f809a045c3d6828306f609a402681170f5a0a0c3a1882d10ba142401f41178cce013408b81d302da045c2ff8b0b150212dc25585ff033a001429482690a12341c38e862d15ee27220e9c76f0f221ef43ca88d9150105b63338333022e02dc00285ff033a14a423d8b0b03a628643f687f7018618640b68ae71501074e4e48a81095612dc19c832b0bfe06743ae87d9161614a4061851b05d6073c0b68b6b07261504414416d8ac6292a08bc005009a24a40d785f0809b211c05b800504d2013408b87cb1a1e0a9c01e8255124e1f9c0e78bfe822f045c2ff804d0cce)) (q (ReplayFast.packedGroup 6 0x2154414873b01521e2431c88950d36035c3f183b98f521a0c54442f981a62204321889116fe305444440cd8ffa033406988810c72190c44a83e511210336066889501a618e4440412990d6034c1dc8880819b0ccc30582bb10521cec466856911810136069888110521cec06688150252224c31c8643112a22442d6846d05f21e244ea886b0252224c066881501a622043218891099a0c7c66484dd15e61f1c1f8804d113911b6094889301a622044ea886b0c86222417c8789112230543e380a90a2223da17cc1291126033440a80d31102190c4488639112a1d9c42a88290e76057c493837d1606139c44441298252033417c81f90ece034c440885510521cec23688910b921e244d388890c7a225404b877d05a117262e489a7111117264e287c7125211b444880cd0b922052236c9d510d6034c440876708da025c5f4878888db0b2c2fc8a1f12e5033649e889108da224c4ea886b025203343d482ed0fc61d9c45f80970f12272c3e385eb1251272e069888108da24f444888930b1227243208894927b034c32488809227224c0fac84b0f5103363b380d311022154414873b03ea224c2368815051a18e444a80d716721e243fe80a90f8e06bc66c80cd05a111b60698647110107d642a88290e7623e45e887c70bd61ff405487891536018449e41298ece2154414873b08da224c0948b7f1112173c2c081bd035a1864301860111ea14b430e83fb117104a606988810ece04a4489888882532244236889301a622040fa85ff025107d60fa87fd08da224c3b3885510521cec4e5858f0f8e02a43c48a09812e15f42c688f505960b4415e81bd1172276e2568c86939711b430c8892934f1d9c0698913110107d6236889313b607d444885eb8ece0aec30282cb012e112406988551052186430d8bd10b0e2dea0fac1f5102a11b444985c981a6220409488290b9111b60fa881501a62204414873b0c72190c44a889108da16b63fe82bb119a2304199860b113a15a2236c9db03ea205406988810c86224431c8895099a1d9c42a88290e7611b43e38cc9111202a43c4815f0a1a2c0c273c33d09cd11b64ed81f5102a034c4408643112218e444a876710aa20a439d82330512227434d838106561f8c0af8789063e23b4640830b172a0b8a183c333138107d606988810363192432388930c8222544e5897281a716b43d4848d0ece034c2528307112214240fa881500620a340d887fd12be00b444985eb0fc506c618388910b5a1ea40fa88150bd21e2423681b083eb0c1c44885ad0f52034c252885510521cec0fa889311f218744af8bd10c361f1c2c387fd0c0602a436283cd0f1107d650488890b5a1ea406988290e7607d43f182b9117e236c16487c7034e16c431d889501061ff44d383851439269e19188a5049e02a4206878907e2027c4d340838c16020a50ec5ad0f5207d43f182b911b61f1c191898e83eb282444485ad0f5212343b380d3143a1f1c4fe87fd0fe207d250ec8290e7a1cec119863b0646225450d87fd0576182c16482cb034e15a4047832b143a2896177838f04f21ab405f80df144a0b8250ec3230b620e340be8187146e093a50dc3230b7626a45b14a09860e22442d687a9091a1d9c39e8169036a2eb460a889305921f8c3e382bb0ffa0c744d48a0916c616ea504c5ad0f520c1c5d687e302d2224c24687670a1220542f580308b5b16b463649c18c1615a22d6ca091126034c26d8789138220541838891091a1d9c37285ad03e92706504889301a6131426b83f1143622242468767060e2244414873d0e760bcc60a87c706460a8c2d1863b138222543fe82bb0c160b2416581a70ad2091c195822316c60e3a50dca091126034c2858c6c94132dfc183889101a61294603888893830a8c50e88a4934f131443541699122160429487a9196626d2069c0d3090605a24c2c17d12f70bcc56e49478646246a1b6c2f10e7a00dc1b648e3807a0bcc10b483189861b12069c0d318d917c63028a1e81a7034c288cc950ff9034e2f885110f8e023c06988bf0fc5034e544808f060e142439e8aeb0f520bc40f383a700620d3c4a880bf01a61dfc5c84517869e0c2a288c0a90f12023c28b8893063a144228bc4b5190d0c1e42a88290e760c1c40a89730a2e1ea40da86451126271451f87c70f12230449446d581ea25ea28bc5170fc60c1c40a82b912e6176c245848d107a1d9c164803d0ab20bcc41845178be2145c2ac88e28a2f0c1c40a82ed05622a2c01e88e2849b0c5c1a7824c892f079c28b442f85760c0a183c3770a1226141838894882322c442b865a860f10bc3f1848d08fa120c3b3887710d6030c6448473060e023c05288cd05161b543fe430788fa21dc21787e3091a1d9c64487a908da1f1c061885510521cec18387890dca0594592827d065622cc19887fd1a06224c4e08946860f11f443b842f0fc6120c435848d0ece32243d4846d0f8e122c41e88290e7625d4183889308221a4c504446d890621ac14181af19b2236c37282d10a1e26dc3c4808f12ea224a217c42f06ee14244c2442f912a18dc241886b173e0ae439e889314361e243728b25085e235c4d3442f91261e2423e8877066a0cac246876705720b4c2ed87c7092e11b427289c1085e251c3d48a1d83822a22272c08f059510be3e3848b107a224c3c4848d0ece) (ReplayFast.packedGroup 6 0x2fb458f88870c6e219c5f6888709121d8c08287c30512227468e8381025a05843fc839f119a23044fe832f014206ac3d289e7038b019454641618e660a241c0889d025a219c244884d17da058437b85750f0a0c7c2f7416185120e0444e812d013e26940b088cd069a171459e410590ce2fb444384890ec616643d281c505e210243c2809f119a1fe4664831d18c20d9418684e1020a096a0e2c733104a21343ef89a50f0a330c3fc839f119a0084460401f803e07122ccc733104a21342d087df0b322ac419b83350ad224fa2d0c1f910ce2fb444384890ec6112c06185a10ff2233404f84090f0916861b283b88b331f7c1cf8ab08ad322cc1e68ccc826f075c15c82d9156204dc4f98c2b04ae01ac36f42af855e29aa2aec22501ba2c8a2a8c7ff0aa2205a2adc48d0ed115462a78575126214a40cf81a3034a07d4185852f06a60e141c18ad3041e083401d80508a9f2d7c445454d8f92151e4dc8008800f001c5b94545800e289229dc00714350d4600383508a47001c2cc4117800e045a290c00716310fb600383ec8a37001c61b4511800e329a1f5c00707d51416003854486e3001c1b844fb800e2d8a273c00716a50d9e003836689a7001c3bf4471800e1b32236c0070d61118e00386ac8533001c14c4445800e16ea06dc00701b510c600385a080f7001c03d42a1800e0a8220dc00708350d4e0038352883f001c4624063800e018a205c4b90c3902d651588bf0e5a06e404980b48613006418441118fa21dcc08887e487cb309447a89c5136e186c30e82c9002a180c0d68c7e8013001c004412f8a7604ba138c53b04e100fe5db803e8783239c01f43bf985a00fa1ddc6c1007d07a60f4803e877314ec68143898a7633c21b8c9d9007d0db650a803e86cf22ac01f42eb939e00fa15bcc31007d0ab64b1803e83e707cc01f41ed83da00fa101c3bb007d07de2e9803e83eb148c01f41ef83de00fa0d8c54f007d05a62a8803e8257153401f41298a7613ea082c53b09a503ee29d81f6819b151c01f40ab8a4200fa054c53b0781016e29d838880b314ec2ae40518a76156a012c53b077d008e203840b08b100860e286ff003f04ac1be401581322e62003c025000e00840828025000e008407d8051019a1d140118025003e1c7c3938015000e008415c8059122a016c0fc82cb0d36023c35e80e114e205fc39886c908fe0be4391892f0e71016e02c802305720b4c17a84e50c19016601182b9003e00840c584e501c1014606687450046016c02c8051004a007c00380210da611ec24184890e621cd4381847109d613f43a48a4312020ce4527871b1216062c17980e10e16023c0558957144e06bc32487390e1e1d0428d89c7015103360128007004204a4369847b09061cc439a847109fa1d2406686470e3504a6012802102521c8c23f8996825304a44568739025221242668023000e319c39881b102d2244448084670b9506c6266834482d31884011871f0e4e005400383190d362452094c025000e0084082c6e908fa265a011c1b1004503ee23a8980804703ec17d871300b601640118021020a188c0b44105800e1af4389802503ea1cd409486d309121c0c23d81050e6104a600386bd025207d439a8025109229c4391847f0e6107d6389802503ea284423e873083eb1424003894e825304a438d81b198ce1c4c0038c5505de2602094cc67000e26040118713004203ec1bb82fb00b60164094816986e20baa094c05100b601643a28c670e6203ec389847b122e04a4546870a8253181423f8723119a234c30d808f0e721294231410589fa27aa07dc71300b6016402880250042293c23a800713020084011894d0e92001c175834f122a0b9c00f871f0e4e005401882f1019a1c2c06b86c902fe261a069c1a715a9033600389b30da500fe0698881007e06c440a404d8bfe2f9a01fc9730a520334449803f03ea04a441e80cd112603ec3fe86050576013442a873b020a1f8c30c8c890afa21dc46081ad040504a602680d31102033444980fb0ffa1814094803d020a1f8c62b83c11232287c4484129807e14a40668912807f14a415687c7019a224c07d87fd009a0324435803f112a04143f182b70f5204a40b442b781a6220402682f106da1a3c4ef40fb81f6034c440804d01920adc44a866d13990ade15b80d30c7a2202094c0cd1126212c094432992e20e0215bc891019a224c15b87c706ee311c069804d01f60404064873b0b1222741c085e30bce04b41328412856f02a407dc78901f61f8c15b8973019a224c42a88290e760be66128a9b117e28ac04e8093088a06b425d88b881f70ddc06680fb065201341dc8789056f03342f6889281f703ec3e382ad96fe033444989c5111103ee3c480cd11260134069888110521cf407d898f0656139c26582f906ce062421889ba81f71e240668377009a034c440873d056e11b427382ad112a19341f283390fc626a454b830d083e0fc407d84bf10be018a156c0d3110211b4066889310aa20a439d863d11221bb43f189a9055a1412273c46d009a0324069888110d600fc44a847b11b221da236c32b019a224c069888110aa20a439d83e50c7a0d9444886ed0fc50f96066889310520be215bc0cd112620a415b832b0c660be215bc2b707e208a443242f983c62252066c0cd05f21f1c02680d31102))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92601b8a8c81f700843fc860505321d8c42688250e6603ec17887df073e277207dc0210c260ddc32980210ff2181414c87630c3215d417e83770846213441282a70b7604042e9857f10fe16dc2aa803711c2083c124803101f60eb2124c3e90086092207dc555054e14e45c0843d0a3e17dc546827501f515fe404857e8ba7156461c45bb80421fe430282990ec618642ba82fd0846171c43f82bb0b75171e15385b70aaa147401b88e1041e2564124ca01049116ee3fc80210f0a2a6c302861b0c320ffc4268825184a1b143c288250e660b2c164809309850bf617e842285330a645ae887f0202008442688250b4a23743fc45a59986108a1f2c5810912173c0de81ad0a5a23d41f283fb0d69166e0ca842e8533122443380210f0a025c3998825109a10b443f802101920a64643442d812e0b2c2fc8a090c310fd61fa83a30d9e10b22b4c52d0a5e1874030872d002612e44d5449b84e218d2225c187191d108e3e18021138a2da21bfc26103f90d461328514853312942e9423f8532118c11e80f506a104a6140833506fd037e19c837c8043221401080df025208fc26288110846188418c87f905761a1c165442390222c5c2ed83ef07ce2d742dc40c78406031a206c51d1729101e4b78ac28347068c171423f8252221401080df047d0db62038458847f1f0c408823f072e0db42d9887f162e06ec2c2853086db08fc3e1851d072e278c43f423f88b2112c4b7412981be22140108811025225bc191891b177a21fa11cc36d0f760b8a10cc3470b8e28e437e41299022191409487a50546243c20685a3157e1e1432281290f4a1fe430585a306460aec1518a9f11821d8c0d382470432088c27d89a306560bfa094c129047214741918129047221fc0da88c10ff208a411f851712ae1f7a11fc883025218ec4438239157e1e1404b87630a761f7c4e380aa84730c8c4b78620825315d42d88b2b10fd037e010888501be04a2118ccc70f0904a63d282311106328411c87c3166e0e04195812d02520b240da887f0a3a16c43998825109a25bc02b8aed0ff21e14589856882530aec3fc831d13722a5c185896f00ae33242ba823f10fe04a42974239835e227466c88db020a0b441028261025a0af415f80690016279a118c2310b5616942cd887f0fe6126a118c7a50e66209442682390846035c11844238bb62c7a11cc5db0f862c7c0d783770c4600c44fe87630ff22eac37a878481bf0ddc010888501be08e43e184230f0a136c31b80310b7621fc2e9c89f124116ee26d84e2884b1c5c5d3442386ee108c01886230849126e4b78c208897149437444258c6e221a211c763012e08e43e18921174e126443f42398b560a9c11c805712de103645282fd83821ba211cc2390f0a176c3fc8b1d06ee00c454f8762847316ac55f4231957e1e1206fc021110a0dc406f888306ee194411887c3157e1e1468b8239063a1fe415d88cd1182003c049833f05fa0cbc20f89fe85fb0cfc0078d1706f60df4140810305fa279a19fc33104bb055c1be4239957e18844b782390ff208a446587df1456069c0d042398c4225bc4418abf0f0a345c3998825109a2334460800f0126147443f850d06620cbc4ff4231910630545b4411584ba08e206fc8830e66209442685750c3e037c3e18c150512227443f83810bc6179c096859f0b5e16fc132806f07e2124447e8425113e20e206fc5750b62259c43f4095806e039a010c867110a0084408890f162e037c11882bb0c1627f43e18323012a1f7c19f82cd011e026c04f87630f0a26f42a2832b070a10c452080410c3e045408f433f836a2da20e8c5c3170102564fe8b070c161ccc4128b83084621141a0890103a2170419f8095144e294a04ac2bb0142027c04a86a309360c12118c8850042243c06f8811162e219c3fc88a10ec608c4206844b08a61fc43ef89c7170214cc43f440d92ae1f7c177834f0a761f0c57d810484631d8c0da81af10fe1f0c29d87df138e2e02094c1a7036a21fc2d88cc9049e10341184105850a32fa06fc8670f4a2ad4442802110222c5c487886705e604142e185bb0fbe21143fc83190252037c1c684d3089627a454940df90220bcc06f803706a60e3c0be89a50f0904a62e187df108a1fe415c81cf025228f206fc81105e608340d38957011e027c3c289bd071e037c2e4c32b18e116ee0108811110a243c58b810505e6219c2dd887308822f2c41c803d0f76171410a855710fe305467587c30a761fe22e2c2f3070a0ba426945bb85e61fc43fc898315bd0f062e18844820b20445c0887f020a073c0f781ed0fbe13ec21186fd0ff20cac18c89a3182a1f0a082c81105e6219c08287df0b5a0f0454945ad857227822d0c38f061a03d4269410585e60b9c061844a804304140108a528b330bc41b64409870206bc4b8402190ce04144428bed163e30543e184090f0a0c9c6618020881312243b18ba5134a121c0d381b50fbe20e43d2816185e207bc1e0402197da221c24487630ff2233446988c1011e027c3d2802108121e12082c88510ce2fb458f888709121d8c082887f182a1f0c0b087f9119a234c460808f013e1e943c28327081200863998825109a1f7c1cf802089c302fc031440985e2314c546852100a62e220b0c88517da221c18e81610fbe096e09788ca82c3269449f410590ce) (ReplayFast.packedGroup 6 0xbe44218107042e226217cc6190bf2180430182cb0a5a024c1cc4217836a1ebc44d82330f9a20bc3a382170eda122404b8871059616442fc888f0dbe186210bc7cd054e15644178747019200f417c87e905e2085c2db81a70cde223a17cca9b0f9a07e44178747134a22fc5158871013a024c2c8888f035a30942f682f88e17332428184228d4712343b6422d845a2c8a328c55908660f5a291ca6d0186148c21045f58c863402009c01300220b420a2cd1d02890fd62118c2085ff14c41fa85e6840b13c42768aa70b061942014c28f00520812129c4c30d6217cc2f7419585760bfc1bd837d1182233447a8253032a1ac4007865c8bd723344e088c08acb15642f54477865a007a1fbc3f706f50f560c1806281df01942fa40ed81da03bc360418d86622e720bcc179031a018a065c339019504ce21983d4810b003c0d486a30aca10bc17f8133010a11da044c4c3057e17f404482ca86df18341b788d5120a1b02324c3ff0ac61922381c51f0da5049607c81248def030c177818b01ce00e42188a0a8ddb227c28e84cb097e31a22e3c851001104ae101846f0256171a374c4cd08b91b86258850787461adc30643f7870204b42c485e307ee099436243b18762141a1cfc3b1073d0bf61d882fc803f0ec400f42f987620be22bfc3b10afd0f961d883e4885b0ec421641078762041a204c3b1081104de1d881368dbf0ec4504441187621042359c3b10d651b3e1d886ec8d9b0ec44b8408b8762022a1fbc3b107ed02d61d880b486530ec419442db87620b6a12ac3b104a915de1d885768d970ec446e4235876208d2362c3b1117918961d886248d830ec445c45f5876217d2286c3b10a191ac61d88b4a8d5b0ec451146ab87622bba353c3b111611a8e1d88a4c8d370ec4459469187622ee206bc3b101ad09061d882408a930ec42a4468f87623332200c3b108011a1e1d888ae8cf70ec46354677876231da338c3b118b10e661d883988cdf0ec451f466d87622f4a330c3b11775197e1d88bf28cb70ec45f7465387621a9a328c3b11589193e1d88ae88c970ec447e464987622daa323c3b10cc10f8e1d883e28c870ec4338464187621b2a31ec3b10ced18e61d8866e8c3f0ec432f460d87621b122f7c3b10cb517b61d88690869b0ec41a64443888600821e3c4d508dd0ec61d883c68bd710cc1e845c7886613e410180ab128516ee0c580e28b53132c22c449d893a11622d3c89f099612fc684459b89a2166a2d2c42308b9166e26083f0807f1344260803e800f0ddc003425f8c16097a09ac60b02690fb61bb83ec8ad3006c67c414382862f7a225c2f308950abe0c382ae8a47015429145398846214a018c64500611426284864a8a331424327418f8a12063a281c5090ca113fe28486528877142421d44058a121012010c519004106260c48020831b0634010417382e600820bbc177004105e60bc802089f313e401044c18982008225fc4bf0041062e0c58020886b10d401044338866008227ec4ff0041135627e80208997132c01044d189a20082267c63d00411336267802082ff05fc01041838306008225cc4d5004110f6324802088471334010441b8c86008220cc639004110563208020830b061401043d98c8e0082018c6370c8600c21e3c1f50d5506fe45f82c9001e06fa0a9c0f50a0603040a943b1882a106429e434b989221b2134cabf12720d2a08ecbe11135044e292800880630f1c010848d0061042e1d88800806300c4085876b0eda09a449081130e9612640108a5d0eb61c043ab87650a9216a465e8b250dca0cac12b8aef025e0a1c185831d0e9d044e018876d04d22484085876b12ea136c047889f0eca2e9c64e874e821700c408583c707b21db413481130dc21d92089c9210752227c649811308be1294263811d0dae0fc44af8a7d0b510f662468020878f00c401083ad891a1d521cfc83116d5042e0108031091a254c519874a81f703ec299402196ba008207dc9f1078e2ada010c021011e21fc07d810b0f490a5e08080a6804321fc07d87a5052e00840da8533072e116c1ec82c885fb06d451f42a59792233214cc36f18e6028446f4297852e1e1443385a50ff22024010429790ce027c01082758972321a118c2a5052e018a083c5810ad103ee01080fb110608c43c282750ff218140fc84230466213441286190b02161c2bc861b15361b1433d86051182233404e81070b3606fa07dc29901f618fc408429984621e1413a87f901f62044211829905fa0aec43f81c70b4e0b2c04b876305e6171a17ec2750ff208c43c28021109a209439982bb0c0a1864165858d0afa027404988c11536333a14cc887110600846078b6884eb108c07d881105460c5437481c1044a2b341238887196e0082118c423020208c45b4802104ea1d8c080884d104a237213ac42301f620441908101137a13cc49f87f9192a0aec01086050656108c190895f094a0484075830081f703ec2d28274824b049420d812084eb0a643b1802104ea220c07d8423109a209439987850dda33ec3ef4275883e09d200fc2b914560b2c00f82d684eb0a643b1887f05fa0bc413a87de85f328ac0d6800f184a0be433c861d096e0b6a17ec37705321d8c0188423054e03ec17e85d3107209d43ef8365141611fc4394275804203ec0fc884d104a1ccc17c85a50f09)) (q (ReplayFast.packedGroup 6 0xa2c24d414d829a21e461e86d105e205541d183a7034e23043fb414d9a1605343e08c1510e9053611b81ef02aa0bc4124814d07f908de2ed82371a1605541788051007a299c1fe423782aa0bc45468053006e0ff43e086d102aa2a3401b8d0b10ea0bc44bf82b3182a21e20aacd0d02aa1e0c0cf880f10fa0324294800510461cbc0e187f719361f040dd89c50a5e21ec2ba86f483870aec199860b0a9218bc12f86ac82ab067c407837110fa08dc05f86d102061fdc411872f033e0bc434187c102aa0e041be827918960a1c13d833d02121aac43a8555092d05560c881550386023c16582d10bf20afc0dc8c4f05b1070e17880e908ae00dc031410394f6070c08188cc88af0bc4630423785e21b444a8832b06fa055407380e3006e023c46682370fed0ff633386d0846f26241b180628387182c1998b2682ef08dc421824902ee20fc1fe81a70d5e070c0e0883b141e1ee21fec3fd03ce1aba1fec17705e2084c4638050846f05dc41f82370d5d082e2e1820a846f067c4038c57106e170c40e872115fe1fbc34187b904172274144833b067a17941c085e307f201bc2bd869109e905de0fc85db02ee242410586af046e00c442043a388ae0acc5464237833e201c40e8721138a1ee4153868308ae1fbc42182bb066617aa105c1770aaa176c0fc8909040e082c35781a7033e201c39080c9032207043dc82370746210c0028ba70a5e14cc224801107fa1ad415f82c887470bc44fd8837151a11f40c480e8846f32443dc417785e20e8c11b852508da02fc0bb80e6846f0bc40cf88070a6e08dc46380d50d5e20ec0f3849d0f720a9c0e08a0287470bc41d18537806e0acc292c97f0d5d08de1788525046e02fc0bb80e2846f14940cf880705e20324236806303d6083c0d388c70d5e20ec0e08a8d0f72210c00289610a6621041cb82368a4b0bc41d1c3a308da018c0f5820f034e230463087ee8747067c40388c710760bc405f83a3093a1ee435781e70382083a24ec72103762e9c54889e3059214bc3f78013057a021c1fe89790d6a1cd442143a384f20a9c37287b90ef62a444e2837b0fde210419586d4833f00240cf83a285d30d641744417831603a21d1c95505e2171410680370862150a12ac0350ee904260e2825510da042415d83a3112e108c272845c82130e8c44b81c510561cfc58f85b7038a0e8c44b87ff04aa21b420b84230fca042443c845d014e108c22c8a11018624c423981f50a4a13e449d802482130e8c44b81c504aa21b42118bc90ffe1f9412a886d0746225c0e28423093a188420b878b060e11fc240883f0ed2042439985fb111512761d1889704aa21b40e28423093a23cc445449d8aea14da20bc25510da0e8c44b831f11da15d424e84170a6f2fdc183449d838a0e8c44b825510da0c7c47683070466108c1f383ef094616e429b849c89d3108c31044ab891e20fa183c41f11161f2412a886d0746225c0e28423060e13a43ff43078746225c0e2882b0e7e0aec46088cd060e2c7a0e2c41f11160e8c44b825510da07140dd8a910ffe12ac3c58a290de912ae44581c50b9a1f9446b82bf057a2e9c0dd825510561cfc5928109013a025c19586650ed21ae436d89e30a5e21e423f8c26838b0e8c44b87c909562c9419581c50ffe0c742a641c5911612ac59286e504ae1c8c3f2882b0e7e2a7c2a4833f11a61da444c86a7038a1eaa255c25510da0e8c44b83770e461f943c584ab119a023c35b44ab8f920c9c3ff86f509561ce428146b78f920c9c4768bb509550e8e415873f0e4e107c44583a3138a17e430287c905921ffc37c878b096a085c30e43a38e7e20ac393841f1116122c12a86710c361adc25883a3011214ca1d1c01307451d062668b8c8e4f2d7c393473d831205dc031472790561cfc44589c50f9204543c5857f19e517ee62b8a61125d045633781bd035a1c9a084c82b0e7e1eac2fd8a4719b206bc57583cd02120454347425590561cfc39e88970e8205160a282548e831cf44b588990e461f942448769090611ec43c84d513a51cf639a8483163d1cee460818d03561974398867a8e730d946414735889226ca399c8cd174e1ffc18e87c88e630a1c13d85ee8e5b1a3c34d4723883e1f2415c882b0e7e222c23b87ff0e46225c16481ad037a1be43c58727842e0b92391c73f105611dc3ff87c9063a007c195854c8e3f073c38dc0ad14591c5e104821085b319743474003800612043a542378846116a001c7050ef211f416c876f00061e3411b85b70eed08de179818b046e0ae416589c9011e1c5c3b882a3062a0e3c22583528e2f162421e878a846f0ae438287790eea0d0446088cd116a270c11b89c08007000c2c8c0310f15000e064847d0c46000c3c0853907b21ddc19c889d0ee21c5c2c88057068a1e1a38bc77706721c143ba8b510d5a2402001c0c908fa000c1ec877685b30ae438b81d705b227e238bcb810e272eb43c3423f8f161f2411f87fe8e171f643bb462785620e3a16cc2d91982189a36fc97f0d8516de19c801e8b2300c4385439b872e0e6c43884cd17f9102e17681ef18c50e6626c84c718d10be60188502820f184c08342e58c3217e43008603059614b430e840b01260fec1cc86b4820f226c4178747138a1f34083866f042f16342be858115360b941cf4107913620bc3a389b5035a) (ReplayFast.packedGroup 6 0x1f1414f88bf011e0b243f983570b02074c605861c86af04c43da87c912561564471874f091a133a14fc0270b5a1ec2115c29f0f96009c3d882b902621ed43db870d093a0e9c26284db09ae31bc3b888bf012e023c3a7845f07520b243f9808305e6112c01e87b30282018c18c822a853f300401387b105721edc38681538bfe27242be858d05922a04044813d96f21832098c0270f6204c43e5813d0f9a0ce42ff8b330dfe290c23387c0827b04c41bb83a109fe10b43d9813d02621f2c1ab87b90742120c246874f08fa1f041c5810117e21f1401387b10f6e1c3445f8a2b001e069c3f981ad0ab200f433c826d039e084414f846d0a42054a1d0c1310f9604f45f887c507421efc266849b0f8212043a78bfd072e074c26787c889370e2c09887cb06ae1ee426a846f0c6a0ecc10185bd0a790e865f887c502621f2c26787c90b020e821c5c32b004e126c3d8413d8ee21c345f887c502621f2c3db8114826304c4224848917e200143e68419090604c61c580310f9102c6058813109e204f21c5cbf10bb61efc01387b10f6e1c343e284f50a4616e41c587b90946324c3b84549891a1062291c56d09eb009c3d887c5085a1ecc3db870d0dea1dc4251c50d1a2e2d4419b86aa893b0e2c3dc449b8f6e1c3400f447189120012216c0270f621edc386847682db009c3d8847102da10f41ec84150f921f2c3e68ad70b021f1455e899b170105b60b6842c88e305b43df80270f62114445f416d814a117426384d902d910b624187be87e7024c2f6438b874e122c25284230f960d5c1c543a788ba009c63287b086af121c3df848f0e9e122c01387b10f6e1c3426787c9082a1ed436787410ee10b6604188c0858b1804301860c8403002c007820084db0b1465140698bc60fcc2f0402780d2009c2448483093504b628b847104da318a034c069025a1f34013832b069e1ecc15d87b70e1a17aa139c1ef02d20b62096c2730f9204b401887ca8393123421186fa825b04b43df827306ae07243f9802711821ecc3e4843d08fa1f043f883a683931f242ba8b81085a154c1d481c8885b1ee4012847f0f82284424e43fd8fae23021abc06913921f32139c0690f9a009c13987cb17e21f142c088b50f660d5c20587f30a5d0d5e2ff802706ee0b4c3868c4d0b862be409d83570bc6178412b83f380e21a1a139cbf10f7e01a43e687c504e61fcc01388c10f660c64571802706320c2c26b84c50ae631ba139c02704730bb411c40698a9201a2096c4f5004d01a609680690f92009c3db870d0f220fcc3d9863b0f9609cc63785d70ee20186030842c84e701a428e82730f910fce3e4879107e60ff43e585f115290ff631d802687e71f240138c6f0c76124415d87b70e1a1f2c30282cb0c32161c2bc860d11822414639412d804e128c096819f074d04b601387bf025a1ecc31d87cb00d21f241f983e906b61edc3868791085a1dc426c831711962e5417183fd0a4609ca096c7bf07d20f9c0138549025a152e31d87ca825b23043f985b302591526013835b09eb0bb462844a3882a009a216ca9b079a2f4430643a7891a1d3a096c8cd12be023c4d840698c7e009e60080270f6a0b4c3db870d036a234c1d38b2d145e2f6c5d48a0d05922cdc009812d00d22354130864f06990e9e01381b50e1a0e9c21f8027036a2ea422982d0874f0e9c01381b50a520f0c53287c90f6a06d43db870d17520b241688013057a0afc33c82fd01ae1f2c31b87cc874f009c0da870d09120966247843e82d7099412c837a804f2fc43e280270a961efc3a784f5091a12043e083a702d613e425186fa874f12343db870d099a108c3b8842d0f9505ae0b583a68a4b123c2408533037a06b447a83d3856a1aec34b83b7042b14f410a8540874f009c2a587bf0e9e123c3dc848d18de24ec2d4421584c6077a069c59f0de901be47a8569057a275a013c7910a9a1e4427a806f0f8a2e040a682f1074e1f3401385570aaa1ee45e587c8804f01bc3e2879109ea0bc4013803712da1c3a037c79105e21ed429287b9007a01bc0f781690b3232c410a406f8f2214943dc803d0a52053423282f101921ed4169870d015215243e680050892153406985590f92266c2e1843f034e06b4106827907020dec2f2806f0676338432740d38426034c1e9454d83ce1c3a2a4c79105e213d41b286c68a4b1e44288c47f029913d63c884f50f7e09242a544f58f2213d43a7814d0a4a1f2c28887c50bf611fc3dc4511829a11fc3dc87b30c0a0bc415d803d05961864047858102821f2446081a70a2114963c884f50e9e053423e85248a6f0cbc35545258f661ed420c87cd0a4a040c3b845258f6a1ecc3db870d0202070a27ac4f5091a108c15287b28a47123c44f87b889eb1f2c247848d0f721ecc27a87c5158e227a27ac7b7153e1b2a24ec48f0e9d126e23d84870e9e1f0437b87b884e709cc3c84457899a1162210c4c508b109ce5f087c482a3030c508802508e6282c4fd852304e6054454343fd85de1d3c47c876a87470e3c284817885b30bb41ac843109a62912099c55902650ace15385d2851700144d98702849311ec0a64133807a04ca0c4c47d029b0534508814d05e2030c40f40e7846e053406182f113f607ac0f780e70842018c53f8151004a27aa073c0370312039a11bc6db029905561b2830b061a))) (q (q (ReplayFast.packedGroup 6 0x69c0dd81ad037a009c0d084390596024c1e94285913e116422e87e1072e023c29981bb004e14b42ba8057156509f6241848b16ee1c4412fc1b5087d09161228026847305343d1879b01860bac4ae8150844f1f440a687968437181c5ab420588fa2d22100c3930a8106ce246876a83270ae40c981a90591064e15c82c9117e06cc0c94137836a080409b41c790d222344ce8786832709b45cd41358b862efc453829f076e0a1435f86730d3215dc2f085e308560a4a066c1cf019902e619d82c301721d9424c81928173071c01381350e9a02e43aa864514621da20e3c0b90eaa08140e38764840b142c4a341c7826a02e43aa83230a522b640e3857511821d4c1a782dc838f04d42948ad90a5d064e3ac848b067504d605c8755025a1d4c0c98323004e04d45488764826b02e43aa82ed026a1da41588555092e1b5a09ac0b90eaa04b43a98193064a1d2c191802705da0cec3808757026a1db41ad856a832702e43aa812d0ea6112419d87010eae18ec3b681930eca19143b481c7004e04c409a874a838f071c2d882a3128e091c4b782270dad04d615d813504be2e0446082cb0b86086c00781ab01260a7c360858b07a9064e0c980310ed1064e05c8755025a1d4c31d876d0c160cec0fc87010eae2bd45838a9104720cac218862f0c5a01942e08687040904b618c812c8173064c3a9827d0ed202e43b28c15004e013c3b68365063a300a05cc1930ea6013c3b683310e96127c05c433184fa1da40c987530676120c0b2875f070209e414682890e9a009c0e38cc9114a25ba13ec04f0c6e1db20c9c33b03260b0a0c6c657031a19ec14085ee8327064c3a584db083e1d942718027068a2afa0c9c2bb009e1db419d87010eae059413e838106fa0b2c19582570662027404988c10e76064c31b8768832707e419d8165009e1db4380875705221aac31e87650caa2e040c9853f0b7a177c2df863509d6144c25484b30c8109f619d81650e021d5c3a6838106fa09f4198869a8743151c013433f85120e0219dc41907b21db4196c04f0ea908d619f8536805b0b04196837d005a01b411a4217891606ec21f41e3896202120e6c4c109a234220e1c5ff189e0cec0f140b78206070a027c3a10ed200c43b585ff0c3229740e6821707521d9405b84490e0214ac02783c5087d0ea63b28ad90a65085e3b58a5d016e2a04252821708b107360e6876a842f0ea41d5875911d20094245846f09f234220e6c91f07421da44e48a5d039a10841cb8216839b27242c680b708921c043ab81cd0786054c15f82bd042e004c35a42178e021d5c0a982bb0ea6163c0138533042e267a0e6c3a10ed227242c78027054e29742948759004a122c23784f9084e07341d7858f004e15d4380875702a614cc15d81a7042e1d4c127831b0e95073652e87590916009423784f90399109e1cb81cd816e116436b84cb0399108647480a9114615921d0c3a10ed624746078764881b272462685870af20cec19e86c515f22a0424986468743103452e83a10ea60ccc55c43a18bb6188c1bb841f0eca0e84281842087430c741d0442194ba107c3b280b708420a24203c407004d1086274857511e1103648f8a5d0bfe1dac30587530b86176c05b862306ee2ebc013831d0a06101e21184e9029e15d42d183f107d714b41cb8420869b0d042ff82b9060107f61f5802682bb12243b2403385060e040ae8beb06f627f40d7800b14de07f400d834c8017002c141837b04c232fa005cbeb05062dc41c0815d002e17bc33581af0016122c019400b80160b42202c9930ec10f5652d85e0822711bc27c8113080d0aae1558026862b0c5401343a7896a2ec21d0cc15004d0c161918026833306643c68605143e1e1a0ccc787033218ec3c7419987b20e843b983410006182c16081f9091a0f042e586fd12022bd45838845152213b42e08933060a066434f8cd68743067c1b6874a8717122c3bd436d891a0f62097ca9f19a904b6176834f0a2e0b8c097812d081904be28b812f081504fe18a8323100104b64a382a305da0d3c4f6812d155a0e3c09f80fc854b053450887a2853f13b45d941df84ca2cf20e8c26103bd05ce1d4845682db05cc1ea413183a2136c098831f064a0a943f5413183a204c4013829f100e0f6420f883b0c8a20fc1b6858509b62f540b6436d814a12343ac429f86da00c44a581d1053e0e2a1b6c29f03a219141b6838b974223b21b6c4db113d0d5e2468764853f324c0e8c80d03a2191443641d18262009c0e8822b982a21a20e8c80d03a22e0431d887107b21cac410847d04561f6c4cd81dd177e0a162e183b70d7e19cc14289af0bc601c4213863d06921982142c57b0b1613bc5d9860c84570f640cf82c283a3203431d887103a21e8414285e3064a15d431084c909ba31d2098c13104562032096c2ed025a0d3c2d0422b89160f62098c131064a123c4ce87548263122c098416d837614c2098c4db004e0f64476813115e62634409413191da136c1b6841b11da107c2dc409b8b862ae42fc8bbf05ae25dc3184027804e1ec445f80270f6208ac3df89a50ee212243a784870f7204c43da809b02da1e420adc48307b1026e11587bf02621ed4047809f01361dc44c2874e8163056c1a480b0829712840a58404845708ac3e681310f6a152c24e822b0f9a009c3d882b9083e) (ReplayFast.packedGroup 6 0x1e1c0ad87810c06186c25284950bfa0b1c07941418eee1de4382878d068a05040c687750532075a0c6c2dd0832101a0a0c1a10ee61e3420f837102820b7412d82f882831ddc1a2878b03421dcc02f841f0f0e0dc43bc87050eea234c46688c1031a1dbc00781ad0d12197410a88f50e960bc40a683b5007a05042338008868b00c43c641a18f1a16443c687770ef21c142ed84770eea0b74203841913a2017c0ad87810e0a0dc420f87870eee1de423b87750bb60b74203841907160f0c064845f026e0e5c1d28bb50ede14cc61a81a70341017e20f878706e2056c3c0808f119a1dd411b878d00620b74203825b0ee6255c0d387070342017c1a28056880f056c3c0841f0f0e140c20342378eee107c3c383710ef21c1445f82cb05a230943b985f9057a0afc38381b5037a287c26182b50f161aa432f869700da085419583b30a161d2c11b813309dd142e1b8841f0f0e22fc3bc82d1059617e438286190a5606d429244f5939217fc3168a4309261922279c28907ed13be23f877a88031004228c4f70bdd0f8e2ba8056853302dc142c60b066606520cecd1d032e06745e882990c1906fe0c583c482b70dc4241815b0eee06fc3c684491366075e20c878e837f06fc30e86190bf2114416541bf82b61ddc244874b08f611244d9878f09061de438281d7099e1e2c2c485870af234740cb83e30c1a1a54142876f029a1dcc36482b9032206fa142c28d18e60ca20ebc4490a521604238878b0327133c3c7415b82b61e343bc8705028a064c0ad878d050a075c277419389e61dd40c984890e960f140ebc4830315064e27a876f0ee6271c00181d70f16064c3a584850879064e3bc87050192064a27ac78f09061052279c15b10121e32278ca37049513be244874a89db22a434e852e87d312941f4861b1289139e22e84dd811e13220f1c2bb116a18144af81e31181132616888cd035e32ea043c48910e2032449b848d105e00c444d8087011e025c5c2878f111e27143658cba810f00c444d848910e2032449b8087190e0b4425281b510b1021e24680311136032449b848910e2120443e812b105e1d1c376888f010e22fc16585250bf214ac30c40cd8b7a0332223c377057210e453a811086a319c463d82c484b3111c3064251828e1eaa036c37b06fa09440368c1683a30d440e8853e810f309411d89c50a5e14cc16882c90b1a0e4400982bd010e0b6c08a82590cf105760ae886887df0fbc23144c1864e0fc2116c2250011009e1168026846708cc3454131846604c209fc13f004d0ace1598026829f053c01344a98aba009a134c269004d0d2e119834a846308c401341e983d2009a24fc8ef004d127629d8026800f001c013449b8a8a009a24cca17004d125e5768026822f045c01344678cce009a231c527004d116657e802688af3324013405780ae009a222c939004d10b645280268343068401343b98772009a213c97d004d108655f802681bb0374013440f9372009a1f9c6f3004d0fb64d1802687ab118c01343d38d06009a1e2c445004d036e06d80268777292401343b1952e009a1d5c9a9004d0ea64d080268713103c01340418082009a111c223004d08f611e8026845308a401343278b46009a112c225004d0c8e193802685470a8c013422f846608ba125c24b004d010e0218026864316d40134247848e009a127c24f004d0c762ce8026863716ac01342fb8b62009a16ec31d004d07060e08026854f0a9c01342a98552009a160c321004d0a4e18d802684cb13541dd4125899204920eac34f0711051e0a38897021209940ea886c84cb205c132831905f615440ba862083ab04240a3889702b6205a0a3c109102e051c3c581f910561cfc0ea88990a9e0a4c20a41d585821da40848817033e1f940a3878b117e269404781d510d90b060a3878b10561cfc160889716be222c04b8ba705ba054c4e4866f057e16342be89db073d0b760848817091a105444c40ef865603bc1a942c18212205c2468b1684cb0a7c13282c10fca067c2ad42c184ca1ffc0a3878b05821ffc13282dd113211f4423887885bb18ec14f42c1946a225a132c29f04ca1f940cf8769028e1e2c04b83aa84cb1ffc14f81470f16099404780970ed20bcc2dd80ad082a172c44c42658ffe0b041654147853e051c44b82dd07b1051e132886d0752184c28484cd17920c8c0a383ab919a1ffa132c26515390ea614f82650ed20cc62468414864722fc3f242dd84ca156a161ca631391099613282f3053f042440b426584ca042440b819f18ca1f92132c109102e05f413280e8850b0fb40134265807a20fc24584870dd221b2116c32109e505d626d84c509ae0c64004822d07e10176179805d02ea139a110c221004d098e13182650df904e609d813883bb120c2458285037a30940ee861d0a5a2fec66886e083bb120c245848d050a30940de81ad034e17340138137057227d423e85810b1a0a7c33c8153076209b4339808903ba0edc30185f50a790a7e3cc875704022074415803d039e24b2142c2b913ea10fa051c67d014504de15c89f503ae04dc513427d8fa61c44246827d050a1f9c20f87e1138a0a4c3b9869315810a4e4e284b50cde1d74643861d153606b40de83f2850b09f41b884830fb611f4388848b0faa12343a8899d050a2b9428e87e1087e1dcc3c987d30e22)) (q (ReplayFast.packedGroup 6 0x227a045c84300e6123c3b640738fd2004c3d7805b01ce022c43885fb00e5022e3f480130f5e11ec073405b911e01d400987af0fd202cc3b680e700b6200c466808f0b4a022a02dc09500b502ce44780b301a502560dd8a9101a6200c3b68ba7011e0252069c013010e094403a89ef059214bc60a8871057615d42118057100502ce4478013037a06b40648075105e1d1c47a8665056a1afc34b8489091e120449b887110fa0edc0898215040501d603a8937002601d43b6808704a2226c059876d0162223c244880b10e102ce009889b00ea1db404382510162223c244817310e102c641781070b9e000c36581bb197501d644d80130f5e1fa417880e700ea02c44478107000605fc56e80a5011502c600987af00ea14143f440af899a000a04ac7e900261ebc1788c6100d9022e23d887080eb004c3d787e901ce01ce23f884280db1cf407480e3006e138202dc0130f5e1fa41e986bc8027016c001806d00261db40438899011606bc03a888f00e6213c44d40738eda1224438807313fa200a039c0d30dea0c7c2d783f100e6320a03ac05b00261db403a808b810e226424488710006022c447811d0646234c26e8803024a09a2045c003091221c4273848910e214741cc40138536016c036801306ee04740da828d01920be41944013819220bc3a388990062226c20f888f036a14cc61282d1059214bc00982bd057e163416d867880fb1d04001406d80b6000c3f4881b00fa226c018889900da0bbc04589fd020a100c401408b903605f4192819b10060aec045888f036a0b34047849b08620d6402082f681171e7c24b406d8fd2016c001881b00fa226c036881b089204c4192819b10060aec24f88d1111d01f6001861300fa1db40be809510e2022c5fc80af0bb61422057c2ef0006132441787471132078c401824d054202fc4ca4095905e1d1c0a2819d000e2262045c4c9011e1ba203ec003105e1d1c043889911f22f440cd88030576181445a83fd12be161c09e405b80fa226c02d80311131016e3f4807d1136016c4478a31036a005429782d105ba15d404f809710e21db4274849d05f1016e4178747079a01f444d808b10362cdc506805b06561a3c58982611006041416e83b0811701f444d83d908fa123443e876d17020bbc0a8405b80fa226c4178747079a17a459b8a0d06561a3c58982611006041422b82dd155a016c634407d820e0a6a03ac08714622262036ca8310e101960c2800280bf20bc0458cba80b713440a7404d8ed621ec0598800802b234c01a4003883e1e1c026878b182a016c3c6800307b2017a001c9d1083e000c383805f00b61e3400a8773093a1dd415d82cd011e019420f80030e0e2b543c3406582b6117c3c0405b883e000c3838787009a173c3c54015800607cc3b74003809a1e2c20f878700be06643ba80030e96067c3b980150b9a0c5402d83ed031613ec0a0850880b70cac1a983870dfe02b404a401580be000c3a5819f0ee601343c5841f03321dd40fc815b0f020c6431d83d90f1e05d431080090aea01d40fa4003809a1e2c02f841f03321dd43c38003002a06f415c852f0ee61604096878c800701343c5805f083e06643ba806506560d541a7805b0f1e1dcc0018783166617fc1ec878c80cb03cc036807c80b701343c580f300be107c0cc877503f21e1c1bb87790e0a0cac1aa834f06a61e3c3b98065000602c410d8861057203bc37e86ff0f0602b405782ad0ef610a402d85830c96076436040f3809a1e2c20f8c150f0d01f602f804d0f16107c0cc8775062a0c32036c04d0f16017c20f81990eea1e1c036840b05da04b460a82e305460c540f58155074501d6026878b083e1e1c02f83770ef21c140018bcf026901b6064821f0ee61234036878f000615c43c1406d882a017a02dc2190d0e179a026c05f046e0aac079878f03ae0d140e8877503aa1dbc036804d0ee610f420582ed033e0ec43138c63028607ac0c7805b00ea01f465b824f040e17da026c15b0f0203cc3c782b9009a0d12036c05f087a07443ba805f06a601941a7877301e61e3c1a2806d02721c142ff832b0c5a098c20f87870ef219da0eac1d50ee607ce20f871283ab07e402f81d703a21dd40f9825b03a907ce02f81d10eea0d3c11b82ab03ae096c21e8c63071e07cc27d89d084b7017c0ad878105de096c16380a708c10b1e20f8787036a2b5212dc1d7046e07443ba805f069e0ec4079878f068a17fc0ad8781155a0fa461a4237883e1e1c4e2834483af07443ba80f30f1e107c3c3805f06320c544b0878c83a30d143828779083e1e1c079878f03430aec0a94193918218140c6c08906a1025617980948283088456640f38c7e017a036c05f06560d54521878e80bf03cc20f878700da1e3c02f89610f1a305420d878a81e7107c3c3805f0e0a056c10b406d80be107c3c38bf700be107c3c385850f16017c20f87870b1e18dc3c6405f883e1e1c1b887770ef2017c0a08237184a03cc1a88bf918f61a2432086430d321bbc0c68a81136e18741648581036a06b403681dd03a106363828779083e1e1c1a8815b094a063430a848b011210fa0c6c41f0f0e056c3c08bd50a5903ce20f87870282309402f815b0ef203cc0c6852d0c3a0fec323418d80be0504079841f0f0e30940ad87790b0216343c586471502064a079c237083e) (ReplayFast.packedGroup 6 0x186c1ff804f067a193c30f819909ee1b6437383810336057c25e404f8bfe186c1be84f514260564200403f83862d9442b86b10c9e0df2017c8210e560ddc437802f0f42075420d829f007e01c40278005023616dc3ed411b829a082c5c04071807e0ddc43781d508360a7c115803f10de075420d837706960a7c0ca87f51702170c1c0815f000614e42f1831f135900fe0eb8003032a1fd443782dd03aa00fc43481cd023500fe1bb886f03aa106c14f803f10421cac294800502be025c1c0807103c507662f981e283af065465c41d590de045e311837705f102ce246804e807f21bc1bb803f03aa00140eb803f03aa0014434886f0c462084395837705f226fc14880b30006025c0f140b390de06543fa802f0f420754002886903b202cc395882104f2077c14882dd09322cd408b808f03c71acc47a84c305a1077e16e83ee83b307540028279032a1fd4437859b0a7210b404b8bd883af0d2c246841a83ab09e401787a110de06543fa837703aa00c41a541d58c46115c492842d05f2166a01fc86f0c460ddc17c886f032a1fd41bb841b053e179c2f285750b862e044348c1505ba00fc310402f883e1cac410862301ae21a40da800510de06543fa8377006204241468c15091e28bc015802f05f214e41f182fe832b0a2c199860b10421cac0ca419b87b60f842c9419988a210420bac48d02ea12242478481033203720bac489091a120424780dd06ee07542c0829f033605d421f419b8476066a0eac48d091e12240ea8109143e0f942fc81130e55075630c85ff03a3133c009419b8e5604ac39741758bb606d40dd84890902123c06e81990b1a15f429588f503361e8c46187090256241c1cf8525058a0ae40ba419b91ea15f42c68575091e037421985db035a06f40da81bb091212040cc82a70ab217dc26785bd002617fc0e180cb0c5a2a04315833d0ad2124c29f85d883330e44410882303a620ac0958433138a14cc0da8799054e1564642896919a105fe3018a1f083e05fa0c7c2610bdd061626a801282ff05fc3fd86030c32162454d8c1c82ff0aec302817596f2186a0a1c0a514c6067c3f080b50286000a05aca630e6e209c05a4143862e22d43fd40a5833e1f8405282f306ee050c41d848b121a10f444588bf1392023c2c485bb0b920fb20a1c19f0fc2029415c82f3010e222c15889e10ba5021e01e819f0fc2188c1798087028613ec515829d11c9050e0cf87e105720bcc2728adc814b0bcc0098415028605f42418869014a05ce56e81548287105431d888d0006050c0adca350ff5050e20a814302ab122c41d4143800610540cf87e10c76223431f888b05720bcc0aa808f15ba112c1c684fb05920b5411081a70711021e0cf87e102d200f41798155011e004c1e087fb130a03a40018087013e22340a1886882ab067c45f87e082a300f417982b10ab21b7a072c71b01c9050e0ba845c8283271c1b8413d899a118209cc869090610f40834127824e000a042c0850263027c13a40858e7e20ac11f82bb119a23044af88b5032e12dc042412d83fa1fea092c4c70005021e0c5817d010d047615c82d9119903762468999024a037425f83f1019223a408e8013078e0094055411d823a210454781258d5e23fc06e8c9913310476246899901ba108c20f8b8a81bb047440380dd01921e74474411d93321234198801306da210408e85ff1076287c21e883e81bb123406488e909aa004c2758999023a20ec26580dd1082008c58087ef09c6015a06ec48d019223a426a801309fa13ac5b787ef00122664246811d107625841f3822501ba000c07e83130656284a08ec4cb13c9044e03982ca801b122424686470c1a057c04b8be50596034400688d4819f123c24684890fea1fec2d387ee80df12241bb829f00de123c06785810b9e287c0e98bd119a218740de860307f6141a067c48f11ea12243a1882d100210fc4668b15019e094c197837c80df0ddc14f80dd0006057c0c88097070222fc1658281051a17e415f82d1143e06f43a1882d00de19940fa85410d7e123c24083b6820f204c238886880ef0bbc03b40f38212225c062886c81e31c2c3cb40ef8a5222dc30b84a512cd039e0cf87e681a707a400440b383820022058c17f0005025643180028117077c09d8068810f28cc0014075971a000a02dc0a50005009e16080028027009c3b6848900260ae4165887100b601d4013876d011e025c0018bb504d1016e013876d010e226414d805b0162226a03ac29b0b9a004a039c08f012e1ba4001405b8d46009e01387af1322004a013c29b00e6226c02d81f9020e000c01388430736074c128843d00ea206a013c05b002601cc44d8107000605fc0fc803d004e09442ac82b9059222fc46b81a7011e0a9c38b402780e6226c08380030bb6173c32681bb004d01d6009882f0e8e041c2e6847701e101ce02d8b1f16c2223c02d86bd00e60f6440d4073802620bc3a384771006128c2e6805f81ba000a02dc05b0535009e1798013004e0cac37e81cf07521af202dc05b1136004c15c88d705f20bcc00982b905460b2c04782c9034e256c01e80e50e3e083202dc29b020e000c2418871014a016c40d82f302fa2b744ad405b80b60a6c009810700be000a02dc9c50535004e02d80130f5e1fa40c486a280b7022c039876d00b601d424488710846)))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc411821b0b6e1f7210dc47d10461cbc0a680d70f45085610d885a83b3077c02d818303b20854310421b80ce112423281c7104e1cdc06b87a7029a16dc3f0420780ce112410387fb06662c940e3420780ce11241e1820704360ccc592821884371c5412f8794840f0624103421983be01d2103c20700ea286459242079432081a10ac4790385084e0ef86210636070a103cb2503bd080e1d7812683ff29bc3f041fd8ed607de247884083cf122419640d582d6059c03140bf85e224540f380d5017e0b9a0fac8170836206206ac91503ce0bc425780d5100e00f4109855903ea205a06ac3c3122a079c17884af1292035426f8965042507d648a851f182a204a05fc0bf01aa119a03dc1e7007a109c10680bf185e01ec17041238082048a0d2c311061a09bc51081f5034a08ba0fac3f3062107ce091823d061d060e092845c807f016c01f411f8216047c138830a823f042c009402380462e2a050c1e90c41020605082d08077060c01d843500820202080c0f902b212a448a404582020112001c11f0005048e09180028243048400141e98646000a0c1c1830005078e25c800282df05bc001417182e2000a020c0410005046608c800283030604001417b82f6000a0bec17d0005077e26d800283b30c7c00141d7862e000a0eac3250005010e02180028393136400140f981f2000a07bc0f7000503d607a80028387188c28141b98c4614220c7c6230a3105fe311864c802718d40094175882a004a0b6c369002505ae1af801282cf0d74009415f86d6004a0abc501002504f60fb8012825b0d54009411386b6004a087c633002504362e8801282170d9400941098c7e004a07ec6370025037631d801281a300340ab40cf85de08e2036c2f100d9032e1c88506817b17fc31640a785de0ba2039c305182501be24780dc80cf11c4002405393660012027c0051019012e336865a809305b4001403f827a000a006c41f0912001401f8003001a01240dd848d099a1092024c48d0092176c5ad800d009609ec1438049083622342ed88270e6e1224027404b86f601244138737001a13dc2ed87370702059c3278b5a8093003444582890092209c39b803f00061224002804b07ee2232025c4cd0ff60c7c0048621004608cc4288b8a8093209c39b800d00921234244854900ce2232006c48d0912001402580530019012e24480050192004c025806f003a05d43a1882d050901be01f8003009605d4029810a80d7042c001404b807e000c09688270e6e01261428012807f122400280c9012e0124035806f0026032c247848d0902037401f85db009500fe39b882700a622340af803f070101be0358489000a014c246800c80d71224002806b020203240e4406b8092209c39b815f012e1224446848d00ce004c1be838105a223d419e81b9031d019e4138737099e13cc445404982be0e0404b8ba7090212340ba815f012e122400280490212106c3a1882d001a004c06b80cb05960df415e82bf04ae0cf4353806b05a203440de8308809312340af809709120014029800d0092004a029c489000a032400e403f8026057c1be833d007e2a7c12b86a700ce01ac04b88f501a2043c08680bd095a24d2025c5a7003a012c25f845d014e07f400488cd00de1fea025c3070b4e00742e38449099a132c00183f102be012444688270e6e17fc20680aa809305d4416874303b1003624780dd0b4e123c24080dd00962234413873710ea133c00680490c31003626a8473015a0c1c0bf85790b0e01cc0068c86809711240ba882d0e8621ec1e382650766133c44b804b0a7a23d421f816b0bba130c3588380809705d43a1882d112e14bc0da81ad037a14f42a088f502d615a42ca8252809317e4089401d81fa152402984c501fa033c18d83070aea004c0e1852f19a2012400e8bbf06e1012647a84c30d66012c02482528387014c26280fd019e0c6c18382fb03861b0c09680130c160ccc0e6cab903e9070e26286fa819f108402b80ce81fb014c3ab8701098a02e43a880fd05f60c6c3b2876908ee128c0fd40fd81721d443ab870100ae11dc3a940538386014c07e80cf80062a7c12a80ce81fb1c043ab8753017211dc3a8405383860b740a783f1064e015c274800302ca08a419382dd07020df413c832b09e20c3c02980fc829f135c0a741c38842111426041af800a12240ca833a833710640094199813a024c36040198032006c5168710822b04540094195890600120c7cc430e610566149800282af0a0c204403785060fda017c28d035e0e042478409148e07fc68b8157079a063a002c41f10d20014395821706ee00bc14f800510d2106c4e2886e805f21a460a800590d200bc0028003195200da08ac221131500de3d088d30fe9001601787a106ee00dc14f828d000a004c08a86e5083104561bb8037053e00bc3d0886917c221ba01bc02f0f4221a401b800310421cac0da866f10de10fc245841a80e30b4413582c8806f00bc3d0886911a632e2017c869005e1d7c002801310421cac1bb8071053e00dc3ed84770fea32a4410872b00060454018886e80e321a4017875f000a004c03880370fb501c6410872b08ee128c08d403785e22a34029803708ce1b4a017c02f00e1046e65c800280e321bc0028549002500be0ba8868800b00bc381886902ea0012027c5ff0c32) (ReplayFast.packedGroup 6 0x384060846d0b5a08420c3c44900ba22340b1c8270e6e13ca0a7c07d00e9047e002811f029704244454145991e035208fc05d111a176c47c81430f4d01d6434806980ba223400288270e6e0512002c069001a1d94002819500ea01744468c1d158e1fea081c0750ec903ae0bd816f00c6056408a40c582160ec2034c10300d2117460e8c950ff501a64098069030205c4031838d183a047c3fd406982060014034805b06ad01a602e888d000a204c0348c1d0ff6031425281b90556009c0938121008203ac1a687e108620e3c1778356824703e41f8411f8206009c09281c9023223041f881a704460912034c11f00d202ca08fc8130212009c00280690ff60d5c02e888d0c0a0aec44588270e6e02943d386190b0e15e41648bf9001e06a41b740ff814a1d92001c1270006049407f406980d2204a082c18102e20454031410392820012062c05d12be223204dc17d004e0e3c1ea80f5045a0c3a034c12d01350016034800d0eca01f4002409185e2323c2a1400580ba223460e87fb00d20ddc4138737000a041c0828b5b0fc206740a540699026009c0328175087a031443480af00d21fec15d81030eca047c1a181230121026615182ed071d024602e888d0576222c2ff88270e6e0b2c4e48091013215e418188330591047e02e888d0576047c091c0eb09ca048208fc5ff0601040e03487fb018a21a4409817500ca009c4138737023e0bbc08e87e080d301a4409809b804e040a034c0c510d202bc409817500ca009c195838300d21fec08f81230fc2026c21841238eca017444685ff0245047e057805b007e00bc0748121079e110a034c02700d20d4a062c81300ca009c02e888d018a047c06d87fb07aa0e1407a81f2829700343b282490f4d05060378764805f02bc02d802e824712045998874823f0174404888c8137010464a812680d3048c07c81ec80bb00c4445805d102601a40ca84490c2600343b281c701360174409806902ca0cfa04dc05d102600343b2809b00d200c444585e90f4e047c0a087fa823f0174409809b00d200c444585e90f4e184c004800d0eca0b740a787e1029a042c232830d0b32052c08f414f80ba204c034819501360ae416e814f02ca0b2c5158381011e069c13c8bb5085a0fc20a0c10503121f82082c8270e6e11da059c8cd0ff5026e02e8813001a1d940f48069032a077c02d814f0c420c9c0c183f080d3184c02e88130012066a02ec8270e6e19141ec81d900d212343b281050fc20ae423e887511b61e9c179848310d20174164406987b212341ec80dd0eca05043d3819f0fc211f443a8069108e1fea034c0dd07b21d940a087a7033e1f8423e8875060a0764322888b0e6e120c434814f06e20a8c1bb85c301360cac1a4834707da01a40c384fb0aea0884059414183b2191444583d901ba184c413873702821fec15d8af5160e230416583cd13821bac2f7842b02c60a3c2f285e70ac618a42cb84b30a250506322888b01ba12740a087e0820b222c0cf82ef0f4e27f408284030ff506460c886c283fb0cac56f827283b30f6424681d883db12a436141d987b2184c3b28483038d06ae0cf87e1117e023c04f81d880bb22fc0d3800f0356023c04982b506e6017433f84d3183e02ea0ecc45d10d1010e0e48043024d0736531861882db05b408b41698a1e2a02029c15906c6042c1b0806300a62a04020805b094a049a08bc15901ea0c32081c40f0d8500ce02080628017291c141800b06fe00ca073c339166502ce022824a81070dd44004073911a002440c8743016601cc164843f13de0ae4073876a80e720640dd82a300e60aec15c8801027e1f9c0cf82ed18c60d3c0f5876b071e12340bc4073903206ec15181ad034e20b43a182cb011e045c3b58097083a1afc03982ed0fce020c0354073837601cc42082cb020621bc04782a3105a1d0c0e680af00ca049c1c7804102d107360dd80730546069c42081b90ab2083c0e781cd02e20e3c19583590dfa1f9a0e6c1cf1082146c10281ec82d30cac1a989c11001045e42081f9103220b43a188e3033e0bcc01e85d302d21f9c20b889708fa04d2081c08f0912027c3b5817d12f502ce243886f078622340048819105a1d0c05987e7057222fc46b82c9011e069c0418801020604fc3b5847f10f6112c02e806308b20ebc22f4103878601ba059c3c3001220640cf81fc8013019c004888d001a1dac3a1882d0b6e1f9c22480b30f5a0bc40a6847f108210fc0d381bb00f61b8a059c00d036a035c038c071073a10fa004c0b3001100be101803e8013045c1bb800d065a019c20d8423053e00bc60a800901be073408140df8846037a017c067001a108c39b8827107616dc05b87e10ff600bc0e68008805f209c39b802f113a1e9c19582068167019c1bb80b30836108c14f81d9001a00240e68289182a1cdc41385b707021f8444e832b040e1e9c53980d70d99081e1bb800d065a05341058598839b0b74231840f176a0cac04782cb0bf207320ecc37708360a7c0ec8289182a2b243fd41d980ce076439b882705321fea0ecc423003a037c081c1030069037e02d81e9176a118a059c0b300ce081c10a837703b20594224847d0436037c117822b0e22087a115c44905d608ec115422f8e3a1f4c115c14d05d6030c10b837d06560ee210fc5b704f9086e1bb81d908fa)) (q (ReplayFast.packedGroup 6 0xe4432084b50145038625a89b711a103460788819000a020e4028719016901b60098069832a1e5a02ec195002500ee02780398906004e0ba819b00ba003400280130ed627143808757016a1d5c2bf81fa8027017401c803b0026001404187e700da01a4178882d0e8630ec2864083802600e4002806903a6287c60383970bf21294272845a807700142e6805d007200140688743105a00ec251806880770174416874305a6004c01c80b1003e0cac041803b01b3056401740d18026001401c81d1028e074c6038c651815004e0cd80d10025035e4e2800481a300e40028c1500d1004e01c801300d307440a340138026013c24480050166122438080868027001401c805d01a20614232804f029a01a43a1882d0fce07440a384a30fce20b43a184891a3a28ac00f8b5109860cac19b85ef0522004c1c085bd08261792034c0d1009e07440a38465029a01a201dc117001e08c401d40d181a2101423d804e81a3013c12480d0810f160404340d1991601a4068400f82b2003a068c0191a3a30940cb80870b1a11ec3ee8823073e28aa043cd1d19a214bc30e8619098612dc16240698b02334400c806880eb1c6403a405d80ba00e40028087083630540a34087800a01744e2881880bb0174043409588f6089a02ec0050e32201405a805c80eb16042e781ad037a0b9202ec005007207440a38581116a025201cc05d00ea001402e80390e121e6405ac09d0cde06b40de8a9b184a1b040cc8cca814b0c9c58240718be21d4a02ec00500ba01c401c80b5014903065d68004816b2d340cd828d105a14341e68bdb07020984347409d8976090a038c00517c20292030c7110fa60bf202ec039010e201438c806103a2205a01cc05d00721e5c006874c8073017404e8005007206d400687570e0201c2059c33b0ed500e62248489067600e45a3409d833620640e88ca5102d017602e8075000a017404380c9036a0274052c1d1053d02761468328810f066c40c407583361eb202ec00500ba013c01f839703a2074c14f405d800a01740e8829f116e1c243cc80698b9e06b40de861d0c3212dc30082da80bb001401cc1b505920b445d48455136d00ce5f08004801f04540b680628017049c08a816d00650016007835700720174446800f0016122c002883b02a2050a002c05d111a0014005800f091a1d94052831502b500e6005800f102600343b281891026003c39b882700ba2234002800b03f21f8401c86e5164a0a1c32940398fc222fc5158005013a024c0058737104e07e40c88654801701744468005001e28cc00587a700ba223400288270e6e01840a5400b904e01744468005001e1e9c409873708fa21d40068765096a002c061847309d618741e6861b074e0fe4162400f80ba223400785ff00d200e403a8087012210f40e6409185da0d3c18a809918c205e2043c00500d200e403a819f0eca025c0594075807201d40348813001a1d94178803d18ae021c09980a903de2b441b34087810e043c007408780ea01a401c80d9102501d6034803901a200e441d807500d100e639b882700ba2234002800f0f4e035c01c881280d31f8400780e1010e10f40344087801e1f8407080050122030405a82a3001e0bcc043888b1246174a060c1410fc20174446800f0122038400280a5062a1fec4af84a5035502d645f80970ec902463d3800f0fc2038402e888d000a209c39b803980c20242007c0c1016a00e4007800d0eca053423280e901fe222c09980a911d503fe02e888d001a1d940a6847b02c503a605a8039001e0366006876505e2248c03d86c2816b00e400780b501a3204c0cf8140816b20ec01c800f00eb0034288876480731f8401c80c080d3001402e80b5111900e602e888d000a209c39b86cf16b500de09e8012801f1e9c39b882700ba2234002806116b5002e40987a7000a209c39b87e1145622fc00f800f0352024c19b83350cba1cb2002c075006e001400580d91025002e002803700d201d2002c039087a0174446800b0bfe073400240398016204c083800d015e040a01bc03706ae00dc241886901a201d40be82ef00b603fc07480390d8610c40d140ff82aa00da068c0370f4e002c02e888d000a204c0b48cd8806f00143d3805d111a00dc47c8091887a222a01bc7a7000a0344409400b80ea00dc005809101b3067c1ab4091801600dc03a881300d300340c487648017002c409800500ba22343d388f90295002e0028a730f4e002c01bc075006e05d44098069001a1d94036c0b100b601b40af809080d321a401b80750492057201bc1750f4e001402e888d104e1cdc4098069006e2d6a03ac11f06ae03fc00287e100ea047c06c80e102fa0bcc02d817281ff00143f08075023e0364070805d111a21a4086848501fd047e03a8005029e1d940068813087a043e02e82c3111904363f0807501c2075c3fd813900ba223400289f71115038641387370b6e204a06cca6f0f4d01d603a8765091a1d9400680c182ea204a03ac7e10572001403a805b023e204c0a781ff08fa1e9c43a8187111605542ac803d018205bc23680e1015a036455240e1800a047c409847d10ea061c445805b0ab200f4060816f02f6018c086846d08e611d40ab810f033a3014070419d8ab2016c22d83cb127617dc2b7827703ca1b0a070c05d15462232060c2b90412) (ReplayFast.packedGroup 6 0x225c02c87ff03aa1fc41a7851713da21e41c780f508fe099c031883f150e01fc1eb40358c8a20043f88ba2805b073c0534013800200240098816803b0944000801d0c8a007e03987ac803b0004004801380622062007c7e703aa0442000c02d006a00740008013000a007c03581b50cd206d4460806d0ea6003c025406d836a23042e781090ffe04b404d406b803e001401a81f9003a01ac3ab870115b202d446081fa80d7007c0028013006a03840028035003e06d42e78005003e000417781b5088e0b2201bc1b500d5007e01b80350002004c00284b5180e007a034c75700731c0405a4037806a00740008013000a00e401b810904a201a43a682a300e2012e013812d00960e3a034c2510be205f4013806d01d205f4013806880db1e843fa812d07d901a61f6805b00220354021843b00820aba01bc013006a000400e8039004e001401b875f0eae1c0401d81930ea604b40258043061a0c2c07c822907e1012e01381048077023c46681fa806f00d400e800105e6042445b88b516f9003e154800e806b00740008005007600dc01a8015025a0c5416f403580261234000801d0076004c3b580350f5a1dac17981a7033e1f9c1518bc1007a08340e788bf011e039201ac03b00021eb401b8005003a230409f8035025a0fb408a84fa806f00ec00981b3003a0004013804b007605f402d80690f5a00dc3f38113093500de025803b0002007400280131782016c03487ad036a042444b84ed004e05f4021806d0156251459d8127024203dc02084a1006e018a036c32b02d6059c37f8a871a2901ae07d813680d305f401382f3028a0fb2025c0130076120c43740478f42067c3ed403b81ba000200fc10904a100760028c150002001400e80dd138a225a00ec1090001004602d8adc80030004009801d0759002e241843e800300040088013000a007c00589c5001a1daa00fc0050002007400685cd017200343a8401d8026004400080050017173400540018022000400e80fd028d007600f80010022004c01d800b003a065201dc01f002600ec00080050c26198c0b2812905a60ae400c8d17173e128c31c83dd07be1844584403b8002007c01d801d035d007e0008b1100261234009847d0eaa00ec008800103f200e40278005100a1c64407822705720dc44538abb03b6011c3f588c1117e06f4047809308ba117c2618379072e1a842b0852d043a160c2bb80ed003d011e00082dd05722454254840f02ae294201dc0010072012a00fc60f085d0006009848d00760044009800500021dac023806900d6051c153806d150a051c3b5882d0e860ae451588bf003e069c0de81ad01260cd4245865d0cb221043788681007a156410881cf145a02ec2a0853f08d6159c28a406d854e11243b5882d0e8628ac45f81a7037a06b42458679108209b401e8c3280d31dac034806b83121f9a034c82d0e86128c416874308ee01aa023c013032a00ea000c03b0022004c002806d0001002e23e814d04f900060ca8147054e122c05180010eae1c0405a84490e021d5c2ba843f034e0d44044860500d21d4a000c1470916028c2c6857d000205941c08b2504ae12d40a381f917f226dc16481a70016011c40e80a50fa5011e32080b50d32011c14a400b896a26dc16481a7028e0a9c4fa80b5103a00f42ac8211039e08041b8400181461124153800b0c2a0314000881d0fa60bc403a400186a219d400081a701120064390823b02c10006164843f05a20afc00040c5857228ac4fa8b090319002e0518575054e257c4db82c9034e002c03487cf0fde029617882b28017028c2ba89b70592069c4af805b08920a9c0fc80a5103a1fb452f803d0ab2093c005821102320822052c9b713ea0b240d681bd190e0d4433c801f0d1209b419a81dd03c1028e22489b50c3a18640de84b1094e1804065852c80d30564034824e80db004c2ed84fe80bb072409283f0807700140098011005a2064041803b0eaa120c027806d00b901d601e8559120501b6495814702b2002c0e4812515e20fcc18e824b00d30104007405d9032201438c81930fd5002e0ac805b001500ee241804f103201d42c0875500b6157a008c013091a01740098005002201a42248709042d004602e8011007603f4128403b80ba1e5c008806d0146004c0b280050e121e64251837d07021e4c14882350f2a0b7401d40a38e9a07a40ef805b0c42060c051406d80ba01b2051c32101490176009848d000a0174051801100263054075405d8022017402780a30026031406880eb81fa0712068c5e90025031610c801c80bb112402e80a38022001405188c90b0a2c42051c0a3002200140098483009e03443e88b2b0aea03ac3108379018a0052068c483009e2cac2ba80d101d70b7400a40d1836a1884588837909da02aa051c01100261d54241804b8432013a005c0eb001500ee08583a080230044016c48d00250046068801300221eb4002874d0e121e6401d80b5005a028c3ca89c50095028e38487990325012e0858159014603e4186402d8f260bd42e687990e12012c01680e98f2a308c02d80eb16b2003a025ca1f180e007c301860109620cdc02540a382b2016c08583b101d6010c5824011807600443a18449002600140da848b087d004601d8013000a11240da89b50afa163446882d10a662fe415f89b70022))) (q (q (ReplayFast.packedGroup 6 0x4c00680070016046c002800d000e20843958001001e0684437400f801a001c1ec804e800f000400b89c9002e00042ff8005000e33a40068067001e1c64402857d036a020446882bd05b5005e009800f000e000400680671032078c00587bd0fd60aec00281b5002e14d422982cc802f002c2ba80a0801f004c032800700020034033800b001e184c2ff8017087a03cc04280da802f0084007c01300ca001c00584890166003c1e280c10035003e1ec8001000e00140da88010c160aec22682cc800f0004007800d00ce001c3cb80130016005c49580db0162079a00bc0050002003403380070e32021c007c00b0026001c000800d00ce1e5c00787d1091202cc0a687bd088233ac3f5400f80020034033800703ea004c3cb800b0f7a1fac1e08901108a121c23d8807001e203a003c01700260194005801d000e094200ec00500b2005e03f80230002004c032800b004e005c0cf83d901320244059880103fa07da00bc01300ca002c013801d05e60fb400d82b907b20cac16b80ad14fe343a009c017001a004c43788210e560122009c3d90025005e2448017005201a40024029803a005e0988005002e004c0c5800b013e005451383c50035005e0148013002e01fa014c0130052269400d4029833e008e1ec87ac80370f643f34013801a013c009801b013e22fc000800d00ce012a00dc013000200340338719100a013c002809f05fa06d424381f5100e255c3e882cd057a0afc0db86650d7e11ec40783b701862efc15640178002281c0024013800200340f3804e801b004c002800d015e06d45d4868505a1004e011800d002600040028083139202742be844f0d1a2a6c36e8029002e006c6154029800a0004325862504b9008e009800100122064002800d036a0fd2009c01300fa008a009c0130016008c0c5800d000a0f1400a4013802600340028bad00c1004e0098023001a001400581b517c200540df83d90fce255c04788fb17520012011c00d000a11240da8023005200ac21e83c30e7e10fa015c023005200ac21e8768805710f4255402980660032011c0130166001400681b50016014c01182d300520f64057802b059e2002015c3d9079100a61e18005001a000461481b506ee112404b88c107b20b343a185f9057a14bc29985830d6a00a4015827f0bba18b4315813b0481008e002800d0166002c01783d90fce289c04b83c8801b0004002800d004600d402f8796806b0034000802307b21eb42ff80050bb603ba011c00d000200140118035181e000401f800b00122064211891501be070402287eb009a0bc403d404d8fa20f041b840458016000402b82dd044a103c1e983210622052411888cf07760154022403580da003401a80010bb6184c0bf403580da0004004881908460014196800b006a04bc0f486210aea0fac41a40358846015c16e8835176a069414b8100805f00041ec87e710020d043058b330099008e006802f00da001402c80010016002440c84230046015c3f5806f0002002401a881880df000415d860b0fa2211c2e5890103e2203a036c00d007f001401f80598b02016202fcc0f001100be017805380de02ca01fc00107b201ca01ec005000216042ff800b0b8631340458af8805f0034010c0010bfe287c002400d807a008400680c9005e0f0c03680010e121e640028449001602d44e481530b6e02dc21f803f016215f42c682bf0f261e541cf83a502b2014c24883b1160900f6010807f0f2d0036010874d00fe00343cb402f80420004036802f00ee1c243cc800b053201240448794805f01dc002802100da1c243cc8797016a002c013802e804309440058005054e008402f8559007a04cc32883b3072e034c29981a7140a084202fc05f004209440368075000202541de809b0362024c19c8bff019a02f204dc0010476024c23488230b6d025600085ff01ce024e000800b000a1f4c38880b502a600bc0ac8438811302c406c402f816200ba03ac07f00be1f440368719100a0004049800480bf00840058251054e0bc403a802105e2002c12882a700be0efc0f785d480bf053423f8176804301b4000807f04a20cb403b802100be0034304405f80020cb4006812b0fa2201400280010476024a010c00100fe0cb4006825100da01fc0008077004218241964049816a0012010c001065a003400285590866000400582a7100a1c6405a80af03421fac0ac802106560ec404a805f0d49008600085ff001602f431785bd09d6008402481eb0111025623783d109f224ea049c2b902a502261b0822104ed01fe21e825080ef01b403787010eae00040058005016a01c60d081fa80db09440008009087a07d2035c25109061e845f1804f05e6002c1558559007a33d2008c2f30021012e04a804e806b02fc2d2400b80163054002401182fa0042007c5bd0c52217415b400b81ae002c00080090095002e007800b14660002005c00100d6002c01a848d0659002e005806c80d700140dd873f00d5002e00281bb11ae0ae4168808f08fa122c13e80770e5e002a036c001001200140dd871900d7122c005405993920002007c001001e2584002401d891202ca007c00100120074007804b83ea004e21e83d9112d003e1b8800f0026156c01ac6450365003e00281bb000214cc1cb89fd03f200240648037002605f400782ef006a) (ReplayFast.packedGroup 4 0x40058027001e05f4177849d0c8a086443680470fea182c55c832b001a0e3a001c011001e000c00d875e800700440058027000e00040be82ef078a004c02d80028027002c008817d05de0004013800f000e06e4155838f0862010421b8be280230dc400580010022004c3a886450ed20f040fd401386e2001400880070002002c0138377001e05f410c872b0fb611f401b87a100d6266c179864507da0f0409a81cf0fea0f0c1a98051008201e415740118002001400580110e0201c43b5401186e2005c005802702fa016c010801300220ae43d682f307da0cac45d80e28027002c0138377000e004c0004011800217fc005817d004e016c0218377057217f400c811d007a094400e8c5d00222df200ec00b05560014003800108fa05f4013805b0086003c252812515ae1d742ba858d003a0fb419582d710c2023412c401d80161e5400e8b0480430dc40028021006e1f9a010c3710016009c1bb8005036a14bc01b85810221007611484a90396091a00bc00f000a1d7c3ed8037002d006e3b5800b00760004380800b004e00140d08753069e0ec400d817103020eac031400383720aac1c7843106b20104001401b80ba010c09181208027004c0884017800e000403580138bb606e2007c483000d0036005800504f20f540168bda800f)) (q (ReplayFast.packedGroup 3 0x1c00d80008027001c13e8013000a003c064803706e1004e003827d0026001c000800508fa0dc400c803104a2122c09a4013800e00040018a33003d003e0078012803700c40e1400f800e003c24680b88027001c0008005001e00343a8870108fa00c43b0876909161d6406380370269003e0018005001a00e43b54003801e000c0278007001600040098003000e063c000401383d2084a008c00100122062001c00f0006208400380110432004a008c003072200144168011002f2ea43cc401180060044003819f002712343ab4011800217fc00187d3072a1ca2001c003001b1234003400386e2004400180b905a6) (q (ReplayFast.packedGroup 2 0x5a000c003001620141c980010fa60ae41b88bcd177e19144154003800e00040018a330011002e00587190032000c00280b50021002e009800f000e0014001800b033e0dc400d801d093a0054392401d803602a4003847d00060014152887b0e5e0bf200dc003000a119450887f1004a00541e180ce8033) (ReplayFast.packedGroup 0 0x41f000a000c0058391100a00040068757033e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h52 h58 h59 h60 h64 h66 h73 h90 h113 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4063,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1933 101),(R u57 Z3110 57)⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,Z1191,(R u60 (R u44 Z2233 44) 60),Z3427⟩,⟨Z652,(R (R Z1470 u30 30) u157 157),Z2420,Z3895⟩,⟨Z798,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2764,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4085,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u26 Z460 26),Z1217,(R u101 Z2317 101),Z3521⟩,⟨Z701,Z1540,(R u121 (R u113 Z2525 113) 121),Z3915⟩,⟨(R u65 Z849 65),Z1732,Z2786,Z3990⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,Z1108,(R u57 Z2067 57),(R u128 Z3300 128)⟩,⟨Z526,(R u57 Z1248 57),Z2358,Z3661⟩,⟨(R u71 Z736 71),Z1566,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3932⟩,⟨Z891,(R Z1817 u97 97),Z2808,Z4009⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4130,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1146 7),(R (R Z2168 u105 105) u122 122),Z3324⟩,⟨(R Z594 u108 108),(R Z1388 u89 89),Z2377,Z3754⟩,⟨Z772,Z1590,Z2700,Z3952⟩,⟨Z940,(R u37 Z1885 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4068,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1004,(R u101 Z1938 101),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z396 1),Z4153,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1197,(R u60 (R u44 Z2239 44) 60),Z3469⟩,⟨Z663,(R Z1494 u89 89),Z2435,Z3899⟩,⟨Z802,(R u128 Z1647 128),Z2768,Z3975⟩⟩,⟨⟨⟨Z153,Z4093,Z153,Z153⟩,Z1058,Z2028,Z3231⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1222,Z2333,Z3547⟩,⟨(R u7 Z707 7),(R Z1552 u90 90),Z2541,Z3920⟩,⟨(R u26 Z866 26),Z1752,Z2793,Z3994⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4116,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1125,Z2117,(R u128 Z3310 128)⟩,⟨Z546,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2365,Z3668⟩,⟨(R u71 Z745 71),Z1572,Z2674,Z3938⟩,⟨(R (R Z911 u66 66) u90 90),(R (R Z1841 u52 52) u164 164),Z2824,Z4013⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4134,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2183,Z3352⟩,⟨(R Z598 u108 108),(R Z1392 u123 123),Z2381,Z3811⟩,⟨Z777,Z1595,(R u37 Z2716 37),Z3956⟩,⟨Z947,(R u101 Z1892 101),(R u128 Z2887 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1019,Z1958,Z3129⟩,⟨⟨(R u26 Z443 26),Z4158,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1202,Z2276,Z3488⟩,⟨Z683,(R (R Z1498 u89 89) u125 125),Z2450,Z3905⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2773,Z3980⟩⟩,⟨⟨⟨Z160,Z4103,Z160,Z160⟩,(R Z1075 u69 69),Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z499,Z1226,Z2343,Z3611⟩,⟨(R u7 Z716 7),Z1556,(R (R (R Z2564 u49 49) u52 52) u178 178),Z3924⟩,⟨Z877,(R (R Z1763 u66 66) u97 97),Z2797,Z4000⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4120,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,(R u44 Z2130 44),(R u128 (R Z3315 u124 124) 128)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2369,Z3692⟩,⟨(R u71 Z751 71),Z1581,Z2683,Z3943⟩,⟨Z919,(R Z1865 u108 108),Z2841,Z4035⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),(R (R Z2218 u105 105) u108 108),Z3385⟩,⟨(R Z621 u5 5),Z1428,Z2392,Z3821⟩,⟨Z787,Z1603,(R u101 Z2742 101),Z3961⟩,⟨Z958,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 Z2900 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4077,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u26 Z454 26),Z4164,(R u26 Z454 26),(R u26 Z454 26)⟩,Z1210,(R u37 Z2287 37),Z3501⟩,⟨Z693,Z1530,(R Z2483 u108 108),Z3909⟩,⟨(R u1 Z823 1),Z1724,Z2780,Z3985⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R (R Z1097 u30 30) u150 150),Z2057,(R u128 Z3293 128)⟩,⟨Z512,(R u57 (R u26 Z1239 26) 57),Z2348,Z3641⟩,⟨(R u7 Z723 7),Z1560,(R Z2593 u122 122),Z3928⟩,⟨(R u26 Z881 26),Z1791,Z2802,Z4005⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4124,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3319⟩,⟨Z578,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2373,Z3742⟩,⟨Z764,Z1585,Z2692,Z3948⟩,⟨Z928,(R u37 Z1874 37),Z2858,Z4040⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4143,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨Z635,(R (R Z1446 u90 90) u124 124),Z2409,Z3854⟩,⟨Z794,Z1614,Z2755,Z3966⟩,⟨Z970,(R u37 Z1908 37),(R u57 Z2925 57),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z389 1),Z4149,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1193,(R u60 (R u44 Z2235 44) 60),Z3443⟩,⟨Z653,(R (R Z1472 u30 30) u157 157),Z2427,Z3896⟩,⟨Z799,(R u128 Z1639 128),Z2765,Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4087,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1053,Z2011,Z3211⟩,⟨Z462,Z1219,(R (R Z2325 u105 105) u125 125),Z3524⟩,⟨Z702,Z1541,(R u121 (R u113 Z2529 113) 121),Z3916⟩,⟨(R u113 (R u65 Z853 65) 113),Z1734,Z2788,Z3991⟩⟩,⟨⟨⟨Z293,Z4113,Z293,Z293⟩,Z1112,(R u57 Z2076 57),(R u128 Z3304 128)⟩,⟨Z529,(R u57 Z1250 57),Z2359,Z3663⟩,⟨(R u71 Z739 71),Z1568,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3935⟩,⟨Z894,Z1818,Z2811,Z4010⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4131,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1148 7),(R (R Z2169 u108 108) u122 122),Z3325⟩,⟨(R Z595 u108 108),(R (R Z1389 u89 89) u123 123),Z2378,Z3756⟩,⟨Z773,Z1591,(R u37 Z2703 37),Z3953⟩,⟨Z943,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1012,(R u101 Z1939 101),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z398 1),Z4154,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1199,(R u60 (R u44 Z2240 44) 60),Z3470⟩,⟨Z665,(R (R Z1495 u89 89) u125 125),Z2439,Z3900⟩,⟨Z803,(R u128 Z1650 128),Z2769,Z3976⟩⟩,⟨⟨⟨Z155,Z4095,Z155,Z155⟩,Z1064,Z2031,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1223,Z2335,Z3548⟩,⟨(R u7 Z710 7),Z1553,Z2560,Z3921⟩,⟨(R u26 Z869 26),Z1755,Z2794,Z3995⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4117,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1126,(R u44 Z2118 44),(R u128 (R Z3311 u124 124) 128)⟩,⟨(R u44 Z553 44),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2366,Z3670⟩,⟨(R u71 Z746 71),Z1574,Z2676,Z3939⟩,⟨(R (R Z914 u66 66) u90 90),Z1845,Z2829,Z4015⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4135,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2185,Z3353⟩,⟨Z599,(R (R Z1393 u89 89) u123 123),Z2382,Z3813⟩,⟨Z778,Z1597,(R (R Z2722 u49 49) u181 181),Z3958⟩,⟨Z948,(R u101 Z1895 101),(R u128 Z2890 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1020,(R u37 (R u7 Z1962 7) 37),Z3158⟩,⟨⟨(R u26 Z446 26),Z4160,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1203,(R u37 Z2278 37),Z3491⟩,⟨Z685,(R (R Z1499 u89 89) u125 125),(R (R Z2459 u64 64) u176 176),Z3906⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2776,Z3982⟩⟩,⟨⟨⟨Z163,Z4104,Z163,Z163⟩,Z1076,Z2054,(R u128 Z3247 128)⟩,⟨Z503,Z1227,Z2344,Z3613⟩,⟨(R u7 Z719 7),Z1557,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3925⟩,⟨(R u26 Z878 26),Z1765,Z2798,Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4121,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),(R u44 Z2132 44),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z573,Z1341,Z2370,Z3697⟩,⟨Z754,Z1582,Z2685,Z3944⟩,⟨Z922,(R Z1868 u108 108),Z2850,Z4036⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4140,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1172 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3386⟩,⟨(R Z625 u5 5),Z1437,Z2394,Z3823⟩,⟨Z788,Z1604,(R u113 (R u101 Z2745 101) 113),Z3963⟩,⟨Z961,Z1905,(R u128 Z2903 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u26 Z456 26),Z4167,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1212,(R u37 Z2291 37),Z3505⟩,⟨Z696,Z1534,(R u121 (R u113 Z2516 113) 121),Z3910⟩,⟨(R u65 Z840 65),Z1726,Z2781,Z3987⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R (R Z1098 u30 30) u150 150),Z2058,(R u128 Z3294 128)⟩,⟨Z515,(R u57 (R u26 Z1242 26) 57),Z2349,Z3644⟩,⟨(R u7 Z725 7),Z1562,Z2594,Z3929⟩,⟨(R u26 Z882 26),Z1799,Z2804,Z4006⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4125,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),(R (R Z2165 u105 105) u108 108),Z3321⟩,⟨Z580,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2374,Z3746⟩,⟨Z765,Z1586,(R Z2694 u124 124),Z3949⟩,⟨Z932,(R u37 Z1875 37),Z2859,Z4041⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4145,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R u60 (R u44 Z2226 44) 60),Z3415⟩,⟨Z641,Z1447,Z2412,Z3866⟩,⟨Z795,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2757,Z3968⟩,⟨Z971,(R u37 Z1910 37),(R u57 Z2928 57),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4065,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z392 1),Z4151,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1195,(R u44 Z2236 44),Z3445⟩,⟨Z656,(R Z1473 u157 157),Z2430,Z3897⟩,⟨Z800,(R u128 Z1641 128),Z2766,Z3973⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1054,Z2023,Z3225⟩,⟨Z479,Z1220,Z2329,Z3525⟩,⟨Z703,Z1542,(R u121 (R u113 Z2532 113) 121),Z3918⟩,⟨(R u113 (R u65 Z856 65) 113),Z1749,Z2790,Z3992⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4114,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1123,(R u57 Z2080 57),(R u128 Z3305 128)⟩,⟨Z538,(R u57 Z1251 57),Z2361,Z3665⟩,⟨(R u71 Z740 71),Z1569,(R u113 Z2636 113),Z3936⟩,⟨Z897,(R u44 Z1820 44),Z2813,Z4011⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,(R u7 Z1149 7),Z2170,Z3327⟩,⟨(R Z596 u108 108),(R (R Z1390 u89 89) u123 123),Z2379,Z3757⟩,⟨Z774,Z1592,(R u37 Z2710 37),Z3954⟩,⟨Z944,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R u101 Z1940 101),(R u57 Z3123 57)⟩,⟨⟨(R u1 Z402 1),Z4156,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1200,(R u60 (R u44 Z2242 44) 60),Z3472⟩,⟨(R (R Z673 u30 30) u142 142),(R (R Z1496 u89 89) u125 125),(R u44 Z2442 44),Z3901⟩,⟨Z804,(R u128 Z1652 128),Z2770,Z3978⟩⟩,⟨⟨⟨Z157,Z4099,Z157,Z157⟩,Z1067,Z2033,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z493,Z1224,Z2339,Z3551⟩,⟨(R u7 Z713 7),Z1554,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3922⟩,⟨(R u26 Z873 26),(R (R Z1760 u66 66) u97 97),Z2795,Z3997⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4118,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1127,Z2126,(R u128 (R Z3312 u124 124) 128)⟩,⟨Z557,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2367,Z3689⟩,⟨(R u71 Z748 71),Z1579,Z2679,Z3940⟩,⟨(R (R Z915 u66 66) u90 90),Z1848,Z2830,Z4016⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4136,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1167 71),Z2188,Z3382⟩,⟨Z605,Z1425,Z2385,Z3816⟩,⟨Z780,Z1598,(R u113 (R u101 Z2732 101) 113),Z3959⟩,⟨Z950,(R u101 Z1896 101),(R u128 Z2893 128),Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1021,(R u37 (R u7 Z1971 7) 37),Z3166⟩,⟨⟨(R u26 Z450 26),Z4161,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1205,(R u37 Z2281 37),Z3495⟩,⟨Z687,Z1528,(R u128 Z2464 128),Z3907⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),Z2777,Z3983⟩⟩,⟨⟨⟨Z164,Z4105,Z164,Z164⟩,Z1080,Z2055,(R (R Z3263 u123 123) u125 125)⟩,⟨Z505,Z1228,Z2345,Z3632⟩,⟨(R u7 Z720 7),Z1558,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3926⟩,⟨(R u26 Z879 26),Z1773,Z2799,Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4122,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2135,Z3317⟩,⟨Z574,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2371,Z3701⟩,⟨Z758,Z1583,Z2686,Z3945⟩,⟨Z924,(R Z1869 u108 108),Z2853,Z4038⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1174 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3388⟩,⟨Z628,(R (R Z1442 u90 90) u124 124),Z2401,Z3824⟩,⟨Z790,Z1605,Z2753,Z3964⟩,⟨Z966,(R u37 Z1906 37),(R u128 Z2905 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z457 26),Z1213,(R u101 Z2304 101),Z3506⟩,⟨Z697,Z1535,(R u121 (R u113 Z2519 113) 121),Z3911⟩,⟨(R u65 Z843 65),Z1728,Z2783,Z3988⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,Z1105,Z2059,(R u128 Z3298 128)⟩,⟨Z519,(R u57 (R u26 Z1244 26) 57),Z2351,Z3645⟩,⟨(R Z728 u143 143),Z1563,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3930⟩,⟨(R u26 Z884 26),(R Z1813 u97 97),Z2806,Z4007⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4128,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3322⟩,⟨Z586,Z1373,Z2375,Z3752⟩,⟨Z768,Z1588,(R Z2695 u124 124),Z3950⟩,⟨Z935,(R u37 Z1882 37),Z2863,Z4042⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4146,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,(R u60 (R u44 Z2229 44) 60),Z3420⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z1468 u30 30) u157 157),Z2414,Z3867⟩,⟨Z796,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2758,Z3969⟩,⟨(R (R Z991 u28 28) u148 148),(R u37 Z1911 37),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4067,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R u101 Z1937 101),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z395 1),Z4152,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1196,(R u60 (R u44 Z2237 44) 60),Z3449⟩,⟨Z659,Z1487,Z2432,Z3898⟩,⟨Z801,(R u128 Z1642 128),Z2767,Z3974⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1056,Z2025,Z3226⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1221,Z2332,Z3545⟩,⟨Z704,Z1546,(R u113 (R Z2537 u97 97) 113),Z3919⟩,⟨Z864,Z1750,Z2792,Z3993⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4115,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1124,Z2086,(R u128 Z3306 128)⟩,⟨(R Z540 u73 73),(R u26 Z1296 26),Z2362,Z3666⟩,⟨(R u71 Z742 71),Z1571,(R Z2645 u123 123),Z3937⟩,⟨Z903,Z1822,Z2815,Z4012⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4133,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1158 71),(R u44 Z2177 44),Z3328⟩,⟨(R Z597 u108 108),(R (R Z1391 u89 89) u123 123),Z2380,Z3810⟩,⟨Z775,Z1594,(R u37 Z2714 37),Z3955⟩,⟨Z945,(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,(R u101 Z1941 101),(R u57 Z3124 57)⟩,⟨⟨Z440,Z4157,Z440,Z440⟩,Z1201,(R u60 (R u44 Z2243 44) 60),Z3475⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1497 u125 125),(R u44 Z2448 44),Z3902⟩,⟨Z806,Z1653,Z2771,Z3979⟩⟩,⟨⟨⟨Z158,Z4101,Z158,Z158⟩,(R Z1072 u69 69),Z2049,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z496,Z1225,Z2341,Z3610⟩,⟨(R u7 Z714 7),Z1555,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3923⟩,⟨(R u26 Z875 26),(R (R Z1761 u66 66) u97 97),Z2796,Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4119,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,(R u44 Z2128 44),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u44 Z559 44),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2368,Z3691⟩,⟨(R u71 Z749 71),Z1580,Z2680,Z3941⟩,⟨Z917,Z1857,Z2837,Z4034⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4138,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3384⟩,⟨Z609,Z1426,Z2388,Z3820⟩,⟨Z785,Z1600,(R u101 Z2736 101),Z3960⟩,⟨Z952,(R u101 Z1901 101),(R u128 Z2896 128),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u26 Z452 26),Z4163,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1209,(R u37 Z2285 37),Z3500⟩,⟨Z688,Z1529,(R u128 Z2469 128),Z3908⟩,⟨(R u1 Z819 1),Z1712,Z2778,Z3984⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,Z1083,Z2056,(R u128 Z3292 128)⟩,⟨Z509,Z1233,Z2346,Z3635⟩,⟨(R u7 Z722 7),Z1559,(R u113 Z2573 113),Z3927⟩,⟨Z880,Z1787,Z2800,Z4003⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4123,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R (R Z2142 u58 58) u170 170),Z3318⟩,⟨Z575,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2372,Z3706⟩,⟨Z761,Z1584,Z2689,Z3946⟩,⟨Z926,(R Z1870 u108 108),Z2855,Z4039⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4142,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,(R (R Z2221 u108 108) u123 123),Z3390⟩,⟨Z629,(R (R Z1444 u90 90) u124 124),Z2404,Z3825⟩,⟨Z791,Z1606,Z2754,Z3965⟩,⟨Z969,(R u37 Z1907 37),Z2908,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R u128 Z3198 128)⟩,⟨(R u26 Z459 26),Z1215,(R u101 Z2311 101),Z3519⟩,⟨Z699,Z1536,(R u121 (R u113 Z2523 113) 121),Z3913⟩,⟨(R u113 (R u65 Z847 65) 113),Z1729,Z2784,Z3989⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,Z1106,Z2060,(R u128 Z3299 128)⟩,⟨Z525,(R u57 (R u26 Z1245 26) 57),Z2356,Z3651⟩,⟨(R u71 Z733 71),Z1565,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3931⟩,⟨Z887,(R Z1814 u97 97),Z2807,Z4008⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4129,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3323⟩,⟨Z593,Z1384,Z2376,Z3753⟩,⟨Z770,Z1589,(R Z2697 u124 124),Z3951⟩,⟨Z938,(R u37 Z1883 37),Z2869,Z4043⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4147,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1189,(R u60 (R u44 Z2231 44) 60),Z3424⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1469 u30 30) u157 157),Z2415,Z3868⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2762,Z3970⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R u57 Z3106 57),Z4061⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
